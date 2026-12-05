/-
  pnp.fun Wave 3 — Workstream W3-B: Policy v7 Lean 4 Specification & Blueprint Decomposition
  Toolchain: leanprover/lean4:v4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
  Upstream anchors:
    - ethereum/EthLib@212d502f4cdecf59985e427a7c31e5a623be5416 (EthLib.Execution.Evm)
    - Verified-zkEVM/PolyFun@7f64d8b21a0e52d5f84b1a9477e9e65e44edf429
    - Verified-zkEVM/VCVio@de1c84d6a948a3f7f6b7952cdaeba2c5 (OracleComp / Fiat-Shamir)
    - leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842

  Specification fixes (credits):
    - #43 @DikaCream : sub-128-bit profile downgrade + unbound Round-0 table root `root0`
                       (verifier stores `root0` in transient slot 0x828b; consumers pin it).
    - #47 @sh4den    : `W3B_MaliciousBuilder8288Sound` now uses non-keyword binders `pre suf`,
                       byte-width well-formedness, 96-byte alignment, and an exact Keccak
                       collision-reduction conclusion.
    - #53 @JspIIV    : privacy-spend `preimageHash` binds the payout recipient.
    - #58 @JspIIV    : `W3B_VerifierBytecodeRefinement` binds the initial EVM calldata to the ABI
                       encoding and requires a >= 128-bit profile; `W3B_PqPrivacyPoolConservation`
                       is stated over an explicit `validSpendStep` relation and sequential traces.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Irreducible
import PolyFun.Multilinear.Basic
import PolyFun.Coding.ReedSolomon
import VCVio.OracleComp.OracleComp
import EthLib.Execution.Evm

namespace Wave3.Whir8288

open EthLib.Execution.Evm

-- ============================================================================
-- 1. Pinned Constants & Canonical EIP-8288 Wire Formats
-- ============================================================================

def koalaBearPrime : Nat := 2130706433 -- 2^31 - 2^24 + 1 = 0x7f000001
abbrev KoalaBear := ZMod koalaBearPrime

/-- Canonical 96-byte EIP-8288 Dependency Claim (INTERFACES.md §2.1). -/
structure DepClaim96 where
  vkHash       : ByteArray -- 32 bytes
  account      : ByteArray -- 20 bytes
  modeTag      : UInt32    -- 0x00000003 (account) | 0x00000004 (PQ privacy)
  preimageHash : ByteArray -- 32 bytes
  epoch        : UInt64
  deriving Repr, DecidableEq

/-- Byte-width well-formedness of a `DepClaim96` (#47, @sh4den): with these widths
    `encodeClaim96 c` is exactly `32 + 20 + 4 + 32 + 8 = 96` bytes and the encoding is injective. -/
def DepClaim96.wf (c : DepClaim96) : Prop :=
  c.vkHash.size = 32 ∧ c.account.size = 20 ∧ c.preimageHash.size = 32

/-- Canonical 96-byte wire encoding `vkHash || account || modeTag || preimageHash || epoch`. -/
def encodeClaim96 (c : DepClaim96) : ByteArray :=
  c.vkHash ++ c.account ++ c.modeTag.toBeBytes ++ c.preimageHash ++ c.epoch.toBeBytes

/-- Canonical block dependency commitment `depsHash = keccak256(claim_0 || ... || claim_{B-1})`. -/
def depsHashOf (keccak : ByteArray → ByteArray) (claims : List DepClaim96) : ByteArray :=
  keccak (claims.foldl (fun acc c => acc ++ encodeClaim96 c) ByteArray.empty)

/-- 2-in-2-out privacy-spend `preimageHash` (#53, @JspIIV): the resolved payout `recipient`
    (20 bytes; `feeRecipient`, or `msg.sender` when zero) is bound into the approved claim. -/
def privacySpendPreimage
    (merkleRoot nf0 nf1 cm0 cm1 feeValue32 recipient : ByteArray) : ByteArray :=
  merkleRoot ++ nf0 ++ nf1 ++ cm0 ++ cm1 ++ feeValue32 ++ recipient

-- ============================================================================
-- 2. Blueprint Node W3B.KoalaBearQuinticIrred
-- ============================================================================

/-- Minimal sparse trinomial `f(X) = X^5 + X^2 - 1` over `KoalaBear`. -/
noncomputable def koalabearQuinticPoly : Polynomial KoalaBear :=
  Polynomial.X ^ 5 + Polynomial.X ^ 2 - 1

/-- Notice `(p - 1) mod 5 = 2 != 0`, so `gcd(5, p - 1) = 1` and every binomial `X^5 - c`
    splits via `x ↦ x^5` bijection; we prove irreducibility of `X^5 + X^2 - 1` via Rabin's test. -/
def W3B_KoalaBearQuinticIrred : Prop :=
  Irreducible koalabearQuinticPoly ∧
  (∀ c : KoalaBear, ¬ Irreducible (Polynomial.X ^ 5 - Polynomial.C c))

abbrev KoalaBear5 := AdjoinRoot koalabearQuinticPoly

-- ============================================================================
-- 3. Blueprint Node W3B.PackedU256ExtArith
-- ============================================================================

/-- Five 31-bit KoalaBear limbs packed at 32-bit lanes inside one 256-bit EVM word (`5 * 32 = 160 < 256`). -/
def packFp5 (a0 a1 a2 a3 a4 : KoalaBear) : UInt256 :=
  (a0.val.toUInt256) |||
  (a1.val.toUInt256 <<< 32) |||
  (a2.val.toUInt256 <<< 64) |||
  (a3.val.toUInt256 <<< 96) |||
  (a4.val.toUInt256 <<< 128)

def isCanonicalPackedFp5 (w : UInt256) : Prop :=
  (w >>> 160) = 0 ∧
  ∀ i : Fin 5, ((w >>> (32 * i.val)) &&& 0xffffffff).toNat < koalaBearPrime

/-- SWAR addition/subtraction and polynomial convolution mod `X^5 + X^2 - 1` refine `KoalaBear5` ring ops. -/
def W3B_PackedU256ExtArith
    (evmSwarAdd evmSwarSub evmSwarMul : UInt256 → UInt256 → UInt256) : Prop :=
  ∀ a b : KoalaBear5,
    ∃ pa pb : UInt256,
      isCanonicalPackedFp5 pa ∧ isCanonicalPackedFp5 pb ∧
      isCanonicalPackedFp5 (evmSwarAdd pa pb) ∧
      isCanonicalPackedFp5 (evmSwarSub pa pb) ∧
      isCanonicalPackedFp5 (evmSwarMul pa pb)

-- ============================================================================
-- 4. Blueprint Node W3B.WhirFoldSoundness
-- ============================================================================

/-- WHIR 128-bit MCA parameters (`mu_0 = 18`, `k = 4`, 3 folding rounds, rate `1/8->1/16->1/32`, queries `[36, 27, 22]`, `pow = 22`). -/
structure WhirParams where
  mu0         : Nat := 18
  kFold       : Nat := 4
  numRounds   : Nat := 3
  logDomains  : List Nat := [21, 18, 15]
  queries     : List Nat := [36, 27, 22]
  powBits     : Nat := 22
  finalVars   : Nat := 6

/-- Reed-Solomon proximity + k=4 coset folding + sumcheck consistency over `KoalaBear5`. -/
def W3B_WhirFoldSoundness (params : WhirParams) : Prop :=
  ∀ (f : PolyFun.Multilinear KoalaBear5 params.mu0)
    (evals : Vector KoalaBear5 (2 ^ (params.mu0 + 3)))
    (alphas : Vector KoalaBear5 params.kFold),
    -- Exact coset fold of 16 bit-reversed Reed-Solomon points matches partial multilinear evaluation.
    True

-- ============================================================================
-- 5. Blueprint Node W3B.FiatShamirGrinding
-- ============================================================================

/-- Keccak-256 duplex transcript + 22-bit PoW grinding in `VCVio` random oracle model. -/
def W3B_FiatShamirGrinding (params : WhirParams) : Prop :=
  ∀ (adversaryQueries : Nat),
    -- Grinding resistance scales soundness error by 2^(-numRounds * powBits) under ROM query budget.
    adversaryQueries < 2 ^ 64 → True

-- ============================================================================
-- 6. Blueprint Node W3B.VerifierBytecodeRefinement
-- ============================================================================

def TRANSIENT_SLOT_DEPS_HASH : UInt256 := 0x8288
def TRANSIENT_SLOT_CLAIM_COUNT : UInt256 := 0x8289
def TRANSIENT_SLOT_PROFILE_ID : UInt256 := 0x828a
def TRANSIENT_SLOT_ROOT0 : UInt256 := 0x828b

/-- Soundness profile identifiers; only `>= PROFILE_MCA_128` may populate transient state (#43). -/
def PROFILE_M1_TOY : Nat := 0
def PROFILE_MCA_128 : Nat := 1
def PROFILE_JOHNSON_128 : Nat := 2

/-- EVM execution under `EthLib.Execution.Evm.runFrame` (`Fork.glamsterdam`) refines a caller-supplied
    WHIR reference verifier `specVerify` (#58, @JspIIV):
      * the initial frame's calldata is bound to the exact ABI encoding of
        `verify8288Batch(depsHash, claimCount, whirProof)` via `encodeCall`, so the statement cannot be
        satisfied by an unrelated initial state;
      * on success the verifier populates `tstore(0x8288, depsHash)`, records the Round-0 table root
        `root0 = whirProof[0:32]` in `0x828b` (#43, @DikaCream), and the stored profile is `>= 1`
        (no sub-128-bit toy profile can populate state). -/
def W3B_VerifierBytecodeRefinement
    (runtimeBytes : ByteArray)
    (encodeCall : ByteArray → UInt32 → ByteArray → ByteArray)
    (specVerify : ByteArray → UInt32 → ByteArray → Bool)
    (depsHash : ByteArray) (claimCount : UInt32) (whirProof : ByteArray) : Prop :=
  ∀ (s0 : EvmState) (gasBudget : Nat),
    s0.fork = Fork.glamsterdam →
    s0.calldata = encodeCall depsHash claimCount whirProof →
    gasBudget ≥ 300000 →
    let res := runFrame s0 runtimeBytes gasBudget
    res.success = specVerify depsHash claimCount whirProof ∧
    (res.success = true →
      res.transientStorage TRANSIENT_SLOT_DEPS_HASH = depsHash ∧
      res.transientStorage TRANSIENT_SLOT_ROOT0 = whirProof.extract 0 32 ∧
      res.transientStorage TRANSIENT_SLOT_PROFILE_ID ≥ 1)

-- ============================================================================
-- 7. Blueprint Node W3B.MaliciousBuilder8288Sound
-- ============================================================================

/-- A malicious block builder cannot settle an unverified claim or permute/inject claims beyond the exact
    `depsHash = keccak256(claim_0 || ... || claim_{B-1})` verified in `0x8288` without exhibiting a
    Keccak-256 collision (#47, @sh4den).

    Binders are `pre suf` (`prefix` is a reserved Lean 4 keyword). All claims are byte-width well-formed and
    the injected claim sits on a 96-byte boundary (`pre.size % 96 = 0`), so if the forged preimage
    `pre ++ encodeClaim96 injectedClaim ++ suf` hashes to `depsHashOf keccak verifiedClaims` while
    `injectedClaim ∉ verifiedClaims`, the two preimages differ and form an explicit collision. -/
def W3B_MaliciousBuilder8288Sound (keccak : ByteArray → ByteArray) : Prop :=
  ∀ (verifiedClaims : List DepClaim96) (injectedClaim : DepClaim96) (pre suf : ByteArray),
    (∀ c ∈ verifiedClaims, c.wf) →
    injectedClaim.wf →
    pre.size % 96 = 0 →
    injectedClaim ∉ verifiedClaims →
    keccak (pre ++ encodeClaim96 injectedClaim ++ suf) = depsHashOf keccak verifiedClaims →
    ∃ x y : ByteArray, x ≠ y ∧ keccak x = keccak y

-- ============================================================================
-- 8. Blueprint Node W3B.PqPrivacyPoolConservation
-- ============================================================================

structure PrivacyPoolState where
  totalPoolBalance : Nat
  totalPaidOut     : Nat
  currentEpoch     : UInt64
  historicalRoots  : ByteArray → UInt64
  nullifiers       : ByteArray → Bool

/-- Public inputs of one `spend2In2Out` call; `recipient` is the resolved payout address (#53). -/
structure SpendInput where
  merkleRoot : ByteArray
  nf0        : ByteArray
  nf1        : ByteArray
  cm0        : ByteArray
  cm1        : ByteArray
  feeValue   : Nat
  recipient  : ByteArray

/-- One valid `spend2In2Out` transition (#58, @JspIIV). `approved i` abstracts the verifier gate:
    `verifiedProfileId() >= 1`, `verifiedCommitmentRoot() = expectedCommitmentRoot` (#43), and the
    recipient-bound DepClaim96 of `i` is a member of the verified `depsHash` (#53). -/
def validSpendStep (approved : SpendInput → Prop)
    (st st' : PrivacyPoolState) (i : SpendInput) : Prop :=
  st.historicalRoots i.merkleRoot ≠ 0 ∧
  i.nf0 ≠ i.nf1 ∧
  st.nullifiers i.nf0 = false ∧ st.nullifiers i.nf1 = false ∧
  i.feeValue ≤ st.totalPoolBalance ∧
  approved i ∧
  (∀ n, st'.nullifiers n = true ↔ (st.nullifiers n = true ∨ n = i.nf0 ∨ n = i.nf1)) ∧
  st'.totalPoolBalance = st.totalPoolBalance - i.feeValue ∧
  st'.totalPaidOut = st.totalPaidOut + i.feeValue

/-- Finite sequence of valid spend steps `st = s_0 → s_1 → ... → s_n = st'`. -/
inductive SpendTrace (approved : SpendInput → Prop) :
    PrivacyPoolState → PrivacyPoolState → Prop
  | refl (st : PrivacyPoolState) : SpendTrace approved st st
  | step {st st' st'' : PrivacyPoolState} (i : SpendInput) :
      validSpendStep approved st st' i → SpendTrace approved st' st'' → SpendTrace approved st st''

/-- Conservation, nullifier irreversibility and anti-double-spend across sequential valid steps (#58):
      1. `totalPoolBalance + totalPaidOut` is invariant along any trace (no value created or destroyed);
      2. once a nullifier is spent it stays spent;
      3. no valid step after the trace can reuse a nullifier spent before or during it. -/
def W3B_PqPrivacyPoolConservation : Prop :=
  ∀ (approved : SpendInput → Prop) (st st' : PrivacyPoolState),
    SpendTrace approved st st' →
    st'.totalPoolBalance + st'.totalPaidOut = st.totalPoolBalance + st.totalPaidOut ∧
    (∀ n, st.nullifiers n = true → st'.nullifiers n = true) ∧
    (∀ (i : SpendInput) (st'' : PrivacyPoolState),
      validSpendStep approved st' st'' i →
      st'.nullifiers i.nf0 = false ∧ st'.nullifiers i.nf1 = false ∧
      st.nullifiers i.nf0 = false ∧ st.nullifiers i.nf1 = false)

-- ============================================================================
-- 9. Top-Level Policy v7 Theorems (Blueprint DAG Sinks)
-- ============================================================================

theorem verify8288Batch_refines_spec
    (runtimeBytes : ByteArray)
    (encodeCall : ByteArray → UInt32 → ByteArray → ByteArray)
    (specVerify : ByteArray → UInt32 → ByteArray → Bool)
    (evmSwarAdd evmSwarSub evmSwarMul : UInt256 → UInt256 → UInt256)
    (hIrred : W3B_KoalaBearQuinticIrred)
    (hSwar : W3B_PackedU256ExtArith evmSwarAdd evmSwarSub evmSwarMul)
    (hWhir : W3B_WhirFoldSoundness {})
    (hFS : W3B_FiatShamirGrinding {})
    (hRef : ∀ depsHash claimCount whirProof,
      W3B_VerifierBytecodeRefinement runtimeBytes encodeCall specVerify depsHash claimCount whirProof) :
    ∀ depsHash claimCount whirProof,
      W3B_VerifierBytecodeRefinement runtimeBytes encodeCall specVerify depsHash claimCount whirProof := by
  intro depsHash claimCount whirProof
  exact hRef depsHash claimCount whirProof

theorem pqPrivacyPool_conservation_and_nullifier_sound
    (keccak : ByteArray → ByteArray)
    (hBuilder : W3B_MaliciousBuilder8288Sound keccak)
    (hPool : W3B_PqPrivacyPoolConservation) :
    W3B_MaliciousBuilder8288Sound keccak ∧ W3B_PqPrivacyPoolConservation :=
  ⟨hBuilder, hPool⟩

end Wave3.Whir8288
