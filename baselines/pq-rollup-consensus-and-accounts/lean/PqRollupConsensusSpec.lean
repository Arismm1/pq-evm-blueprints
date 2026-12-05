/-
  Copyright (c) 2026 pq-evm-blueprints contributors. Released under the MIT license.

  Blueprint `pq-rollup-consensus-and-accounts` (workstream W3-D), track `pq-evm-blueprints`,
  `Policy v7` (Lean 4.36.0, Mathlib `fc4f59e5`).

  Target propositions for the seven `W3D.*` blueprint nodes. This file is a SPECIFICATION
  scaffold: it defines the objects and the `Prop`s that contributors prove; it proves only small
  non-vacuity witnesses showing that each target's hypotheses are satisfiable.

  Scope notes (read before choosing a node):
  * Hashes are modelled as abstract functions `H : α → β`. Statements are reductions of the form
    "bad event ⇒ explicit collision/preimage witness" plus concrete-security arithmetic. Lifting
    the oracle-game part to the QROM must import `QuantumFoundations` / `VCVio`; this scaffold is
    Mathlib-only so that it builds against the pinned Mathlib alone.
  * EVM refinement and gas obligations (`W3D.SphincsMinus3204YulVerifier`,
    `W3D.Erc4337HybridSunsetAccount`, `W3D.StatelessPqVrfEvm`) are stated against an abstract
    `impl` here; a credited proof must instantiate `impl` with `EthLib.Execution.Evm` execution
    of the exact runtime bytecode. Gas figures are never accepted as stipulated constants: they
    must come from the refinement plus a reproducible `revm` / Glamsterdam measurement.

  Reference contracts: `../contracts/PqSeedRatchetAndHybridAccount.sol`.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Wave3.RollupPq

open Finset

/-! ## Shared concrete-security helpers -/

/-- `ε ≤ 2^-bits` over `ℚ`. -/
def SecureTo (bits : ℕ) (ε : ℚ) : Prop := ε ≤ 1 / (2 : ℚ) ^ bits

/-- Standard quantum (Grover-optimal) search bound shape `c·(q+1)^2 / 2^n` for finding one of
    `targets` marked points among `2^n` with `q` quantum queries. The constant `4` is the value
    the QROM proofs must justify (e.g. via Zhandry's compressed oracle). -/
def groverBound (targets q n : ℕ) : ℚ := 4 * targets * ((q : ℚ) + 1) ^ 2 / (2 : ℚ) ^ n

/-! ## Node 1 — `W3D.L1PrevrandaoRollupBias` -/

/-- Hypergeometric upper tail: probability that a uniformly random `k`-subset of `N` validators,
    `a` of them adversarial, contains at least `t` adversarial members. -/
def hyperTail (N a k t : ℕ) : ℚ :=
  (∑ j ∈ Icc t k, ((a.choose j : ℚ) * ((N - a).choose (k - j) : ℚ))) / (N.choose k : ℚ)

/-- Capture probability when the adversary may choose among `m` independent uniform committee
    draws (selective submission / timing within one PREVRANDAO epoch). -/
def selectiveCapture (p : ℚ) (m : ℕ) : ℚ := 1 - (1 - p) ^ m

/-- Rollup execution cadence against the L1 PREVRANDAO cadence (milliseconds). -/
structure RollupTiming where
  l1SlotMillis : ℕ
  l2BlockMillis : ℕ
  l2_pos : 0 < l2BlockMillis
  /-- At least two L2 blocks observe the same PREVRANDAO value. -/
  finer : 2 * l2BlockMillis ≤ l1SlotMillis

/-- Number of L2 slots sharing one PREVRANDAO value. -/
def RollupTiming.window (τ : RollupTiming) : ℕ := τ.l1SlotMillis / τ.l2BlockMillis

/-- Target of `Wave3.RollupPq.prevrandao_selective_bias`.

    For every cadence with `≥ 2` L2 slots per L1 slot and every non-degenerate committee capture
    probability `p = hyperTail N a k t ∈ (0,1)`, choosing among the `m = τ.window` draws strictly
    increases capture probability, and the boost is at most the union bound `m·p`.
    (The modelling step "distinct L2 slots yield independent uniform draws" is the ROM content
    the proof must justify for the concrete seed derivation.) -/
def PrevrandaoSelectiveBias : Prop :=
  ∀ (τ : RollupTiming) (N a k t : ℕ), t ≤ k → k ≤ N →
    0 < hyperTail N a k t → hyperTail N a k t < 1 →
      hyperTail N a k t < selectiveCapture (hyperTail N a k t) τ.window ∧
      selectiveCapture (hyperTail N a k t) τ.window ≤ τ.window * hyperTail N a k t

/-- Non-vacuity: a 250 ms rollup under 12 s L1 slots has a 48-slot window. -/
def arbitrumLikeTiming : RollupTiming :=
  { l1SlotMillis := 12000, l2BlockMillis := 250, l2_pos := by norm_num, finer := by norm_num }

theorem arbitrumLikeTiming_window : arbitrumLikeTiming.window = 48 := by
  simp [RollupTiming.window, arbitrumLikeTiming]

/-- Non-vacuity: `hyperTail 2 1 1 1 = 1/2 ∈ (0,1)`. -/
theorem hyperTail_witness : hyperTail 2 1 1 1 = 1 / 2 := by
  simp [hyperTail]

/-! ## Node 2 — `W3D.HashOnionSeedRatchet` -/

section HashOnion

variable {α : Type} [DecidableEq α]

/-- Hash onion `H^[n] s`; the operator registers `onion H s n` as its first tip. -/
def onion (H : α → α) (s : α) (n : ℕ) : α := H^[n] s

/-- The contract accepts preimage `p` against `tip` iff `H p = tip`. -/
def Accepts (H : α → α) (tip p : α) : Prop := H p = tip

/-- Seed update `seed' = G (seed, p)`; `G` models `keccak256(DOMAIN || seed || p)`. -/
def advance (G : α × α → α) (seed p : α) : α := G (seed, p)

/-- Seeds of `k` queues after the operator assigns its next `k` chain preimages `ps` to queues
    in the order given by permutation `σ` (queue `i` receives `ps (σ i)`). -/
def assignSeeds {k : ℕ} (G : α × α → α) (seeds : Fin k → α) (ps : Fin k → α)
    (σ : Equiv.Perm (Fin k)) : Fin k → α :=
  fun i => advance G (seeds i) (ps (σ i))

/-- Position-bound slot commitment. `committedLeaf s` is the unique leaf that the operator's
    fixed-depth Merkle root fixes at position `s - startSlot` (position binding of the root is a
    standard Merkle lemma; cf. credited `pr-13-d9068cdb5bbc-fc16fb69f66f`, duplicate Keccak
    column openings ⇒ Keccak collision). -/
structure SlotCommitment where
  /-- Leaf hash, models `keccak256(LEAF_DOMAIN || chainid || this || operator || slot || p)`. -/
  leaf : ℕ × α → α
  committedLeaf : ℕ → α

/-- Target of `Wave3.RollupPq.hashOnion_ratchet_sound`.

    (a) Single-queue uniqueness: any accepted reveal against chain element `onion H s (i+1)` is
        `onion H s i`, or yields an explicit `H`-collision (0 bits of grinding; the operator's
        only freedom is publish-or-withhold).
    (b) Multi-queue ordering bias: with `k` queues fed from one chain, the set of reachable
        seed vectors has at most `k!` elements, and exactly `k!` whenever `G` is injective and the
        preimages are pairwise distinct (the bias is tight).
    (c) Slot-indexed repair: against a position-bound commitment, two accepted reveals for the
        same slot are equal or yield a `leaf`-collision on distinct inputs, so every queue
        advanced in that slot receives the same preimage (0 ordering bias).
    (d) Outsider security arithmetic: a `q`-query quantum adversary inverting a 256-bit tip has
        Grover-shaped advantage `≤ 2^-128` whenever `q + 1 ≤ 2^63`.
    The `≤ 15,000` gas part of the node is an EVM obligation on the reference contract and is
    not stated here. -/
def HashOnionRatchetSound : Prop :=
  -- (a)
  (∀ (H : α → α) (s : α) (i : ℕ) (p : α), Accepts H (onion H s (i + 1)) p →
      p = onion H s i ∨ (p ≠ onion H s i ∧ H p = H (onion H s i))) ∧
  -- (b)
  (∀ (k : ℕ) (G : α × α → α) (seeds ps : Fin k → α),
      (Finset.univ.image (assignSeeds G seeds ps)).card ≤ k.factorial ∧
      (Function.Injective G → Function.Injective ps →
        (Finset.univ.image (assignSeeds G seeds ps)).card = k.factorial)) ∧
  -- (c)
  (∀ (C : SlotCommitment (α := α)) (slot : ℕ) (p p' : α),
      C.leaf (slot, p) = C.committedLeaf slot → C.leaf (slot, p') = C.committedLeaf slot →
      p = p' ∨ (p ≠ p' ∧ C.leaf (slot, p) = C.leaf (slot, p'))) ∧
  -- (d)
  (∀ q : ℕ, q + 1 ≤ 2 ^ 63 → SecureTo 128 (groverBound 1 q 256))

end HashOnion

/-- Non-vacuity of (b): there are `3! = 6` orderings of three queues. -/
theorem three_queue_orderings : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Fintype.card_perm, Nat.factorial]

/-! ## Node 3 — `W3D.WeightedRejectionSortition` -/

/-- Accepted (index, coin) pairs of one rejection-sampling trial: draw `i` uniformly from the
    validators not yet selected, `u` uniformly from `[0, M)`, accept iff `u < w i`. -/
def acceptedPairs {n : ℕ} (w : Fin n → ℕ) (M : ℕ) (S : Finset (Fin n)) :
    Finset (Fin n × Fin M) :=
  (Finset.univ.filter fun x : Fin n × Fin M => x.1 ∉ S ∧ (x.2 : ℕ) < w x.1)

/-- Remaining stake after removing the already-selected set `S`. -/
def remainingStake {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· ∉ S), w i

/-- Binomial upper tail `P[Bin(k, β) ≥ t]`. -/
def binomTail (k t : ℕ) (β : ℚ) : ℚ :=
  ∑ j ∈ Icc t k, (k.choose j : ℚ) * β ^ j * (1 - β) ^ (k - j)

/-- Target of `Wave3.RollupPq.weighted_rejection_sortition_exact`.

    (a) Exactness: for any cap `M ≥ max w` (no prefix-sum rebuild needed when stakes change, as
        long as the cap stays an upper bound), conditional on acceptance, validator `j ∉ S` is
        selected with probability exactly `w j / remainingStake w S`; selected validators get 0.
    (b) Per-draw adversarial bound: after removing at most `k-1` validators (any mix of honest
        set `R` and adversarial set `X`), the adversary's conditional draw probability is at most
        `β' = A / (W - (k-1)·hmax)`, where `A` is adversarial stake and `hmax` bounds every honest
        stake. Stochastic domination then gives capture `≤ binomTail k t β'`.
    (c) Concrete committee figure: `binomTail 5 3 (1/3) = 17/81` (5-validator majority). -/
def WeightedRejectionSortitionExact : Prop :=
  -- (a)
  (∀ (n M : ℕ) (w : Fin n → ℕ) (S : Finset (Fin n)) (j : Fin n),
      (∀ i, w i ≤ M) → 0 < remainingStake w S →
      (((acceptedPairs w M S).filter (·.1 = j)).card : ℚ) / ((acceptedPairs w M S).card : ℚ) =
        if j ∈ S then 0 else (w j : ℚ) / (remainingStake w S : ℚ)) ∧
  -- (b)
  (∀ (n k : ℕ) (w : Fin n → ℕ) (adv : Finset (Fin n)) (R X : Finset (Fin n)) (hmax : ℕ),
      R ∩ adv = ∅ → X ⊆ adv → R.card + X.card ≤ k - 1 → (∀ i ∉ adv, w i ≤ hmax) →
      (k - 1) * hmax < ∑ i, w i →
      ((∑ i ∈ adv \ X, w i : ℕ) : ℚ) / ((∑ i ∈ Finset.univ \ (R ∪ X), w i : ℕ) : ℚ) ≤
        ((∑ i ∈ adv, w i : ℕ) : ℚ) / (((∑ i, w i : ℕ) : ℚ) - ((k - 1) * hmax : ℕ))) ∧
  -- (c)
  binomTail 5 3 (1 / 3) = 17 / 81

/-! ## Node 4 — `W3D.StatelessPqVrfEvm` -/

/-- A stateless, input-bound VRF: `pk = commit sk`, `(y, π) = eval sk x`. -/
structure Vrf (SK PK X Y Pf : Type) where
  commit : SK → PK
  eval : SK → X → Y × Pf
  verify : PK → X → Y → Pf → Bool

/-- VRF input fixed by the protocol (no operator choice): `(seed, epoch, slot, queueId)`. -/
structure VrfInput (Seed Q : Type) where
  seed : Seed
  epoch : ℕ
  slot : ℕ
  queue : Q

/-- An explicit collision witness for `H`: two distinct inputs with the same image. -/
def HasCollision {Dom Cod : Type} (H : Dom → Cod) : Prop :=
  ∃ a b : Dom, a ≠ b ∧ H a = H b

/-- Target of `Wave3.RollupPq.stateless_pq_vrf_gas_bound` (algebraic part).

    Completeness, uniqueness (for every `pk` and input at most one output verifies, unless the
    proof exhibits an explicit collision `HasCollision H` of the hash `H` the construction is
    built from), and the resulting zero ordering freedom: across any list of queues, accepted
    outputs are a function of `(pk, inputs)` only.

    History: this target previously took an unconstrained `(collision : Prop)`, so
    `StatelessPqVrfSound V True` collapsed to completeness. `pq-evm-blueprints#91` (`JspIIV`)
    surfaced that vacuity and cleared the algebraic Merkle slot-table VRF reduction to an
    explicit `a ≠ b ∧ H a = H b` witness; the escape is now pinned to `HasCollision H`
    (see `not_statelessPqVrfSound_of_injective_accepts_two`). New submissions on
    `W3D.StatelessPqVrfEvm` must not re-prove an algebraic Merkle slot table alone: remaining
    credit requires the `VCVio` / `QuantumFoundations` pseudorandomness proof (`≥ 128` bits)
    and/or the executable `EthLib.Execution.Evm` bytecode refinement with `revm` gas rungs
    (`≤ 250k → ≤ 100k → ≤ 50k`). -/
def StatelessPqVrfSound {SK PK Seed Q Y Pf Dom Cod : Type}
    (V : Vrf SK PK (VrfInput Seed Q) Y Pf) (H : Dom → Cod) : Prop :=
  (∀ sk x, V.verify (V.commit sk) x (V.eval sk x).1 (V.eval sk x).2 = true) ∧
  (∀ pk x y y' π π', V.verify pk x y π = true → V.verify pk x y' π' = true →
      y = y' ∨ HasCollision H) ∧
  (∀ pk (xs : List (VrfInput Seed Q)) (ys ys' : List (Y × Pf)),
      (hy : ys.length = xs.length) → (hy' : ys'.length = xs.length) →
      (∀ i (h : i < xs.length), V.verify pk xs[i] (ys[i]'(by omega)).1 (ys[i]'(by omega)).2 = true) →
      (∀ i (h : i < xs.length), V.verify pk xs[i] (ys'[i]'(by omega)).1 (ys'[i]'(by omega)).2 = true) →
      ys.map Prod.fst = ys'.map Prod.fst ∨ HasCollision H)

/-- An injective hash has no collision witness. -/
theorem not_hasCollision_of_injective {Dom Cod : Type} {H : Dom → Cod}
    (hH : Function.Injective H) : ¬ HasCollision H := by
  rintro ⟨a, b, hab, hEq⟩
  exact hab (hH hEq)

/-- Anti-vacuity (closes the `collision := True` loophole, `pq-evm-blueprints#91`): under an
    injective `H`, a verifier accepting two distinct outputs `y₁ ≠ y₂` on the same `(pk, x)`
    cannot satisfy `StatelessPqVrfSound V H`. -/
theorem not_statelessPqVrfSound_of_injective_accepts_two {SK PK Seed Q Y Pf Dom Cod : Type}
    (V : Vrf SK PK (VrfInput Seed Q) Y Pf) {H : Dom → Cod} (hH : Function.Injective H)
    (pk : PK) (x : VrfInput Seed Q) (y₁ y₂ : Y) (π₁ π₂ : Pf) (hne : y₁ ≠ y₂)
    (h₁ : V.verify pk x y₁ π₁ = true) (h₂ : V.verify pk x y₂ π₂ = true) :
    ¬ StatelessPqVrfSound V H := by
  rintro ⟨-, huniq, -⟩
  rcases huniq pk x y₁ y₂ π₁ π₂ h₁ h₂ with h | h
  · exact hne h
  · exact not_hasCollision_of_injective hH h

/-- The accept-everything verifier (the instance that was trivially sound with
    `collision := True`). -/
def acceptAllVrf : Vrf Unit Unit (VrfInput Unit Unit) Bool Unit where
  commit _ := ()
  eval _ _ := (true, ())
  verify _ _ _ _ := true

/-- Concrete anti-vacuity witness: `acceptAllVrf` fails `StatelessPqVrfSound` for `H := id`. -/
theorem acceptAllVrf_not_sound : ¬ StatelessPqVrfSound acceptAllVrf (id : Bool → Bool) :=
  not_statelessPqVrfSound_of_injective_accepts_two acceptAllVrf Function.injective_id ()
    ⟨(), 0, 0, ()⟩ true false () () (by decide) rfl rfl

/-! ## Node 5 — `W3D.QromCommitRevealVoting` -/

/-- Fixed-width commit-reveal preimage
    `domain || txId || round || validator || vote || salt`. -/
structure CommitPreimage (D T V B Salt : Type) where
  domain : D
  txId : T
  round : ℕ
  validator : V
  vote : B
  salt : Salt
  deriving DecidableEq

/-- Target of `Wave3.RollupPq.qrom_commit_reveal_sound` (reduction + arithmetic part).

    (a) Binding / non-malleability: two openings of one commitment that differ in any field
        (in particular vote, round, validator or domain, i.e. cross-round / cross-validator
        replay) yield an explicit collision of `H ∘ encode`, provided `encode` is injective
        (fixed-width fields).
    (b) Hiding arithmetic: with `256`-bit salts, `|votes| ≤ 2^8` and `q + 1 ≤ 2^59` queries,
        the Grover-shaped bound is `≤ 2^-128`. The QROM proof must show the adversary's advantage
        is bounded by `groverBound |votes| q 256`. -/
def QromCommitRevealSound : Prop :=
  (∀ {D T V B Salt W Out : Type} (encode : CommitPreimage D T V B Salt → W) (H : W → Out)
      (o o' : CommitPreimage D T V B Salt),
      Function.Injective encode → H (encode o) = H (encode o') → o ≠ o' →
      encode o ≠ encode o' ∧ H (encode o) = H (encode o')) ∧
  (∀ q votes : ℕ, q + 1 ≤ 2 ^ 59 → votes ≤ 2 ^ 8 → SecureTo 128 (groverBound votes q 256))

/-! ## Node 6 — `W3D.SphincsMinus3204YulVerifier` -/

/-- SPHINCS- (FORS+C, WOTS+C) parameter tuple. -/
structure SphincsMinusParams where
  n : ℕ
  h : ℕ
  d : ℕ
  k : ℕ
  a : ℕ
  z : ℕ
  w : ℕ
  l : ℕ
  /-- WOTS+C target checksum-free digit sum. -/
  T : ℕ
  /-- Signature size in bytes (from the certified parameter ledger). -/
  sigBytes : ℕ
  /-- Verifier hash calls (ledger count). -/
  verifierHashes : ℕ

/-- The certified 3,204 B / 316-hash single-tree set (`q_s = 2^16`). -/
def sphincsMinus3204 : SphincsMinusParams :=
  { n := 16, h := 13, d := 1, k := 10, a := 16, z := 16, w := 16, l := 32, T := 335,
    sigBytes := 3204, verifierHashes := 316 }

/-- WOTS+C chain steps the verifier performs: `l·(w-1) - T`. -/
def SphincsMinusParams.wotsVerifySteps (P : SphincsMinusParams) : ℕ := P.l * (P.w - 1) - P.T

/-- Sanity: 145 remaining WOTS+C chain steps; `7,856 B / 3,204 B ≥ 2.45`. -/
theorem sphincsMinus3204_sanity :
    sphincsMinus3204.wotsVerifySteps = 145 ∧ 245 * sphincsMinus3204.sigBytes ≤ 100 * 7856 := by
  refine ⟨by decide, by decide⟩

/-- Target of `Wave3.RollupPq.sphincsMinus3204_yul_refines_spec`: the deployed verifier `impl`
    (instantiated with `EthLib.Execution.Evm` execution of the exact runtime bytecode on
    calldata `(pk, msg, sig)`) agrees with the SPHINCS- specification `spec` on every input of
    the right length, and every accepting or rejecting run stays within `gasCap` execution gas
    (`gasCap = 150,000` for the rung). `gasUsed` must be the refined EVM gas, not a formula. -/
def SphincsMinusRefines {I : Type} (P : SphincsMinusParams) (wellSized : I → Prop)
    (impl spec : I → Bool) (gasUsed : I → ℕ) (gasCap : ℕ) : Prop :=
  P = sphincsMinus3204 ∧ ∀ x, wellSized x → impl x = spec x ∧ gasUsed x ≤ gasCap

/-! ## Node 7 — `W3D.Erc4337HybridSunsetAccount` -/

/-- Abstract account state relevant to authorization. -/
structure AccountState (Addr PqKey : Type) where
  ecdsaOwner : Option Addr
  pqKey : PqKey
  ecdsaRetired : Bool

/-- Which credentials a call presented. -/
structure Credentials where
  ecdsaOk : Bool
  pqOk : Bool

/-- Authorization rule of the reference `HybridPq4337Account`. -/
def authorized {Addr PqKey : Type} (s : AccountState Addr PqKey) (c : Credentials) : Bool :=
  if s.ecdsaRetired then c.pqOk else c.ecdsaOk && c.pqOk

/-- Target of `Wave3.RollupPq.erc4337_hybrid_sunset_no_bypass`, over an abstract transition
    system `step` whose instantiation is the account bytecode under `EthLib.Execution.Evm`
    (every entry point: `validateUserOp`, `execute`, `isValidSignature`, admin, fallback,
    receive; plus EntryPoint and EIP-7702 delegation contexts).

    (a) The fuse is monotone: once `ecdsaRetired`, every reachable state stays retired.
    (b) No ECDSA-only path: any state change requires `authorized` credentials, so in particular
        after the sunset a call with `pqOk = false` never changes state.
    (c) The legacy key stays erased: if a retired state has no ECDSA owner, neither does any
        successor (no post-sunset re-arming of an ECDSA signer via any entry point). -/
def HybridSunsetNoBypass {Addr PqKey Call : Type}
    (step : AccountState Addr PqKey → Call → Credentials → AccountState Addr PqKey) : Prop :=
  (∀ s call c, s.ecdsaRetired = true → (step s call c).ecdsaRetired = true) ∧
  (∀ s call c, step s call c ≠ s → authorized s c = true) ∧
  (∀ s call c, s.ecdsaRetired = true → s.ecdsaOwner = none → (step s call c).ecdsaOwner = none)

/-- Non-vacuity: the reference rule rejects ECDSA-only credentials in both phases. -/
theorem authorized_rejects_ecdsa_only {Addr PqKey : Type} (s : AccountState Addr PqKey) :
    authorized s ⟨true, false⟩ = false := by
  unfold authorized; split <;> rfl

end Wave3.RollupPq
