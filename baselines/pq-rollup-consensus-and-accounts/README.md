# Rollup Consensus Seed Ratchets, PQ-VRF, QROM Commit-Reveal, & ERC-4337 Hybrid Accounts (`W3-D`)

Reference baseline for blueprint [`pq-rollup-consensus-and-accounts`](../../blueprints/pq-rollup-consensus-and-accounts.blueprint.json). It gives the seven `W3D.*` nodes compilable contracts, measured gas, and Lean target propositions to beat or prove. MIT licensed. Unaudited research code, not for production.

| File | Contents |
| --- | --- |
| [`contracts/PqSeedRatchetAndHybridAccount.sol`](contracts/PqSeedRatchetAndHybridAccount.sol) | `PqHashOnionSeedRatchet` (single-tip `advanceSeed` + position-bound `advanceSeedSlotIndexed`), `IPqSignatureVerifier`, `HybridPq4337Account` (ERC-4337 v0.7 + ERC-1271, one-way `sunsetEcdsa()` fuse) |
| [`lean/PqRollupConsensusSpec.lean`](lean/PqRollupConsensusSpec.lean) | `Wave3.RollupPq` target `Prop`s for all 7 nodes, plus small non-vacuity witnesses (Mathlib-only, Lean `4.36.0`) |

## 1. Seed ratchet (`W3D.HashOnionSeedRatchet`)

- **Single-tip `advanceSeed(queueId, preimage)`:** requires `keccak256(preimage) == operatorTip[msg.sender]`. It then sets `operatorTip = preimage` and `queueSeed[q] = keccak256(SEED_DOMAIN ‖ seed ‖ preimage)`.
  - **One queue:** the reveal is fixed by the commitment, so the operator can only publish or withhold. That is 0 bits of grinding.
  - **`k ≥ 2` queues on one chain:** the operator picks which queue consumes which of its next `k` preimages. That gives up to `k!` reachable seed vectors, and exactly `k!` when `G` is injective.
- **Slot-indexed `advanceSeedSlotIndexed(queueId, slot, preimage, proof)`:**
  - Each operator commits a fixed-depth Merkle root. The leaf for `slot` sits at position `slot − startSlot` and equals `keccak256(LEAF_DOMAIN ‖ chainid ‖ this ‖ operator ‖ slot ‖ preimage)`.
  - `slot` must equal the current slot, and each queue advances at most once per slot.
  - Every queue advanced in a slot consumes the same preimage, so the operator has no ordering freedom left. Only publish-or-withhold remains.
- **The tree must be position-bound.** With sorted-pair (commutative) hashing, an operator can commit two leaves for the same slot and choose between them at reveal time. That brings back 1 bit of choice per slot. The reference contract derives each left/right step from the bits of `slot − startSlot` and requires `proof.length == treeDepth`.

## 2. Hybrid account (`W3D.Erc4337HybridSunsetAccount`)

`validateUserOp` and `isValidSignature` share one authorization rule:

| Phase | `signature` encoding | Accepted iff |
| --- | --- | --- |
| `ecdsaRetired == false` | `abi.encode(bytes ecdsaSig, bytes pqSig)` | `ecrecover` (low-`s`, `v ∈ {27,28}`) `== ecdsaOwner` **AND** `pqVerifier.verify(pqPubKey, hash, pqSig)` |
| `ecdsaRetired == true` | `pqSig` | `pqVerifier.verify(pqPubKey, hash, pqSig)` only |

- **No ECDSA-only path in any phase.** The account has no owner-only admin, guardian recovery, modules, fallback handler, `delegatecall`, or upgrade hook.
- **Admin is `onlySelf`.** `sunsetEcdsa`, `rotatePqKey`, and `rotateEcdsaOwner` are reachable only through a validated user op.
- **The sunset is permanent.** `sunsetEcdsa()` sets `ecdsaRetired = true` and deletes `ecdsaOwner`. No code path resets the flag, and `rotateEcdsaOwner` reverts after the sunset.
- **Signature failures return `1`** instead of reverting, as ERC-4337 requires. Malformed hybrid encodings decode to empty signatures and are rejected.
- **EIP-7702 caveat.** Deploy this as a regular contract. If an EOA delegates to this code via EIP-7702, its secp256k1 key can still send transactions and re-delegate, and contract logic cannot stop that. Closing that path needs protocol-level retirement (see `EIPAA.IrreversibleEcdsaRetirement` in `pq-account-eips`).
- **ERC-7562.** `pqVerifier` must be a pure function of its inputs (no storage reads) for unstaked validation.

## 3. Measurements

**Compiler:** `solc 0.8.37+commit.f401782d`, `--optimize` (200 runs). It reports **0 warnings and 0 errors** with both the default EVM version and `--evm-version osaka`.

| Contract | Runtime bytecode |
| --- | ---: |
| `PqHashOnionSeedRatchet` | **2,852 B** |
| `HybridPq4337Account` | **4,203 B** |

**Gas:** measured on `anvil --hardfork prague` (Foundry, `solc 0.8.30`, optimizer 200), one transaction per call.

- **Execution gas** is `gasUsed − 21,000 − calldata`, using Prague calldata pricing (4/16 gas per zero/non-zero byte).
- **Glamsterdam total** reprices calldata at a flat 16 gas/byte.

| Call (steady state: storage already non-zero) | Calldata | Tx `gasUsed` (Prague) | Execution gas | Glamsterdam total (16 gas/B) |
| --- | ---: | ---: | ---: | ---: |
| `advanceSeed` | 68 B | 34,890 | **≈ 12,802** | ≈ 34,890 |
| `advanceSeed`, first write to a queue (`0 → x` seed) | 68 B | 51,990 | ≈ 29,902 | — |
| `advanceSeedSlotIndexed`, depth 2 | 228 B | 42,635 | **≈ 19,079** | ≈ 43,727 |
| `advanceSeedSlotIndexed`, depth 20 | 804 B | 55,790 | **≈ 23,018** | ≈ 56,882 |
| `advanceSeedSlotIndexed`, first slot for a queue | 804 B | 89,991 | — | — |

- **Single-tip storage cost.** Most of `advanceSeed`'s execution gas is two cold `SLOAD`s plus two non-zero→non-zero `SSTORE`s (≈ 10k). A ≈ 5k figure would need one of those writes removed, for example by emitting the seed instead of storing it.
- **Slot-indexed gap.** The slot-indexed path also pays a `queueNextSlot` write and a `startSlot` read, plus ≈ 220 gas per tree level. Its **≤ 15,000-gas** target in the node is therefore open, not met by this baseline.

The account was measured with Foundry `--isolate`, one transaction per call, against a mock `IPqSignatureVerifier` (a 32-byte equality check standing in for a real PQ verifier). The figures include the 21k intrinsic cost and calldata.

| `HybridPq4337Account` call | Tx gas |
| --- | ---: |
| `validateUserOp`, hybrid (ECDSA + mock PQ) | 46,043 |
| `validateUserOp`, PQ-only after `sunsetEcdsa()` | 35,929 |

A real SPHINCS- verifier adds its own cost. `W3D.SphincsMinus3204YulVerifier` targets ≤ 150k gas, and the node title's ≈ 148.8k figure is an estimate that is **not** measured here.

Behaviour checked in the Foundry harness:
- Hybrid success.
- Rejection when the PQ part is bad.
- Rejection of PQ-only before the sunset.
- PQ-only success after the sunset.
- Rejection of hybrid signatures after the sunset.
- `rotateEcdsaOwner` reverts after the sunset, both directly and via `execute`.
- Slot replay reverts with `SlotAlreadyUsed`.
- A wrong preimage at a valid position reverts with `BadMerkleProof`.

## 4. Lean targets (`lean/PqRollupConsensusSpec.lean`)

The file compiles with `lean --trust=0` on the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`). Its witnesses depend only on `propext`, `Classical.choice`, and `Quot.sound`.

| Node | Target `Prop` | Content |
| --- | --- | --- |
| `W3D.L1PrevrandaoRollupBias` | `PrevrandaoSelectiveBias` | Hypergeometric capture tail `p ∈ (0,1)`; for windows `m = l1Slot / l2Block ≥ 2`, `p < 1 − (1−p)^m ≤ m·p` (48-slot witness for 250 ms blocks) |
| `W3D.HashOnionSeedRatchet` | `HashOnionRatchetSound` | (a) reveal = chain element or `H`-collision; (b) `≤ k!` reachable seed vectors, `= k!` for injective `G`; (c) position-bound slot reveal unique up to leaf collision; (d) `4(q+1)²/2²⁵⁶ ≤ 2⁻¹²⁸` for `q+1 ≤ 2⁶³` |
| `W3D.WeightedRejectionSortition` | `WeightedRejectionSortitionExact` | (a) exact `w_j / W_remaining` acceptance for any cap `M ≥ max w`; (b) per-draw adversarial bound `A / (W − (k−1)·h_max)` after `k−1` removals; (c) `binomTail 5 3 (1/3) = 17/81` |
| `W3D.StatelessPqVrfEvm` | `StatelessPqVrfSound` | Completeness, uniqueness up to an explicit `HasCollision H` witness (`∃ a b, a ≠ b ∧ H a = H b`), and order-independent accepted outputs across queues; anti-vacuity: an accept-both verifier fails under injective `H`. `pq-evm-blueprints#91` (`JspIIV`) cleared the algebraic Merkle slot-table reduction and surfaced the former free-`Prop` vacuity, so remaining credit needs the `≥ 128`-bit `VCVio` / `QuantumFoundations` PRF proof and/or `EthLib.Execution.Evm` bytecode refinement with `revm` gas rungs (`≤ 250k → ≤ 100k → ≤ 50k`) |
| `W3D.QromCommitRevealVoting` | `QromCommitRevealSound` | Opening ambiguity ⇒ collision under injective fixed-width encoding; `4·2⁸·(q+1)²/2²⁵⁶ ≤ 2⁻¹²⁸` for `q+1 ≤ 2⁵⁹` |
| `W3D.SphincsMinus3204YulVerifier` | `SphincsMinusRefines` | Parameter tuple pinned to the 3,204 B / 316-hash set; `impl = spec` and `gasUsed ≤ gasCap` on well-sized inputs (145 WOTS+C verify steps; `7,856 / 3,204 ≥ 2.45`) |
| `W3D.Erc4337HybridSunsetAccount` | `HybridSunsetNoBypass` | Fuse monotone; every state change needs `authorized` (hybrid AND before, PQ-only after); erased ECDSA owner stays erased |

**What the scaffold does not cover:**
- **QROM games.** Hashes are abstract functions and QROM advantages appear only as the bound shapes above. Credited QROM proofs must import `QuantumFoundations` / `VCVio`.
- **EVM refinement and gas.** These targets take an abstract `impl` / `step`. A credited proof must instantiate it with `EthLib.Execution.Evm` execution of the exact runtime bytecode, plus a reproducible `revm` measurement. Stipulated gas constants earn nothing.

## 5. Provenance

- **Original here:** all code and specifications in this directory are original (MIT).
- **SPHINCS- parameters:** the parameter set `(n,h,d,k,a,z,w,l,T) = (16,13,1,10,16,16,16,32,335)` and its 3,204 B / 316-hash ledger count come from the credited `MuncleUscles/post-quantum-signatures#132`.
- **ERC-4337 struct:** `PackedUserOperation` follows the public ERC-4337 v0.7 interface.
