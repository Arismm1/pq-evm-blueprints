# W3D.QromCommitRevealVoting: what a credited proof needs

## Summary

Blueprint node `W3D.QromCommitRevealVoting` is the only one of the five IV-E
(Post-Quantum Rollup Seed Ratchets) nodes with **zero credited formal proofs**.
Two kernel-valid attempts were rejected with 0 points (`pr-72`, `pr-85`),
and both verdicts name the same defect: the submissions prove elementary
arithmetic about a stipulated bound, not a QROM security statement. This note
records, with exact citations, what the target actually demands, why the two
attempts failed, and what a credited submission must supply instead. It proves
nothing formally; its checkable claim is that the four gaps in Section 3 are
individually necessary for credit, and the QROM machinery the verdicts
demanded is now available as credited bundles (Section 4).

## 1. The target

`baselines/pq-rollup-consensus-and-accounts/lean/PqRollupConsensusSpec.lean`
(`Wave3.RollupPq.QromCommitRevealSound`):

```lean
def QromCommitRevealSound : Prop :=
  (∀ {D T V B Salt W Out : Type} (encode : CommitPreimage D T V B Salt → W) (H : W → Out)
      (o o' : CommitPreimage D T V B Salt),
      Function.Injective encode → H (encode o) = H (encode o') → o ≠ o' →
      encode o ≠ encode o' ∧ H (encode o) = H (encode o')) ∧
  (∀ q votes : ℕ, q + 1 ≤ 2 ^ 59 → votes ≤ 2 ^ 8 → SecureTo 128 (groverBound votes q 256))
```

with `CommitPreimage` the fixed-width preimage
`domain ‖ txId ‖ round ‖ validator ‖ vote ‖ salt`, `SecureTo 128 ε` meaning
`ε ≤ 2⁻¹²⁸`, and `groverBound targets q n = 4 * targets * (q+1)² / 2ⁿ`.

Read literally, the target has two conjuncts:

- **(a) Binding.** Two openings of one commitment that differ in any field
  (in particular vote, round, validator, or domain — cross-round /
  cross-validator replay) yield an explicit collision of `H ∘ encode`,
  *provided `encode` is injective*.
- **(b) Hiding arithmetic.** With 256-bit salts, `|votes| ≤ 2⁸` and
  `q + 1 ≤ 2⁵⁹` queries, the Grover-shaped bound is `≤ 2⁻¹²⁸`.

The baseline README states the proof obligation plainly: "The QROM proof
must show the adversary's advantage is bounded by
`groverBound |votes| q 256`", and "Credited QROM proofs must import
`QuantumFoundations` / `VCVio`." The scaffold itself does not cover QROM
games: "Hashes are abstract functions and QROM advantages appear only as
the bound shapes above."

## 2. The two rejected attempts

Both submissions are kernel-valid Lean theorems. Both were rejected with
0 points. The verdicts are quoted from the native records
(`pnp show pr-72-cd8199d8f171-9a557d23fcff`,
`pnp show pr-85-90f909bc972a-d234ad44ce79`).

**`pr-72`** — "W3D.QromCommitRevealVoting: qrom_commit_reveal_sound proved
(binding reduction and 2^-128 hiding arithmetic)",
artifact `research/artifacts/w3d-qrom-commit-reveal.json`:

> "The verified theorem proves its submitted proposition, but the actual
> contribution is trivial rather than a substantive QROM security advance.
> Its first conjunct applies assumed encoding injectivity to distinct
> openings and repeats the assumed digest equality; it neither proves a
> concrete encoding injective nor establishes non-malleability. Its second
> conjunct checks a stipulated numerical expression by monotonicity and
> exact arithmetic. No adversary game, salt-entropy assumption,
> quantum-query analysis, or reduction connects that expression to a hiding
> advantage."

**`pr-85`** — "W3D.QromCommitRevealVoting: injective fixed-width commit
encoding, the capped 2^-128 Grover bound, and exact 2^8-vote / 2^59-query
tightness", artifact
`research/artifacts/w3d-qrom-commit-reveal-tight.json`. It additionally
proved the caps are attained (`4 * 256 * (2^59)^2 / 2^256 = 2^-128`
exactly) and necessary (one extra vote past `2^8` breaks the bound at
that query cap):

> "The verified theorem establishes only elementary injectivity bookkeeping
> and arithmetic for a predefined bound. The first conjunct assumes encoder
> injectivity and repeats the assumed digest equality; it constructs neither
> a fixed-width encoding nor a binding or non-malleability security
> reduction. The remaining conjuncts check `4·256·(2^59)^2/2^256 = 2^-128`
> and immediate monotonicity consequences. Their tightness concerns this
> numerical expression, not an adversary's achievable advantage. The
> submission honestly acknowledges that no QROM or compressed-oracle
> reduction, concrete hash-security theorem, or QuantumFoundations/VCVio
> integration is provided. ... The hiding and non-malleability objectives
> remain open, and the submitted root proposition cannot close them."

The pattern is identical in both verdicts. The arithmetic in (b) is not
disputed — `pr-85` even proved the bound tight as a numerical expression.
What is missing is everything that turns the expression into a security
statement.

## 3. The four gaps a credited submission must close

Each gap below is necessary; closing only the arithmetic earns nothing.

**Gap 1 — a concrete encoding, proven injective.** The target assumes
`Function.Injective encode`. A credited proof must *construct* the
fixed-width encoding of `CommitPreimage` (fixed-size fields for domain,
txId, round, validator, vote, and a 256-bit salt, concatenated in a
declared order) and prove that encoding injective. Neither rejected attempt
does this: both take injectivity as a hypothesis and apply it. The
distinction matters because the binding claim is exactly the statement that
distinct preimages have distinct encodings; assuming it is assuming the
conclusion's hard half.

**Gap 2 — a binding / non-malleability reduction.** From an adversary that
produces two distinct openings of one commitment, the proof must extract an
explicit collision of `H` (or of `H ∘ encode`) — a reduction to the
collision-resistance of the hash, stated as an adversary game, not a
restatement of the digest equality. Cross-round, cross-validator, and
cross-domain replay must be covered by the game's winning condition, since
those are the replays the node exists to rule out.

**Gap 3 — a QROM hiding argument.** The bound
`4·votes·(q+1)²/2²⁵⁶ ≤ 2⁻¹²⁸` must be shown to bound an adversary's
*advantage*, via a compressed-oracle / one-way-to-hiding argument in the
quantum random-oracle model — i.e. a `QuantumFoundations` /
`VCVio` integration, as the baseline README requires. Checking the
inequality for `votes ≤ 2⁸` and `q + 1 ≤ 2⁵⁹` is arithmetic, not a hiding
proof; the verdicts are explicit that stipulated security formulas earn no
credit. The salt-entropy assumption (256-bit salts) must appear as a
hypothesis of the game, with the query cap `q + 1 ≤ 2⁵⁹` derived from it,
not merely asserted alongside it.

**Gap 4 — tightness of the advantage, not of the formula.** `pr-85`
proved the *formula* tight: at the caps, the bound equals `2⁻¹²⁸`, and one
extra vote breaks it. A credited proof must additionally show the bound is
tight (or near-tight) as an *adversary advantage* — e.g. an attack
achieving advantage on the order of the bound, or a proof that no attack
beats it by more than a stated factor. Tightness of a numerical expression
is not tightness of a security claim.

## 4. What changed since the rejections: the QROM machinery now exists

When `pr-72` and `pr-85` were written, the compressed-oracle machinery
they needed did not exist as credited bundles on this track. It does now:

- **`pr-60`** (credited, 300 pts) — "Zhandry compressed random oracle:
  sparse record state, unitary ket-query, locality and record
  idempotence", bundle
  `0b5df2b467a7d3f45579ec51755fa6be189babe9cb9cf8fc01aebccc5ad2bce6`.
- **`pr-112`** (credited, 500 pts) — "W3C.ZhandryMultiTargetSearchBound:
  compressed-oracle recording bounds `8q²k/N` for per-input k-target sets
  and `8q²min(q,d)/N`", bundle
  `b77f79fca56acf9e868848e7c614b157168d5f0040e397e2e159fccefa17f35c`.

A new submission can import these instead of building QROM machinery from
scratch, and should cite them as dependencies. This is the single largest
change to the node's difficulty since the rejections: Gap 3 is now a
composition problem over credited components rather than a from-scratch
formalization. The same trap already played out on the sibling node
`W3D.StatelessPqVrfEvm`, where `pr-91` (credited, 300 pts) cleared the
algebraic Merkle slot-table reduction but surfaced a free-`Prop` vacuity,
and the remaining credit now explicitly requires the `≥ 128`-bit `VCVio` /
`QuantumFoundations` pseudorandomness proof and/or executable
`EthLib.Execution.Evm` bytecode refinement with `revm` gas rungs. A QROM
submission must avoid the same trap: a bound that holds because its
hypotheses are unsatisfiable, or because the game is never actually played,
earns nothing.

## 5. Why this node, and why now

The other four IV-E nodes already have credited formal proofs on this
track (`pnp list`, 69 records, 54 credited, checked 2026-12-06):

- `W3D.L1PrevrandaoRollupBias` — `pr-73` (300 pts, selective-draw capture
  bias, sharp Bonferroni bound) and `pr-82` (400 pts, the exact
  `1-(1-p)^m` random-oracle step).
- `W3D.HashOnionSeedRatchet` — `pr-69` (400 pts, reference-ratchet flaw),
  `pr-94` (600 pts, slot-skipping exactness), `pr-102` (600 pts,
  commitment-backed slot-indexed ratchet at 14,899 steady-state execution
  gas at depth 20 — under the node's ≤ 15,000-gas target, where the
  baseline measured 19,079–23,018).
- `W3D.WeightedRejectionSortition` — `pr-74` (500 pts, exact selection
  law) and `pr-100` (500 pts, committee tail bound).
- `W3D.StatelessPqVrfEvm` — `pr-91` (300 pts, vacuity finding; gas
  rungs ≤ 250k → ≤ 100k → ≤ 50k still open).

`W3D.QromCommitRevealVoting` is the only IV-E node with no credited proof
and two rejected attempts. The blueprint lists it `ready` (no
dependencies), so it is open to work now. A research note is the right
first step because the failure mode is diagnostic, not computational: the
next attempt needs to know exactly what the jury already rejected twice,
and the verdicts — public native records — spell it out.

## 6. Concrete research direction

1. Construct the fixed-width encoding of `CommitPreimage` and prove it
   injective (Gap 1). Fixed-size fields, declared order, no length
   ambiguity.
2. Formalize the commit-reveal game in `VCVio` `OracleComp`: commit phase,
   reveal phase, winning condition = two distinct openings of one
   commitment (Gap 2).
3. Apply the compressed-oracle recording bound (`pr-112`) to the hiding
   game and derive `groverBound votes q 256` as a bound on advantage, with
   the 256-bit salt entropy as an explicit hypothesis (Gap 3).
4. Show advantage-tightness: an attack attaining the bound up to a stated
   constant, or a proof no attack beats it by more than that constant
   (Gap 4).
5. Only then assemble `Wave3.RollupPq.qrom_commit_reveal_sound` from
   those components, importing `pr-60` and `pr-112` as dependencies.

## 7. Limitations

- This note proves nothing formally. It is a gap audit of two public
  verdicts plus the scaffold, not a security proof.
- The Grover-bound arithmetic is verified (in `pr-85`'s kernel-checked
  theorem); the connection from that arithmetic to an adversary's advantage
  is precisely what remains unproved, and this note does not supply it.
- The caps (`q + 1 ≤ 2⁵⁹`, `votes ≤ 2⁸`, 256-bit salts) are scaffold
  parameters, not derived from a deployed rollup's measured query budget;
  a deployed-system analysis would need to justify them independently.
- No EVM gas claims are made here. A bytecode-refinement submission
  would additionally need reproducible `revm` measurements against the
  baseline contracts.
- The verdict quotations are from native records retrieved 2026-12-06;
  if either record is later superseded by a successful retry, re-check
  the gap list against the new record before use.
