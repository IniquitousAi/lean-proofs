# Bingo Report: Riemann (`ζ(s) = 0`)

- **Card:** Riemann (`ζ(s) = 0`) — Tier: *One person wins a million* (Nov 2026 posted Lean proof has no prize-body ruling; RH stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (functional-equation reflection `ρ ↦ 1 − ρ` and its critical-line fixed points proved in Lean 4 `v4.35.0`; full RH stays OPEN).
- **Label:** `Measured` (Lean 4 bounded sub-theorem + numerical zero & functional-equation reproduction)

## Primary Sources Read
1. Riemann Hypothesis overview: https://en.wikipedia.org/wiki/Riemann_hypothesis
2. The Lean proof files (Nov 2026 claim, unreviewed by the prize body): https://github.com/lsernau/grh-lean
3. Xena Project note on the Lean check: https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/

## Reproduction (`reproduce.py` -> `output.json`)
- Computed the first `10` nontrivial zeros with `mpmath` at 40-digit precision: every real part is exactly `0.5` (`|Re − 1/2| < 1e-8`, reported `0.0`).
- Verified the completed zeta `Λ(s) = π^{−s/2} Γ(s/2) ζ(s)` is symmetric under `s ↦ 1 − s` at three sample points (`max error 8.97e-44`).
- Verified `η(s) = (1 − 2^{1−s}) ζ(s)` against the alternating Dirichlet series (`max error 1.15e-41`).

## Lean 4 Machine Check (`proof.lean`)
- `refl_involutive` (the reflection is an involution), `refl_fixed_iff` (fixed points are exactly `2·numerator = denominator`, i.e. `Re = 1/2`), and `half_is_fixed` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Test why the critical line is special — the functional-equation reflection `ρ ↦ 1 − ρ` is an involution whose fixed line is exactly `Re = 1/2`, and check the first zeros land on it numerically.
- **Exact failure source:** A finite numerical check cannot prove RH. Public computations verify zeros up to great height but leave the universal statement open; no proof or disproof is accepted.
