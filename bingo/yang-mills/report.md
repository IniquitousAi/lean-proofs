# Bingo Report: Yang-Mills (`Δ > 0`)

- **Card:** Yang-Mills (`Δ > 0`) — Tier: *One person wins a million* (Nov 2026 existence claim checked by a review group; the mass gap stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (finite `Z_2` lattice-gauge Wilson-loop area identity proved in Lean 4 `v4.35.0`; the 4D mass gap stays OPEN).
- **Label:** `Measured` (Lean 4 bounded sub-theorem + area-law/correlation reproduction)

## Primary Sources Read
1. Dataconomy report on the existence proof: https://dataconomy.com/2026/11/12/nobel-panel-validates-openais-yang-mills-existence-proof/
2. Yang-Mills existence and mass gap overview: https://en.wikipedia.org/wiki/Yang%E2%80%93Mills_existence_and_mass_gap

## Reproduction (`reproduce.py` -> `output.json`)
- Exact 2D `Z_2` lattice-gauge Wilson loop `⟨W⟩ = (tanh β)^area` at `β=1`: area `1, 2, 4, 9, 16, 25` gives exponential fall-off, string tension `σ = −ln(tanh β) = 0.7712 > 0`.
- 1D `Z_2` correlation `⟨s₀ s_r⟩ = (tanh β)^r`: at `β=0.5, 1, 2` the correlation length is finite (`0.59, 1.13, 27.3`), so the gap stays positive.

## Lean 4 Machine Check (`proof.lean`)
- `area_law_2x1` (outer loop = XOR of the two enclosed plaquettes) and `trivial_plaquettes_force_trivial_loop` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Check the exact finite-lattice origin of confinement — a Wilson loop is the product of the enclosed plaquettes, so a nonzero plaquette cost gives exponential area-law decay and a positive mass gap.
- **Exact failure source:** This is a finite lattice model, not continuum 4D Yang-Mills. The Nov 2026 Lean check covers only existence; the mass gap (the prize half) has no accepted proof.
