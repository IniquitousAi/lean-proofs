# Bingo Report: Navier-Stokes (`∇ · u = 0`)

- **Card:** Navier-Stokes (`∇ · u = 0`) — Tier: *One person wins a million* (Sept 2026 forced-version claim has no outside review; unforced 3D version stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (discrete quadratic toy blow-up proved in Lean 4 `v4.35.0`; full 3D Navier-Stokes stays OPEN).
- **Label:** `Measured` (Lean 4 bounded sub-theorem + blow-up/diffusion reproduction)

## Primary Sources Read
1. NYU Shanghai report on the forced-version claim: https://rits.shanghai.nyu.edu/ai/openai-navier-stokes-proof-credit-dispute/
2. "Navier-Stokes lost in translation" (Lean statement vs paper): https://arxiv.org/abs/2610.08144
3. Navier-Stokes existence problem overview: https://en.wikipedia.org/wiki/Navier%E2%80%93Stokes_existence_and_smoothness

## Reproduction (`reproduce.py` -> `output.json`)
- Explicit Euler on `u' = u^2`, `u(0)=1` blows past `10^12` at `t ≈ 0.99999`, matching the exact blow-up time `1/u0 = 1`.
- Linear control `u' = -u` decays and stays bounded (`u < 1`).
- Explicit 1D heat equation `u_t = u_xx` (64 cells, `alpha≈0.4`) never raises its maximum: `39.69 → 0.0612`.
- Discrete recurrence `u_{n+1} = u_n + u_n^2` at least doubles every step: `1, 2, 6, 42, 1806, 3263442, ...`.

## Lean 4 Machine Check (`proof.lean`)
- `step_gt`, `step_ge_two_mul`, `it_pos`, `it_ge`, and `toy_blows_past_million` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Isolate the Navier-Stokes tension in a one-dimensional toy — the quadratic nonlinearity drives finite-time blow-up while the diffusion term smooths and stays bounded.
- **Exact failure source:** The unforced 3D existence/blow-up question has no accepted proof. Public Lean-checked claims cover only the forced version with an outside push and have no outside review.
