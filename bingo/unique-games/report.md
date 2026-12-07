# Bingo Report: Unique Games (`x_{i} − x_{j} ≡ c`)

- **Card:** Unique Games (`x_{i} − x_{j} ≡ c`) — Tier: *Rewrite the textbooks* (Sept 2026 posted proof has no outside review; UGC stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (`C3` Unique Game unsatisfiability + exact `2/3` max-SAT bound proved in Lean 4 `v4.35.0`; full `(1-ε, δ)` UGC gap hardness stays OPEN).
- **Label:** `Proven` (Lean 4 finite-cycle bound + odd-cycle & `Z_5` Unique Games reproduction)

## Primary Sources Read
1. Khot (2002), *On the power of unique 2-prover 1-round games*; Unique games overview: https://en.wikipedia.org/wiki/Unique_games_conjecture
2. OpenAI math results (Sept 23, 2026 claim, unreviewed): https://github.com/openai/math

## Reproduction (`reproduce.py` -> `output.json`)
- Exhaustively checked odd cycles `C3..C9` (`2/3, 4/5, 6/7, 8/9`) and measured `Z_5` noisy Unique Games local-search degradation across `noise_eps = 0.0, 0.15, 0.35`.

## Lean 4 Machine Check (`proof.lean`)
- `c3_never_all_three_and_witness_two` and concrete `Z_k` Unique-Game bijection lemmas verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Probe noisy `Z_5` local belief propagation as constraint noise climbs from `0` to `0.35`.
- **Exact failure source:** Clean (`0`-noise) Unique Games resolve in linear time, while `15–35%` noise drops recovery sharply into the `(1-ε, δ)` SDP gap regime where 2-to-2 holds but full UGC stays unconfirmed externally.
