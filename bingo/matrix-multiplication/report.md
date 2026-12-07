# Bingo Report: Matrix multiplication (`n^{ω}`)

- **Card:** Matrix multiplication (`n^{ω}`) — Tier: *Rewrite the textbooks* (Lab `<= 9/4` claim awaits external confirmation; optimal `ω = 2` remains OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (universal 2x2 integer Strassen 7-multiplication equivalence `ω = log2(7) ≈ 2.807` proved in Lean 4 `v4.35.0`; optimal `ω = 2` stays OPEN).
- **Label:** `Proven` (universal Lean 4 Strassen equivalence + empirical `16..64` benchmark)

## Primary Sources Read
1. Strassen (1969), *Gaussian elimination is not optimal* (`Numerische Mathematik`).
2. OpenAI math results (Oct 2, 2026 claim `<= 9/4`, unreviewed): https://github.com/openai/math

## Reproduction (`reproduce.py` -> `output.json`)
- Verified Strassen `7`-way recursion matches exact Naive `O(n^3)` matrix multiplication on `16x16`, `32x32`, and `64x64` integer matrices, cutting scalar multiplications from `262,144` down to `117,649` (`0.4488x`) at `n = 64`.

## Lean 4 Machine Check (`proof.lean`)
- `strassen_2x2_exact` verified universally over all 8 `Int` entries via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Compare Strassen scalar multiplication savings vs actual un-blocked Python recursion wall-clock crossover on `n = 16, 32, 64`.
- **Exact failure source:** Recursive tensor-rank methods trade multiplications for additions (`18` extra block additions per split), making asymptotic low-`ω` algorithms slower below huge cross-over thresholds while `ω = 2` itself remains unproven.
