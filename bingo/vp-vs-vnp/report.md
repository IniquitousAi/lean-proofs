# Bingo Report: VP vs VNP (`perm ≠ det`)

- **Card:** VP vs VNP (`perm ≠ det`) — Tier: *A video gets made* (Nov 2026 posted proofs have no outside review; VP vs VNP stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (`2x2` permanent-vs-determinant cancellation gap proved in Lean 4 `v4.35.0`; full VP vs VNP stays OPEN).
- **Label:** `Measured` (Lean 4 bounded sub-theorem + permanent/determinant & GF(2) reproduction)

## Primary Sources Read
1. Valiant (1979), *The complexity of computing the permanent* (permanent is #P-hard): https://en.wikipedia.org/wiki/Permanent_(mathematics)
2. Anthropic formal math (Nov 23, 2026 claim, unreviewed): https://github.com/anthropics/formal-math
3. OpenAI math results (Nov 23, 2026 claim, no human review yet): https://github.com/openai/math

## Reproduction (`reproduce.py` -> `output.json`)
- All-ones `n×n` matrices `n=2..7`: permanent `= n!` (`2, 6, 24, 120, 720, 5040`) while the determinant is `0` for every `n≥2`.
- Random `0/1` matrices `n=3..6`: the determinant is exactly `0` on `55–65%` of trials (row/column cancellation) while the permanent stays positive (max grew `4 → 82`).
- Over `GF(2)` the sign `-1 ≡ +1`, so permanent `= determinant (mod 2)` on `300/300` random matrices at each `n=2..6`.

## Lean 4 Machine Check (`proof.lean`)
- `perm2_minus_det2`, `det2_dup_row`, `perm2_dup_row`, and `all_ones_2x2_gap` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Test the structural reason VP vs VNP is hard — the determinant cancels duplicate rows, the permanent does not, and over `GF(2)` the sign vanishes so the two collapse.
- **Exact failure source:** No public failure source shows a poly-time permanent algorithm. Valiant (1979) proved the permanent #P-hard; the alternating sign that makes the determinant easy is precisely what the permanent lacks. This is structural, not a missing trick.
