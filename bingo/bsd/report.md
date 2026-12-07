# Bingo Report: BSD (`L(E, 1)`)

- **Card:** BSD (`L(E, 1)`) — Tier: *One person wins a million* (Oct 2026 rank-0/1 claim under one condition; higher ranks stay OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (Hasse bound for `y²=x³+x+1` over `F_7` and an infinite-order point on `y²=x³−25x` proved in Lean 4 `v4.35.0`; full BSD stays OPEN).
- **Label:** `Measured` (Lean 4 bounded sub-theorem + Euler-product/point-count reproduction)

## Primary Sources Read
1. OpenAI math results (Oct 7, 2026 claim, unreviewed): https://github.com/openai/math
2. Birch and Swinnerton-Dyer overview: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture

## Reproduction (`reproduce.py` -> `output.json`)
- Point counts over `F_p` give the `s=1` partial Euler products: rank-0 `E: y²=x³−x` stabilizes near `0.47`; rank-1 `E: y²=x³−25x` stays far below (`~0.10–0.16`) and trends down, matching `L(E,1)≠0` vs `L(E,1)=0`.
- Exact checks: the 2-torsion points `(−1,0),(0,0),(1,0)` and `(±2,±1)` lie on `y²=x³−x`; the infinite-order point `(−4,6)` lies on `y²=x³−25x`.
- Hasse bound spot check on `y²=x³+x+1` over `F_7`: `#E = 5`, `|8−5|² = 9 ≤ 28`.

## Lean 4 Machine Check (`proof.lean`)
- `point_count7` (exhaustive point count `= 5`), `hasse_7` (`|8−5|² ≤ 28`), `torsion_point_on_curve`, and `infinite_order_point_rank1` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Compare the `s=1` Euler product for a rank-0 and a rank-1 curve, since BSD predicts a nonzero value for rank 0 and a zero for rank 1.
- **Exact failure source:** Finite partial Euler products cannot prove BSD. The rank-1 product approaches zero only slowly (`~1/√log N`); the Oct 2026 posted proof covers only ranks 0 and 1 under one condition, and higher ranks stay open.
