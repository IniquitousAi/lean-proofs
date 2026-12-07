# Bingo Report: Goldbach (`2n = p + q`)

- **Card:** Goldbach (`2n = p + q`) — Tier: *A video gets made*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (parity/bridge lemmas + exhaustive binary Goldbach verification for all `4 <= 2n <= 102` proved in Lean 4 `v4.35.0`; all-`2n` conjecture remains OPEN).
- **Label:** `Proven` (Lean 4 exhaustive `4..102` kernel proof + `4..100,000` sieve verification)

## Primary Sources Read
1. Goldbach's weak conjecture (Helfgott 2013): https://en.wikipedia.org/wiki/Goldbach%27s_weak_conjecture
2. Weaker two-prime form (Jun 2026): https://arxiv.org/abs/2606.05224
3. Claimed binary Goldbach preprint (Nov 2026, unreviewed): https://arxiv.org/abs/2611.09007

## Reproduction (`reproduce.py` -> `output.json`)
- Checked `49,999` even integers `4 <= 2n <= 100,000` (`0` counterexamples, largest minimal prime `p = 293` at `63,274 = 293 + 62,981`).
- Measured Hardy–Littlewood Goldbach comet pair counts over `9,000..10,000` split by `2n mod 6`.

## Lean 4 Machine Check (`proof.lean`)
- `odd_primes_sum_even`, `even_adds_three_is_odd_ge7`, and `goldbach_exhaustive_even_4_to_102` (`4..102`) verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Quantify Hardy–Littlewood comet multiplicity gap across `mod 6` residue classes.
- **Exact failure source:** Multiples of `6` average ~2x as many representations as `2, 4 mod 6`, yet the sieve parity barrier prevents turning minor-arc cancellation into a proof for every even integer.
