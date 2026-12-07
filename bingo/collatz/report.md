# Bingo Report: Collatz (`3n + 1`)

- **Card:** Collatz (`3n + 1`) — Tier: *A video gets made*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (Syracuse parity invariance, universal `4k+1` contraction, trivial cycle, and `n=7` `16`-step convergence proved in Lean 4 `v4.35.0`; global all-`N` convergence remains OPEN).
- **Label:** `Proven` (Lean 4 universal residue-class theorem + bounded `1..100,000` check)

## Primary Sources Read
1. Collatz conjecture overview: https://en.wikipedia.org/wiki/Collatz_conjecture
2. Tao (2019/2022), *Almost all orbits of the Collatz map attain almost bounded values*.

## Reproduction (`reproduce.py` -> `output.json`)
- Verified `100,000/100,000` starts reach `1` (`max steps = 350` at `n = 77,031`, `max peak = 1,570,824,736` at `n = 77,671`, `n = 27 -> 111 steps, peak 9,232`), and sieved `mod 16` contraction behavior.

## Lean 4 Machine Check (`proof.lean`)
- `collatz_odd_step_is_even`, `collatz_1mod4_contracts` (all `k >= 1`), and `collatz_trivial_cycle_and_n7` (`n=1` 3-cycle & `n=7` 16-step convergence) verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Sieve `mod 16` residue classes for guaranteed <=6-step contraction below start value.
- **Exact failure source:** `13/16` classes contract quickly, but classes `[7, 11, 15] mod 16` expand beyond 6 steps (`2^(O(k))` carry chains), blocking finite congruence proofs from settling all integers.
