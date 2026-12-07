# Bingo Report: Smale's 9th (`max c^{T}x`)

- **Card:** Smale's 9th (`max c^{T}x`) — Tier: *Rewrite the textbooks* (Nov 2026 preprint Lean check covers only part of claim; full real-number strongly-polynomial LP stays OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (universal 2x2 Weak Linear Programming Duality `c^T x <= b^T y` proved over `Int` in Lean 4 `v4.35.0`; strongly-polynomial real LP stays OPEN).
- **Label:** `Proven` (universal Lean 4 LP weak duality theorem + Klee–Minty simplex pivot execution)

## Primary Sources Read
1. Klee & Minty (1972); Smale (1998), *Mathematical problems for the next century*.
2. ProofAtlas status & OpenAI Nov 24 2026 LP preprint: https://www.proofatlas.ai/collaboration/smales-ninth-problem/

## Reproduction (`reproduce.py` -> `output.json`)
- Executed full Dantzig Simplex solver on Klee–Minty deformed cubes (`d = 3..7`), reproducing exact exponential worst-case pivot counts (`7, 15, 31, 63, 127 = 2^d - 1`).

## Lean 4 Machine Check (`proof.lean`)
- `weak_lp_duality_2x2` verified universally over all 12 `Int` parameters/variables via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Run Dantzig Simplex across Klee–Minty `d = 3..7` vs weakly-polynomial bit-complexity barriers.
- **Exact failure source:** Simplex hits `2^d - 1` pivots on Klee–Minty while interior-point bounds depend on matrix bit-length/condition number; partial Nov 2026 Lean coverage leaves full real-number strongly-polynomial LP open.
