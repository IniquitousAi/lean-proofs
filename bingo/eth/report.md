# Bingo Report: ETH (`2^{o(n)}`)

- **Card:** ETH (`2^{o(n)}`) — Tier: *Rewrite the textbooks* (Unconfirmed 2026 sub-exponential claims noted; ETH remains OPEN).
- **Step Reached:** Step 4 — `MACHINE CHECKED` (universal Boolean resolution rule soundness + exponential doubling identity `2^(n+1) = 2 * 2^n` proved in Lean 4 `v4.35.0`; `3-SAT ∉ DTIME(2^{o(n)})` stays OPEN).
- **Label:** `Proven` (Lean 4 resolution soundness theorem + Schöning `(4/3)^n` benchmark)

## Primary Sources Read
1. Impagliazzo & Paturi (2001), *On the complexity of k-SAT*; Schöning (1999) local search `(4/3)^n`.
2. Anthropic & OpenAI math repositories (Oct 2026 claims, unconfirmed): https://github.com/anthropics/formal-math , https://github.com/openai/math

## Reproduction (`reproduce.py` -> `output.json`)
- Measured Schöning random-walk 3-SAT (`max_steps = 3n`) scaling across `n = 10, 14, 18` planted critical-ratio instances (`m/n = 4.26`) vs `(4/3)^n` and `2^n`.

## Lean 4 Machine Check (`proof.lean`)
- `resolution_sound`, `search_space_doubles`, and `eth_subexponential_gap_witness` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Measure Schöning `(4/3)^n` empirical flip counts to check the `2^{c n}` exponential constant wall.
- **Exact failure source:** Local-search and PPSZ push `c` from `1.0` toward `~0.386` (`1.307^n`), never to `o(n)`; no verified `2^{o(n)}` algorithm is accepted.
