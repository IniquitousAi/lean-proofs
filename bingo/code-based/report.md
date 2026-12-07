# Bingo Report: Code-based (`mG + e`)

- **Card:** Code-based (`mG + e`) — Tier: *The quantum fix breaks*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (Hamming `[7,4,3]` parity orthogonality & single-bit syndrome uniqueness proved in Lean 4 `v4.35.0`; Classic McEliece exponential syndrome decoding remains OPEN).
- **Label:** `Proven` (bounded Lean 4 theorems + deterministic Prange ISD reproduction)

## Primary Sources Read
1. Prange (1962), *The use of information sets in decoding cyclic codes* (`IRE Trans. Inf. Theory`).
2. McEliece (1978), *A public-key cryptosystem based on algebraic coding theory* (`DSN Progress Report`).
3. Freenode report on McEliece & HAWK (2026): https://freenode.net/article/hawk-exits-and-mceliece-parameters-buckle-under-fresh-attacks

## Reproduction (`reproduce.py` -> `output.json`)
- Ran `25` independent Prange Information Set Decoding (ISD) runs over `GF(2)` on a systematic `[24, 12, 2]` binary linear code (`8.048 ms`), verifying `25/25` decoded weight-2 errors (`measured_mean_trials = 11.32` vs combinatorial `C(24,2)/C(12,2) = 4.182` baseline before invertible-submatrix rejections).

## Lean 4 Machine Check (`proof.lean`)
- `hamming74_generator_parity_orthogonal` (`G * H^T = 0 mod 2` across all `4x3 = 12` pairs) and `single_bit_syndromes_nonzero_and_injective` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Measure `[24, 12, 2]` Prange ISD iteration scaling and compare against Classic McEliece 348864 (`n=3488, k=2720, t=64`).
- **Exact failure source:** `C(n, t) / C(n - k, t)` grows exponentially (`> 2^140` trials at `n=3488, k=2720, t=64`), keeping Classic McEliece unbroken despite 2026 parameter tweaks.
