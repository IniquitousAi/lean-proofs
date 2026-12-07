# Bingo Report: HAWK (`U^{T}QU`)

- **Card:** HAWK (`U^{T}QU`) — Tier: *Locks nobody uses*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (Gram determinant preservation `det(B^T B) = (det B)^2` & quadratic-form positive semi-definiteness verified universally over `Int` in Lean 4 `v4.35.0`).
- **Label:** `Proven` (Lean 4 universal theorems + 2D HAWK LIP reproduction)

## Primary Sources Read
1. Ducas, van Woerden, et al., *HAWK: Module LIP makes Lattice Signatures Fast, Compact and Simple*.
2. Freenode report on HAWK withdrawal (Jul 29, 2026): https://freenode.net/article/hawk-exits-and-mceliece-parameters-buckle-under-fresh-attacks

## Reproduction (`reproduce.py` -> `output.json`)
- Constructed unimodular secret basis `B` (`det_B = 1`), public Gram matrix `Q = B^T B` (`[[13, 21], [21, 34]]`, `det_Q = 1`), verified `min nonzero u^T Q u = 1`, and recovered orthonormal norm-1 basis from scrambled `B * U_pub` via 2D Gauss reduction (`0.078 ms`).

## Lean 4 Machine Check (`proof.lean`)
- `gram_det_eq_sq_det` and `gram_qf_nonneg` verified universally for all `Int` via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Probe small-dimension Gram reduction recovery of secret `B` from `Q = B^T B` vs full `N=512-1024` symplectic HAWK.
- **Exact failure source:** 2D Gauss reduction breaks `Z^2` LIP immediately, while full `N=512-1024` requires exponential lattice reduction — yet 2026 symplectic/algebraic structure still cut HAWK security roughly in half, leading its designers to withdraw it.
