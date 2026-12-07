# Bingo Report: Pairings (`e(P, Q)`)

- **Card:** Pairings (`e(P, Q)`) — Tier: *Locks nobody uses*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (pairing bilinearity exponentiation algebra & order-11 MOV reduction verified in Lean 4 `v4.35.0`; pairing-friendly large-prime curve security stays OPEN).
- **Label:** `Proven` (Lean 4 theorems + full Miller Tate pairing reproduction over `F_{43^2}`)

## Primary Sources Read
1. Menezes, Okamoto, Vanstone (1993), *Reducing elliptic curve logarithms to logarithms in a finite field* (`IEEE Trans. Inf. Theory`).
2. Discrete logarithm records list: https://en.wikipedia.org/wiki/Discrete_logarithm_records

## Reproduction (`reproduce.py` -> `output.json`)
- Computed reduced Tate pairing via Miller's algorithm + `(43^2 - 1)/11` final exponentiation on supersingular `y^2 = x^3 + x` over `F_{43^2}` (`0.796 ms`).
- Verified non-degeneracy (`g = (26 + 20i)` of exact order `11`), bilinearity `e(4P, 7Q) = e(P, Q)^28 = (11 + 40i)`, and full MOV ECDLP recovery (`true_k = 9`, `recovered_k = 9`).

## Lean 4 Machine Check (`proof.lean`)
- `pow_mul_assoc_nat`, `pairing_bilinearity_exponent`, and `concrete_mov_order11_witness` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Test MOV embedding transfer on `k=2` supersingular curve vs high-embedding-degree BN/BLS12 pairing curves (`k >= 12`).
- **Exact failure source:** Raising embedding degree `k >= 12` (BLS12-381) pushes finite-field NFS/TNFS difficulty above `2^128`; MOV only weakens low-embedding-degree curves.
