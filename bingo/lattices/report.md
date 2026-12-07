# Bingo Report: Lattices (`As + e`)

- **Card:** Lattices (`As + e`) — Tier: *The quantum fix breaks*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (partial algebraic core verified in Lean 4 `v4.35.0` with zero `sorry`; full ML-KEM/Kyber rank-768 LWE problem remains OPEN).
- **Label:** `Proven` (bounded Lean 4 theorems + deterministic Kannan LLL reproduction)

## Primary Sources Read
1. Regev (2005/2009), *On lattices, learning with errors, random linear codes, and cryptography* (`JACM`).
2. Lenstra, Lenstra, Lovász (1982), *Factoring polynomials with rational coefficients* (`Math. Ann.`).
3. NIST FIPS 203 (ML-KEM) & PostQuantum DCP report: https://postquantum.com/security-pqc/simon-quantum-algorithm-lattice-pqc/

## Reproduction (`reproduce.py` -> `output.json`)
- Executed full 3D integer LLL lattice basis reduction (`norm 379.244 -> 3.3166` in `6` swaps, `det(U) = 1`, `0.721 ms`).
- Executed Kannan SVP embedding + LLL on a `q = 97` LWE sample, recovering exact secret `s = 19` and error vector `e = [1, -1, 1]`.

## Lean 4 Machine Check (`proof.lean`)
- `unimodular_det_inv_left`, `unimodular_shear_preserves_det`, and `concrete_lll_norm_reduction` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Probe Kannan LLL SVP embedding against small rank-4 LWE vs NIST ML-KEM-768 rank-768 LWE.
- **Exact failure source:** Kannan + LLL solves tiny rank-4 instances in `<1 ms`, but the LLL/BKZ approximation factor grows exponentially (`2^{O(n)}`), failing completely long before ML-KEM-768 dimension `768`.
