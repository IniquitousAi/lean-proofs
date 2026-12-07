# Bingo Report: Isogenies (`E → E′`)

- **Card:** Isogenies (`E → E′`) — Tier: *Locks nobody uses*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (composed isogeny degree multiplicativity & associativity verified in Lean 4 `v4.35.0`; general hidden-isogeny recovery & SQIsign remain OPEN).
- **Label:** `Proven` (Lean 4 theorems + deterministic `F_431` Vélu 3-isogeny homomorphism verification)

## Primary Sources Read
1. Vélu (1971), *Isogénies entre courbes elliptiques*; De Feo, Jao, Plût (2014) SIDH / SQIsign.
2. SIDH history & Castryck–Decru break (2022): https://en.wikipedia.org/wiki/Supersingular_isogeny_key_exchange

## Reproduction (`reproduce.py` -> `output.json`)
- Constructed supersingular `E: y^2 = x^3 + x` over `F_431` (`order = 432`), computed explicit degree-3 Vélu isogeny chain `E (j=4) -> E1 (j=319) -> E2 (j=150)` (`composed_degree = 9`), and verified group homomorphism `phi(P1 + P2) = phi(P1) + phi(P2)` across `225/225` point pairs (`13.603 ms`).

## Lean 4 Machine Check (`proof.lean`)
- `isogeny_deg_multiplicative`, `isogeny_deg_assoc`, and `f431_curve_order_and_degree_witness` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Contrast Vélu 3-isogeny map construction against Castryck–Decru glue-and-split attack requirements.
- **Exact failure source:** Castryck–Decru requires auxiliary torsion-point images `phi(P_B), phi(Q_B)` exposed by SIDH; SQIsign avoids torsion-image leakage, leaving general SQIsign unbroken.
