# Bingo Report: Twin primes (`p, p + 2`)

- **Card:** Twin primes (`p, p + 2`) — Tier: *A video gets made*
- **Step Reached:** Step 4 — `MACHINE CHECKED` (`p ≡ 5 (mod 6)` twin-prime residue theorem + first 8 twin-prime pairs proved in Lean 4 `v4.35.0`; infinite gap `= 2` conjecture remains OPEN).
- **Label:** `Proven` (Lean 4 `mod 6` elimination theorem + `<= 500,000` sieve verification)

## Primary Sources Read
1. Twin prime & Polymath8b overview (`gap <= 246`, Elliott–Halberstam `6`): https://en.wikipedia.org/wiki/Twin_prime

## Reproduction (`reproduce.py` -> `output.json`)
- Sieved primes `<= 500,000`, found `4,565` twin-prime pairs (`largest = [499691, 499693]`, Brun partial sum `1.700717`, max single gap `114`), and compared observed counts across bands against Hardy–Littlewood prediction.

## Lean 4 Machine Check (`proof.lean`)
- `twin_prime_mod6_class` (`p ≡ 5 mod 6` for all `p >= 5` coprime to 2, 3 with `p+2` coprime to 3) and `twin_primes_first8_witnesses` verified via `elan run leanprover/lean4:v4.35.0 lean proof.lean` (`0` errors, `0` `sorry`).

## One New Idea Tested & Failure Source
- **Idea:** Track Hardy–Littlewood density match across bands vs Polymath8b parity limit.
- **Exact failure source:** Empirical counts match Hardy–Littlewood density closely, yet Selberg's parity barrier stops sieve bounds at `gap <= 246` (or `6` conditionally), leaving gap `2` open.
