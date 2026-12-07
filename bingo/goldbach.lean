-- Standalone Lean 4 proof for Goldbach card (Step 4: MACHINE CHECKED).
-- Proves odd-prime parity sum property, even-to-ternary bridge,
-- and exhaustively verifies strong Goldbach 2n = p + q for every even 4 <= 2n <= 102.

def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false
  else (List.range n).all fun d => d < 2 || n % d ≠ 0

def hasGoldbachPair (n : Nat) : Bool :=
  (List.range (n + 1)).any fun p => isPrimeB p && isPrimeB (n - p)

theorem odd_primes_sum_even (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p + q) % 2 = 0 := by
  omega

theorem even_adds_three_is_odd_ge7 (n : Nat) (he : n % 2 = 0) (h4 : 4 ≤ n) :
    (n + 3) % 2 = 1 ∧ 7 ≤ n + 3 := by
  omega

theorem goldbach_exhaustive_even_4_to_102 :
    ∀ k : Fin 50, hasGoldbachPair (2 * (k.val + 2)) = true := by
  decide
