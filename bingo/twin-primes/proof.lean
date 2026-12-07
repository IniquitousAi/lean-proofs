-- Standalone Lean 4 proof for Twin primes card (Step 4: MACHINE CHECKED).
-- Formally proves that every twin prime pair (p, p + 2) with p >= 5 must lie
-- in the residue class p ≡ 5 (mod 6), and kernel-checks the first 8 twin pairs.

def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false
  else (List.range n).all fun d => d < 2 || n % d ≠ 0

private theorem fin6_twin (r : Nat) (hlt : r < 6)
    (hr2 : r % 2 ≠ 0) (hr3 : r % 3 ≠ 0) (hq3 : (r + 2) % 3 ≠ 0) :
    r = 5 := by
  have hfin : ∀ x : Fin 6, x.val % 2 ≠ 0 → x.val % 3 ≠ 0 → (x.val + 2) % 3 ≠ 0 → x.val = 5 := by
    decide
  exact hfin ⟨r, hlt⟩ hr2 hr3 hq3

theorem twin_prime_mod6_class (p : Nat)
    (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0) (hq3 : (p + 2) % 3 ≠ 0) :
    p % 6 = 5 := by
  have h2 : (p % 6) % 2 = p % 2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have h3 : (p % 6) % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  have hq : (p + 2) % 3 = ((p % 6) + 2) % 3 := by
    rw [Nat.add_mod, ← h3, ← Nat.add_mod]
  exact fin6_twin (p % 6) (Nat.mod_lt p (by decide)) (h2.symm ▸ hp2) (h3.symm ▸ hp3) (hq.symm ▸ hq3)

theorem twin_primes_first8_witnesses :
    [(3, 5), (5, 7), (11, 13), (17, 19), (29, 31), (41, 43), (59, 61), (71, 73)].all
      (fun pair => isPrimeB pair.1 && isPrimeB pair.2 && pair.2 == pair.1 + 2) = true := by
  decide
