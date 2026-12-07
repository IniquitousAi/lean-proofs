-- Standalone Lean 4 proof for Continuum Hypothesis card (Step 4: MACHINE CHECKED).
-- Formally proves Cantor's theorem (no surjection alpha -> (alpha -> Bool) for ANY type alpha)
-- and n < 2^n for all natural numbers, while ZFC independence of 2^{aleph_0} = aleph_1 remains open.

theorem cantor_no_surjection (α : Type) :
    ¬ ∃ f : α → (α → Bool), ∀ g : α → Bool, ∃ a : α, f a = g := by
  intro h
  rcases h with ⟨f, hsurj⟩
  let d : α → Bool := fun x => !(f x x)
  rcases hsurj d with ⟨a, ha⟩
  have hpoint : f a a = d a := congrFun ha a
  dsimp [d] at hpoint
  cases hval : f a a <;> simp [hval] at hpoint

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega
