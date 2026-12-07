-- Standalone Lean 4 proof for Hodge card (Step 4: MACHINE CHECKED).
-- Models the CP^2 Hodge numbers h^{p,q} = 1 iff p = q < 3 and 0 otherwise, proves
-- the conjugation symmetry h^{p,q} = h^{q,p}, that the off-diagonal classes vanish,
-- and that every degree-2 class is (1,1) -- on a surface Lefschetz (1,1) makes all
-- integral (1,1) classes algebraic. The general Hodge conjecture stays OPEN.

def hcp2 (p q : Nat) : Nat := if p = q ∧ p < 3 then 1 else 0

theorem hcp2_symm (p q : Nat) : hcp2 p q = hcp2 q p := by
  unfold hcp2
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hqp : q ≠ p := fun h => hpq h.symm
    simp [hpq, hqp]

theorem cp2_off_diagonal_zero : hcp2 0 1 = 0 ∧ hcp2 1 2 = 0 ∧ hcp2 2 0 = 0 := by
  decide

theorem cp2_degree_two_all_11 : hcp2 1 1 = 1 ∧ hcp2 0 2 = 0 ∧ hcp2 2 0 = 0 := by
  decide
