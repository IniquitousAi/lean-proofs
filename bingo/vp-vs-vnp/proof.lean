-- Standalone Lean 4 proof for VP vs VNP card (Step 4: MACHINE CHECKED).
-- Shows the algebraic gap behind perm != det at 2x2: the determinant cancels
-- duplicate rows (giving zero) while the permanent does not, and the all-ones
-- 2x2 matrix has permanent 2 but determinant 0. Full Valiant #P-hardness of the
-- permanent and VP vs VNP stay OPEN.

def perm2 (a b c d : Int) : Int := a * d + b * c

def det2 (a b c d : Int) : Int := a * d - b * c

theorem perm2_minus_det2 (a b c d : Int) : perm2 a b c d - det2 a b c d = 2 * (b * c) := by
  unfold perm2 det2
  omega

theorem det2_dup_row (a b : Int) : det2 a b a b = 0 := by
  unfold det2
  rw [Int.mul_comm b a]
  omega

theorem perm2_dup_row (a b : Int) : perm2 a b a b = 2 * (a * b) := by
  unfold perm2
  rw [Int.mul_comm b a]
  omega

theorem all_ones_2x2_gap : perm2 1 1 1 1 = 2 ∧ det2 1 1 1 1 = 0 := by
  decide
