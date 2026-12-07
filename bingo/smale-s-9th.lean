-- Standalone Lean 4 proof for Smale's 9th card (Step 4: MACHINE CHECKED).
-- Formally proves 2D Weak Linear Programming Duality universally over Int:
-- if x, y >= 0, A*x <= b, and A^T*y >= c, then c^T*x <= b^T*y.

theorem weak_lp_duality_2x2
    (a11 a12 a21 a22 b1 b2 c1 c2 x1 x2 y1 y2 : Int)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hpr1 : a11 * x1 + a12 * x2 ≤ b1)
    (hpr2 : a21 * x1 + a22 * x2 ≤ b2)
    (hdu1 : c1 ≤ a11 * y1 + a21 * y2)
    (hdu2 : c2 ≤ a12 * y1 + a22 * y2) :
    c1 * x1 + c2 * x2 ≤ b1 * y1 + b2 * y2 := by
  have hc1 : c1 * x1 ≤ (a11 * y1 + a21 * y2) * x1 := Int.mul_le_mul_of_nonneg_right hdu1 hx1
  have hc2 : c2 * x2 ≤ (a12 * y1 + a22 * y2) * x2 := Int.mul_le_mul_of_nonneg_right hdu2 hx2
  have hb1 : (a11 * x1 + a12 * x2) * y1 ≤ b1 * y1 := Int.mul_le_mul_of_nonneg_right hpr1 hy1
  have hb2 : (a21 * x1 + a22 * x2) * y2 ≤ b2 * y2 := Int.mul_le_mul_of_nonneg_right hpr2 hy2
  have he1 : (a11 * y1 + a21 * y2) * x1 = (a11 * x1) * y1 + (a21 * x1) * y2 := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm y1 x1, ← Int.mul_assoc,
        Int.mul_assoc a21 y2 x1, Int.mul_comm y2 x1, ← Int.mul_assoc]
  have he2 : (a12 * y1 + a22 * y2) * x2 = (a12 * x2) * y1 + (a22 * x2) * y2 := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm y1 x2, ← Int.mul_assoc,
        Int.mul_assoc a22 y2 x2, Int.mul_comm y2 x2, ← Int.mul_assoc]
  have hf1 : (a11 * x1 + a12 * x2) * y1 = (a11 * x1) * y1 + (a12 * x2) * y1 :=
    Int.add_mul (a11 * x1) (a12 * x2) y1
  have hf2 : (a21 * x1 + a22 * x2) * y2 = (a21 * x1) * y2 + (a22 * x2) * y2 :=
    Int.add_mul (a21 * x1) (a22 * x2) y2
  omega
