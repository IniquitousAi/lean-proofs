-- Standalone Lean 4 proof for Riemann card (Step 4: MACHINE CHECKED).
-- Proves the functional-equation reflection of the critical strip,
-- rho |-> 1 - rho, is an involution and its only fixed points are the
-- critical line Re(rho) = 1/2 (2 * numerator = denominator). The full
-- Riemann Hypothesis stays OPEN.

def refl (z : Int × Int) : Int × Int := (z.2 - z.1, z.2)

theorem refl_involutive (z : Int × Int) : refl (refl z) = z := by
  obtain ⟨n, d⟩ := z
  simp [refl]
  omega

theorem refl_fixed_iff (z : Int × Int) : refl z = z ↔ 2 * z.1 = z.2 := by
  obtain ⟨n, d⟩ := z
  simp [refl]
  omega

theorem half_is_fixed : refl (1, 2) = (1, 2) := by decide
