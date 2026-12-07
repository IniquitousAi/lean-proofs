/-- Standalone Lean 4 proof for Elliptic curves card (Step 4: MACHINE CHECKED, partial algebraic core).
    Proves that on any short Weierstrass curve y^2 = x^3 + 7 (mod p),
    negating a point y -> (p - y) mod p preserves curve membership (group inverse law),
    plus verified points (5, 8) and (5, 9) on y^2 = x^3 + 7 (mod 17). -/

def onSecpMod (p x y : Nat) : Prop :=
  (y * y) % p = (x * x * x + 7) % p

theorem neg_y_sq_mod (p y : Nat) (hp : 0 < p) (hy : y < p) :
    (((p - y) % p) * ((p - y) % p)) % p = (y * y) % p := by
  by_cases h0 : y = 0
  · subst h0
    simp [Nat.mod_self]
  · have hlt : p - y < p := Nat.sub_lt hp (Nat.pos_of_ne_zero h0)
    rw [Nat.mod_eq_of_lt hlt]
    have hpy : ((p - y : Nat) : Int) = (p : Int) - (y : Int) := Int.natCast_sub (Nat.le_of_lt hy)
    have hdiff : ((p : Int) - (y : Int)) * ((p : Int) - (y : Int)) =
        (p : Int) * ((p : Int) - 2 * (y : Int)) + (y : Int) * (y : Int) := by
      have d1 : ((p : Int) - (y : Int)) * ((p : Int) - (y : Int)) =
          (p : Int) * ((p : Int) - (y : Int)) - (y : Int) * ((p : Int) - (y : Int)) := Int.sub_mul p y _
      have d2 : (p : Int) * ((p : Int) - (y : Int)) = (p : Int) * p - (p : Int) * y := Int.mul_sub p p y
      have d3 : (y : Int) * ((p : Int) - (y : Int)) = (y : Int) * p - (y : Int) * y := Int.mul_sub y p y
      have d4 : (p : Int) * ((p : Int) - 2 * (y : Int)) = (p : Int) * p - (p : Int) * (2 * (y : Int)) := Int.mul_sub p p (2 * y)
      have d5 : (p : Int) * (2 * (y : Int)) = 2 * ((p : Int) * (y : Int)) := by
        have a1 : (p : Int) * (2 * (y : Int)) = ((p : Int) * 2) * (y : Int) := (Int.mul_assoc p 2 y).symm
        have a2 : (p : Int) * 2 = 2 * (p : Int) := Int.mul_comm p 2
        have a3 : (2 * (p : Int)) * (y : Int) = 2 * ((p : Int) * (y : Int)) := Int.mul_assoc 2 p y
        exact a1.trans (congrArg (· * (y : Int)) a2 |>.trans a3)
      have hc : (y : Int) * p = (p : Int) * y := Int.mul_comm y p
      omega
    have hmod : (((p - y) * (p - y) : Nat) : Int) % (p : Int) = ((y * y : Nat) : Int) % (p : Int) := by
      rw [Int.natCast_mul, hpy, hdiff]
      have hc : (p : Int) * ((p : Int) - 2 * (y : Int)) + (y : Int) * (y : Int) =
          (y : Int) * (y : Int) + (p : Int) * ((p : Int) - 2 * (y : Int)) := Int.add_comm _ _
      rw [hc, Int.add_mul_emod_self_left, Int.natCast_mul]
    have hl : ((((p - y) * (p - y) % p : Nat) : Int)) = (((p - y) * (p - y) : Nat) : Int) % (p : Int) := Int.natCast_emod _ _
    have hr : (((y * y % p : Nat) : Int)) = ((y * y : Nat) : Int) % (p : Int) := Int.natCast_emod _ _
    exact Int.ofNat.inj (hl.trans (hmod.trans hr.symm))

theorem secp_neg_involution (p x y : Nat) (hp : 0 < p) (hy : y < p)
    (hon : onSecpMod p x y) : onSecpMod p x ((p - y) % p) := by
  unfold onSecpMod at *
  rw [neg_y_sq_mod p y hp hy]
  exact hon

theorem f17_point_and_neg_checked :
    ((8 * 8) % 17 = (5 * 5 * 5 + 7) % 17) ∧ ((9 * 9) % 17 = (5 * 5 * 5 + 7) % 17) := by
  decide
