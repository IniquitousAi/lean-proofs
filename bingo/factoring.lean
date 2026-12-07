/-- Standalone Lean 4 proof for Factoring card (Step 4: MACHINE CHECKED, partial algebraic core).
    Proves Fermat's difference-of-squares factorization identity for all integers
    plus a concrete checked factorization witness for N = 5915 = 91 * 65. -/

theorem fermat_diff_squares_int (x y : Int) :
    (x + y) * (x - y) = x * x - y * y := by
  have h1 : (x + y) * (x - y) = x * (x - y) + y * (x - y) := Int.add_mul x y (x - y)
  have h2 : x * (x - y) = x * x - x * y := Int.mul_sub x x y
  have h3 : y * (x - y) = y * x - y * y := Int.mul_sub y x y
  have h4 : x * y = y * x := Int.mul_comm x y
  omega

theorem fermat_diff_squares_nat (x y : Nat) (h : y <= x) :
    (x + y) * (x - y) = x * x - y * y := by
  have hsq : y * y <= x * x := Nat.mul_le_mul h h
  have hi : ((x + y) * (x - y) : Nat) = x * x - y * y ↔
      ((((x + y) * (x - y) : Nat) : Int) = ((x * x - y * y : Nat) : Int)) := by
    exact ⟨fun a => congrArg Int.ofNat a, Int.ofNat.inj⟩
  rw [hi, Int.natCast_mul, Int.natCast_add, Int.natCast_sub h, Int.natCast_sub hsq, Int.natCast_mul, Int.natCast_mul]
  exact fermat_diff_squares_int (x : Int) (y : Int)

theorem concrete_rsa_toy_witness :
    91 * 65 = 5915 ∧ 78 * 78 - 13 * 13 = 5915 := by
  decide
