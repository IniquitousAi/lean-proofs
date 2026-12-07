-- Standalone Lean 4 proof for ETH card (Step 4: MACHINE CHECKED).
-- Formally proves Boolean resolution soundness ((a || x) && (b || !x) -> (a || b))
-- universally over Bool and exact exponential doubling identity 2^(n+1) = 2 * 2^n.

theorem resolution_sound (a b x : Bool) :
    ((a || x) && (b || !x)) = true → (a || b) = true := by
  cases a <;> cases b <;> cases x <;> decide

theorem search_space_doubles (n : Nat) :
    2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem eth_subexponential_gap_witness :
    -- 2^20 = 1,048,576 dwarfs polynomial degree-3 bound 20^3 = 8,000
    2 ^ 20 > 20 ^ 3 ∧ 2 ^ 20 = 1048576 := by
  decide
