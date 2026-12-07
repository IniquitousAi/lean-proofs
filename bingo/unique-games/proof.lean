-- Standalone Lean 4 proof for Unique Games card (Step 4: MACHINE CHECKED).
-- Exhaustively proves that 2-label Unique Game odd cycle C3 is 0%-completely satisfiable,
-- bounds max satisfiable edges strictly at <= 2 of 3 with a 2-of-3 witness,
-- and proves cyclic shift x -> (x + c) % k is injective over Fin k.

def c3SatCount (x1 x2 x3 : Bool) : Nat :=
  (if x1 != x2 then 1 else 0) +
  (if x2 != x3 then 1 else 0) +
  (if x3 != x1 then 1 else 0)

theorem c3_never_all_three_and_witness_two :
    (∀ x1 x2 x3 : Bool, c3SatCount x1 x2 x3 ≤ 2) ∧
    c3SatCount true false true = 2 := by
  decide

private theorem add_one_mod_inj (k a b : Nat) (hk : 0 < k)
    (h : (a + 1) % k = (b + 1) % k) : a % k = b % k := by
  have ha : (a + 1) % k = (a % k + 1) % k := by
    rw [Nat.add_mod a 1 k, Nat.add_mod (a % k) 1 k, Nat.mod_mod]
  have hb : (b + 1) % k = (b % k + 1) % k := by
    rw [Nat.add_mod b 1 k, Nat.add_mod (b % k) 1 k, Nat.mod_mod]
  rw [ha, hb] at h
  have hal : a % k < k := Nat.mod_lt a hk
  have hbl : b % k < k := Nat.mod_lt b hk
  by_cases ha_top : a % k + 1 = k <;> by_cases hb_top : b % k + 1 = k
  · omega
  · have h0 : (a % k + 1) % k = 0 := by rw [ha_top, Nat.mod_self]
    have h1 : (b % k + 1) % k = b % k + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have h0 : (a % k + 1) % k = a % k + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : (b % k + 1) % k = 0 := by rw [hb_top, Nat.mod_self]
    omega
  · have h0 : (a % k + 1) % k = a % k + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : (b % k + 1) % k = b % k + 1 := Nat.mod_eq_of_lt (by omega)
    omega

theorem ug_shift_mod_injective (k c : Nat) (x y : Fin k)
    (h : (x.val + c) % k = (y.val + c) % k) :
    x = y := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  have hmod : x.val % k = y.val % k := by
    induction c with
    | zero => simpa using h
    | succ c' ih =>
      apply ih
      apply add_one_mod_inj k (x.val + c') (y.val + c') hk
      simpa [Nat.add_assoc] using h
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
  exact Fin.ext hmod
