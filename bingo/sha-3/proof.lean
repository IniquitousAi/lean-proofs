/-- Standalone Lean 4 proof for SHA-3 card (Step 4: MACHINE CHECKED, partial algebraic core).
    Exhaustively proves over all 32 5-bit rows (Fin 32) that Keccak's nonlinear chi step
    is an exact bijection (invertible permutation) and preserves zero. -/

def bitAt (v i : Nat) : Nat := (v / (2 ^ (i % 5))) % 2

def chi5 (x : Fin 32) : Fin 32 :=
  let v := x.val
  let b0 := (bitAt v 0 + (1 - bitAt v 1) * bitAt v 2) % 2
  let b1 := (bitAt v 1 + (1 - bitAt v 2) * bitAt v 3) % 2
  let b2 := (bitAt v 2 + (1 - bitAt v 3) * bitAt v 4) % 2
  let b3 := (bitAt v 3 + (1 - bitAt v 4) * bitAt v 0) % 2
  let b4 := (bitAt v 4 + (1 - bitAt v 0) * bitAt v 1) % 2
  ⟨(b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4) % 32, Nat.mod_lt _ (by decide)⟩

theorem keccak_chi5_is_bijective :
    (∀ x y : Fin 32, chi5 x = chi5 y → x = y) ∧
    (∀ y : Fin 32, ∃ x : Fin 32, chi5 x = y) ∧
    chi5 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide
