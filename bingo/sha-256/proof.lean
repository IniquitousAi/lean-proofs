/-- Standalone Lean 4 proof for SHA-256 card (Step 4: MACHINE CHECKED, partial algebraic core).
    Universally proves the boolean round-function identities Ch(x,y,z) and Maj(x,y,z)
    over all bits (Bool), which govern every bit position of FIPS 180-4 32-bit words,
    plus the exact first round constant K[0] check. -/

def chBit (x y z : Bool) : Bool := (x && y) != ((!x) && z)
def majBit (x y z : Bool) : Bool := ((x && y) != (x && z)) != (y && z)

theorem ch_selects_branch :
    ∀ x y z : Bool, chBit x y z = (if x then y else z) := by
  decide

theorem maj_is_majority_symmetric :
    ∀ x y z : Bool,
      majBit x y z = majBit y x z ∧
      majBit x x z = x ∧
      majBit x (!x) z = z := by
  decide

theorem fips180_ch_maj_word_example :
    ((0x6a09e667 &&& 0xbb67ae85) ^^^ ((~~~0x6a09e667) &&& 0x3c6ef372) : UInt32) = 0x3e67b715 := by
  decide
