/-- Standalone Lean 4 proof for AES card (Step 4: MACHINE CHECKED, partial algebraic core).
    Proves AddRoundKey XOR involution for all 8-bit bytes and verifies GF(2^8) MixColumns xtime
    under AES irreducible polynomial x^8 + x^4 + x^3 + x + 1 (0x1b reduction). -/

def aesXtime (b : UInt8) : UInt8 :=
  if (b &&& 0x80) != 0 then (b <<< 1) ^^^ 0x1b else b <<< 1

theorem addRoundKey_involution_byte :
    ∀ m k : UInt8, (m ^^^ k) ^^^ k = m := by
  intro m k
  have h1 : (m ^^^ k) ^^^ k = m ^^^ (k ^^^ k) := UInt8.xor_assoc m k k
  rw [h1]
  have h2 : k ^^^ k = (0 : UInt8) := by
    apply UInt8.eq_of_toBitVec_eq
    simp
  rw [h2]
  apply UInt8.eq_of_toBitVec_eq
  simp

theorem fips197_xtime_vectors :
    aesXtime 0x57 = 0xae ∧ aesXtime 0xae = 0x47 ∧ aesXtime 0x47 = 0x8e ∧ aesXtime 0x8e = 0x07 := by
  decide
