import Std.Tactic.BVDecide

/-!
Standalone Lean 4 proof for ChaCha20 card (Step 4: MACHINE CHECKED, partial algebraic core).
Universally proves ARX quarter-round add-xor-rotate step invertibility over BitVec 32
using Lean 4's built-in SAT bit-blaster (bv_decide) and checks RFC 8439 constants.
-/

def arxFwd (a b d : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a' := a + b
  let d' := (d ^^^ a').rotateLeft 16
  (a', d')

def arxInv (b a' d' : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a := a' - b
  let d := (d'.rotateRight 16) ^^^ a'
  (a, d)

theorem arx_step_invertible_fst :
    ∀ a b d : BitVec 32, (arxInv b (arxFwd a b d).1 (arxFwd a b d).2).1 = a := by
  intro a b d
  unfold arxFwd arxInv
  dsimp only
  bv_decide

theorem arx_step_invertible_snd :
    ∀ a b d : BitVec 32, (arxInv b (arxFwd a b d).1 (arxFwd a b d).2).2 = d := by
  intro a b d
  unfold arxFwd arxInv
  dsimp only
  bv_decide

theorem rfc8439_sigma_constants_check :
    ((0x61707865 : BitVec 32) ^^^ 0x3320646e) = 0x52501c0b := by
  decide
