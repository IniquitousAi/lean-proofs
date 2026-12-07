-- Standalone Lean 4 proof for Navier-Stokes card (Step 4: MACHINE CHECKED).
-- Proves the discrete toy model u_{n+1} = u_n + u_n^2 (Euler step of u' = u^2,
-- the quadratic nonlinearity behind fluid blow-up) stays positive, at least
-- doubles every step, and blows past 1,000,000 by step 10. The full 3D
-- Navier-Stokes existence/blow-up question stays OPEN.

def step (u : Nat) : Nat := u + u*u

theorem step_gt (u : Nat) (h : 1 ≤ u) : u < step u := by
  have h1 : u ≤ u * u := by
    have hm := Nat.mul_le_mul_left u h
    simpa using hm
  unfold step
  omega

theorem step_ge_two_mul (u : Nat) (h : 1 ≤ u) : 2 * u ≤ step u := by
  have h1 : u ≤ u * u := by
    have hm := Nat.mul_le_mul_left u h
    simpa using hm
  unfold step
  omega

def it : Nat → Nat → Nat
  | 0, u => u
  | n+1, u => step (it n u)

theorem it_pos (u : Nat) (hu : 1 ≤ u) : ∀ n : Nat, 1 ≤ it n u := by
  intro n
  induction n with
  | zero => simpa [it] using hu
  | succ k ih =>
    have hs : it (k+1) u = step (it k u) := rfl
    have hh := step_gt (it k u) ih
    rw [hs]
    omega

theorem it_ge (u : Nat) (hu : 1 ≤ u) : ∀ n : Nat, 2^n * u ≤ it n u := by
  intro n
  induction n with
  | zero => simp [it]
  | succ k ih =>
    have hpos := it_pos u hu k
    have hsucc : it (k+1) u = step (it k u) := rfl
    have h2 : 2 * it k u ≤ step (it k u) := step_ge_two_mul (it k u) hpos
    have h2' : it k u * 2 ≤ step (it k u) := by rw [Nat.mul_comm]; exact h2
    have ih2 : (2^k * u) * 2 ≤ it k u * 2 := Nat.mul_le_mul_right 2 ih
    have hp : 2^(k+1) * u = (2^k * u) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 u, ← Nat.mul_assoc]
    rw [hp, hsucc]
    exact Nat.le_trans ih2 h2'

theorem toy_blows_past_million : 1000000 < it 10 1 := by decide
