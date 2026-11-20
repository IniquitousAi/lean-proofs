import Mathlib
import LeanProofs.Credit

/-!
# The impact estimate beside a leaderboard score (ORD-1120-IMPACTMATH1, ORD-1120-LEADERGATE1)

A person's data rows each carry a value `x i` and a weight `w i` (label points times source trust
times the person's standing). The impact estimate is their weighted mean, shown with a band
`c / √(∑ w)` that narrows as data grows. The work score and rank of `Credit` are untouched.

What is proven here, and only under this model:
* `mean_between_min_max`: a weighted mean lies between the smallest and largest value it averages.
* `mean_scale_invariant`: scaling every weight by `c > 0` (repeating the same rows `k` times is
  `c = k`) leaves the estimate unchanged: volume alone never raises it.
* `band_shrinks`: adding a row of positive weight strictly narrows the band `c / √(∑ w)`.
  (The Kish effective-n band is not monotone: two rows of weight 1 then one of weight 10 widen it.
  That form is not used.)
* `dedupe_idempotent`, `copy_changes_nothing`: rows are a set keyed by their content hash, so a copy
  leaves the set, and every number read from it, unchanged.
* `trust_bounded`, `verified_raises_trust`: a person's standing lies in `(0, 1]`; Daniel and the
  founders hold 1; a later joiner starts at 1/2 and reaches 1 once a stamped identity row verifies
  them. Standing weights data rows only, never the work score, so `Credit.equal_work_equal_credit`
  and `Credit.rank_ignores_money_signup` still hold.
* `Credit.root_receives_chain_share`: the root piece of a chain of `n` earlier pieces receives
  exactly `α ^ n * V` of every piece of value `V` built on it, so whoever owns the root (Daniel,
  for HHH) is paid by every chain that reaches it.
-/

namespace Impact

open Finset

theorem mean_between_min_max {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (m M : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hpos : 0 < ∑ i ∈ s, w i)
    (hx : ∀ i ∈ s, m ≤ x i ∧ x i ≤ M) :
    m ≤ (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i) ∧
      (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i) ≤ M := by
  constructor
  · rw [le_div_iff₀ hpos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).1 (hw i hi)
  · rw [div_le_iff₀ hpos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).2 (hw i hi)

/-- Scaling every weight by the same `c ≠ 0` (for `c = k`, the same rows repeated `k` times) leaves
the estimate unchanged. -/
theorem mean_scale_invariant {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (∑ i ∈ s, (c * w i) * x i) / (∑ i ∈ s, c * w i) = (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Adding a row of positive weight `w` to rows of total weight `S > 0` strictly narrows the band. -/
theorem band_shrinks (c S w : ℝ) (hc : 0 < c) (hS : 0 < S) (hw : 0 < w) :
    c / Real.sqrt (S + w) < c / Real.sqrt S := by
  apply div_lt_div_of_pos_left hc (Real.sqrt_pos.mpr hS)
  exact Real.sqrt_lt_sqrt hS.le (by linarith)

theorem dedupe_idempotent {α : Type*} [DecidableEq α] (s : Finset α) : s ∪ s = s :=
  Finset.union_idempotent s

theorem copy_changes_nothing {α β : Type*} [DecidableEq α] (f : Finset α → β) (s : Finset α) (a : α)
    (ha : a ∈ s) : f (insert a s) = f s := by
  rw [Finset.insert_eq_of_mem ha]

/-- A person's standing: 1 for Daniel and the founders, and for anyone verified by a stamped
identity row; 1/2 for a later joiner not yet verified. -/
def trust (founder verified : Bool) : ℚ := if founder || verified then 1 else 1 / 2

theorem trust_bounded (founder verified : Bool) : 0 < trust founder verified ∧ trust founder verified ≤ 1 := by
  unfold trust; split <;> norm_num

theorem verified_raises_trust : trust false false < trust false true := by
  unfold trust; norm_num

/-! ## Predictions (ORD-1120-PREDICT1): labeled, scored, and never part of work score or rank -/

/-- What a logged row is: work that earns credit, a prediction, or a taste call. -/
inductive Kind | work | prediction | taste
  deriving DecidableEq

/-- A logged row: who, what kind, and an amount. -/
structure LRow (P : Type) where
  who : P
  kind : Kind
  amount : ℚ

/-- The work score reads only work rows. -/
def workScore {P : Type} [DecidableEq P] (log : List (LRow P)) (a : P) : ℚ :=
  ((log.filter fun r => r.who = a ∧ r.kind = Kind.work).map LRow.amount).sum

/-- Adding prediction or taste rows, anywhere in the log, never changes anyone's work score, so
never their rank. -/
theorem predictions_never_change_score {P : Type} [DecidableEq P] (log extra : List (LRow P)) (a : P)
    (h : ∀ r ∈ extra, r.kind ≠ Kind.work) :
    workScore (log ++ extra) a = workScore log a := by
  unfold workScore
  rw [List.filter_append, List.map_append, List.sum_append]
  have : extra.filter (fun r => r.who = a ∧ r.kind = Kind.work) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [h r hr]
  rw [this]
  simp

/-- The Brier score of one forecast `p ∈ [0, 1]` of an event that happened (`o = 1`) or not
(`o = 0`) lies in `[0, 1]`. -/
theorem brier_bounded (p o : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ho : o = 0 ∨ o = 1) :
    0 ≤ (p - o) ^ 2 ∧ (p - o) ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rcases ho with rfl | rfl <;> nlinarith

end Impact

namespace Credit

/-- The last share of a chain split, the root piece's, is exactly `α ^ n * V`. -/
theorem root_receives_chain_share (α V : ℚ) (n : ℕ) :
    (split α V n).getLast? = some (α ^ n * V) := by
  induction n generalizing V with
  | zero => simp [split]
  | succ n ih =>
    have hne : split α (α * V) n ≠ [] := by
      cases n <;> simp [split]
    rw [split, List.getLast?_cons, ih]
    simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

end Credit
