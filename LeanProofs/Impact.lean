import Mathlib

/-!
# The impact estimate beside a leaderboard score (ORD-1120-IMPACTMATH1, ORD-1120-LEADERGATE1)

A person's data rows each carry a value `x i` and a weight `w i` (label points times source trust).
The impact estimate is their weighted mean, shown with a band that narrows as data grows.

What is proven here, and only under this model:
* `mean_between_min_max`: a weighted mean lies between the smallest and largest value it averages,
  so more data can move the estimate only inside that range, never make it bigger by itself.
* `band_shrinks`: the band `σ / √n` never widens as `n` grows.
* `dedupe_idempotent`, `copy_changes_nothing`: rows are a set keyed by their content hash, so adding
  a copy leaves the set, and every number read from it, unchanged.
-/

namespace Impact

open Finset

/-- A weighted mean of values that all lie in `[m, M]`, with nonnegative weights of positive total,
lies in `[m, M]`. -/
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

/-- The band `σ / √n` never widens when the amount of data grows from `n` to `n'`. -/
theorem band_shrinks (σ n n' : ℝ) (hσ : 0 ≤ σ) (hn : 0 < n) (h : n ≤ n') :
    σ / Real.sqrt n' ≤ σ / Real.sqrt n :=
  div_le_div_of_nonneg_left hσ (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt h)

/-- Adding rows that are already there changes nothing: the row set is idempotent. -/
theorem dedupe_idempotent {α : Type*} [DecidableEq α] (s : Finset α) : s ∪ s = s :=
  Finset.union_idempotent s

/-- A copy of a row already in the set (same content hash) leaves every number read from the set
unchanged: junk copies cannot raise a score. -/
theorem copy_changes_nothing {α β : Type*} [DecidableEq α] (f : Finset α → β) (s : Finset α) (a : α)
    (ha : a ∈ s) : f (insert a s) = f s := by
  rw [Finset.insert_eq_of_mem ha]

end Impact
