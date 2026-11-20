import Mathlib

/-!
# Fair credit for a contribution leaderboard

A small model of a credit log, and the fairness rules it satisfies.

The model. Credit lives in an append-only list of rows. A row names a person, an amount of credit,
and two extra fields that the score never reads: money paid and the time the person joined. When a
piece of work lands, the stamp writes rows down its build chain: the builder keeps a share `1 - α`
of the piece's value `V`, passes `α * V` on to the piece it built on, and so on; the last piece in
the chain keeps the rest. A label upgrade or a pruning is a new row, never an edit.

What is proven here, and only under this model:
* `equal_work_equal_credit`: renaming people never changes anyone's credit (anonymity).
* `zero_work_zero_credit` and `null_row`: no rows means zero credit; a zero row adds nothing.
* `money_signup_no_effect`, `rank_ignores_money_signup`: money and join time never change score
  or rank.
* `stamp_conserves`, `split_sum`: a stamp writes exactly `V`, nothing created or lost.
* `split_nonneg`, `split_share_le`: every share is between `0` and `V`.
* `total_rename`, `merge_equals_parts`: splitting one identity into many (or merging them) moves
  credit and never changes its total.
* `chain_series`: the shares `(1 - α) * α ^ k` form a convergent series summing to `1`.
* `points_ladder`, `upgrade_earns_full`, `prune_nets_zero`: the label ladder, a later upgrade
  earning the full higher points, and a pruned piece netting to zero while its rows stay visible.

Not proven here: that verification itself cannot be faked, that people do not collude to build
on each other's pieces, or that further tuning keeps paying off. Those are measured or guessed.
-/

namespace Credit

/-- The label ladder of a piece of work. -/
inductive Label
  | proven
  | measured
  | reasoned
  | guess
  deriving DecidableEq

/-- Points per label. -/
def points : Label → ℚ
  | .proven => 8
  | .measured => 4
  | .reasoned => 2
  | .guess => 1

theorem points_ladder :
    points .guess < points .reasoned ∧ points .reasoned < points .measured ∧
      points .measured < points .proven := by
  norm_num [points]

theorem points_pos (l : Label) : 0 < points l := by
  cases l <;> norm_num [points]

/-- One row of the append-only credit log. `paid` and `joined` are carried, never read. -/
structure Row (P : Type) where
  who : P
  amount : ℚ
  paid : ℚ
  joined : ℕ

variable {P : Type} [DecidableEq P]

/-- A person's credit: the sum of the amounts of their rows. -/
def score (log : List (Row P)) (a : P) : ℚ :=
  ((log.filter (fun r => r.who = a)).map Row.amount).sum

/-- All credit in the log. -/
def total (log : List (Row P)) : ℚ :=
  (log.map Row.amount).sum

@[simp] theorem score_nil (a : P) : score ([] : List (Row P)) a = 0 := rfl

theorem score_cons (r : Row P) (log : List (Row P)) (a : P) :
    score (r :: log) a = (if r.who = a then r.amount else 0) + score log a := by
  unfold score
  by_cases h : r.who = a <;> simp [h]

theorem score_append (l₁ l₂ : List (Row P)) (a : P) :
    score (l₁ ++ l₂) a = score l₁ a + score l₂ a := by
  simp [score, List.filter_append]

/-- Give every row a new name. -/
def rename (f : P → P) (log : List (Row P)) : List (Row P) :=
  log.map (fun r => { r with who := f r.who })

/-- Equal work gets equal credit: credit depends on the rows, never on who the person is. With
`f` the swap of `a` and `b`, the person holding `a`'s rows gets exactly `a`'s credit. -/
theorem equal_work_equal_credit (f : P → P) (hf : Function.Injective f)
    (log : List (Row P)) (a : P) : score (rename f log) (f a) = score log a := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    show score ({ r with who := f r.who } :: rename f log) (f a) = _
    simp only [score_cons, ih, hf.eq_iff]

/-- Zero work gets zero credit. -/
theorem zero_work_zero_credit (log : List (Row P)) (a : P) (h : ∀ r ∈ log, r.who ≠ a) :
    score log a = 0 := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    rw [score_cons, ih (fun r' hr' => h r' (by simp [hr']))]
    simp [h r (by simp)]

/-- A row of zero credit (a contribution that added nothing) changes nobody's score. -/
theorem null_row (log : List (Row P)) (r : Row P) (h : r.amount = 0) (a : P) :
    score (r :: log) a = score log a := by
  rw [score_cons]
  split_ifs <;> simp [h]

/-- Rewrite every row's money and join-time fields with anything at all. -/
def setExtras (pay : P → ℚ) (join : P → ℕ) (log : List (Row P)) : List (Row P) :=
  log.map (fun r => { r with paid := pay r.who, joined := join r.who })

/-- Money and signup never change credit. -/
theorem money_signup_no_effect (pay : P → ℚ) (join : P → ℕ) (log : List (Row P)) (a : P) :
    score (setExtras pay join log) a = score log a := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    show score ({ r with paid := pay r.who, joined := join r.who } :: setExtras pay join log) a
      = _
    simp only [score_cons, ih]

/-- Money and signup never change rank. -/
theorem rank_ignores_money_signup (pay : P → ℚ) (join : P → ℕ) (log : List (Row P))
    (a b : P) :
    score (setExtras pay join log) b < score (setExtras pay join log) a ↔
      score log b < score log a := by
  rw [money_signup_no_effect, money_signup_no_effect]

omit [DecidableEq P] in
/-- Splitting or merging identities never changes the total credit. -/
theorem total_rename (f : P → P) (log : List (Row P)) : total (rename f log) = total log := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    show (({ r with who := f r.who } :: rename f log).map Row.amount).sum = _
    simp only [List.map_cons, List.sum_cons]
    exact congrArg (r.amount + ·) ih

/-- Merging a set of identities (`m` sends each to its owner) gives the owner exactly the sum of
the parts: splitting one identity into many can neither raise nor lower its credit. -/
theorem merge_equals_parts (m : P → P) (log : List (Row P)) (a : P) :
    score (rename m log) a = ((log.filter (fun r => m r.who = a)).map Row.amount).sum := by
  induction log with
  | nil => rfl
  | cons r log ih =>
    show score ({ r with who := m r.who } :: rename m log) a = _
    rw [score_cons, ih]
    by_cases h : m r.who = a <;> simp [h]

/-- The shares of a value `V` down a chain of `n` earlier pieces: each keeps `1 - α` of what
reaches it and passes `α` on; the last keeps the rest. -/
def split (α : ℚ) : ℚ → ℕ → List ℚ
  | V, 0 => [V]
  | V, n + 1 => (1 - α) * V :: split α (α * V) n

/-- Credit adds up exactly when it splits down the chain. -/
theorem split_sum (α V : ℚ) (n : ℕ) : (split α V n).sum = V := by
  induction n generalizing V with
  | zero => simp [split]
  | succ n ih =>
    simp only [split, List.sum_cons, ih]
    ring

theorem split_nonneg (α V : ℚ) (n : ℕ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (hV : 0 ≤ V) :
    ∀ x ∈ split α V n, 0 ≤ x := by
  induction n generalizing V with
  | zero => simp [split, hV]
  | succ n ih =>
    intro x hx
    simp only [split, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact mul_nonneg (by linarith) hV
    · exact ih (α * V) (mul_nonneg h0 hV) x hx

/-- No share of a stamp is ever more than the piece's value: early pieces stay bounded. -/
theorem split_share_le (α V : ℚ) (n : ℕ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (hV : 0 ≤ V) :
    ∀ x ∈ split α V n, x ≤ V := by
  intro x hx
  rw [← split_sum α V n]
  exact List.single_le_sum (split_nonneg α V n h0 h1 hV) x hx

/-- The builder keeps `(1 - α) * V`; all earlier pieces together get exactly `α * V`. -/
theorem ancestors_get_alpha (α V : ℚ) (n : ℕ) :
    (split α V (n + 1)).head? = some ((1 - α) * V) ∧
      ((split α V (n + 1)).drop 1).sum = α * V := by
  refine ⟨rfl, ?_⟩
  show (split α (α * V) n).sum = α * V
  exact split_sum α (α * V) n

/-- A piece with `k` parents: the passed share `α * V`, split equally, adds up exactly. -/
theorem parents_split_sum (α V : ℚ) (k : ℕ) (hk : 0 < k) :
    (List.replicate k (α * V / k)).sum = α * V := by
  rw [List.sum_replicate, nsmul_eq_mul]
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- The rows a stamp writes for a piece of value `V`, builder first, then the pieces it built on. -/
def stamp (α : ℚ) : ℚ → List P → List (Row P)
  | _, [] => []
  | V, [p] => [⟨p, V, 0, 0⟩]
  | V, p :: q :: rest => ⟨p, (1 - α) * V, 0, 0⟩ :: stamp α (α * V) (q :: rest)

omit [DecidableEq P] in
/-- A stamp writes exactly the piece's value: nothing created, nothing lost. -/
theorem stamp_conserves (α V : ℚ) (chain : List P) (h : chain ≠ []) :
    total (stamp α V chain) = V := by
  induction chain generalizing V with
  | nil => exact absurd rfl h
  | cons p rest ih =>
    cases rest with
    | nil => simp [stamp, total]
    | cons q rest' =>
      have hq := ih (α * V) (List.cons_ne_nil _ _)
      simp only [stamp, total, List.map_cons, List.sum_cons] at hq ⊢
      rw [hq]
      ring

/-- The chain shares form a convergent series: for `0 ≤ α < 1` they sum to exactly `1`. -/
theorem chain_series (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) :
    HasSum (fun k : ℕ => (1 - α) * α ^ k) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - α)
  have hne : (1 - α) ≠ 0 := by linarith
  convert h using 1
  exact (mul_inv_cancel₀ hne).symm

/-- A guess later proven: one appended row lifts it to the full proven points. -/
theorem upgrade_earns_full (log : List (Row P)) (a : P) (old new : Label) :
    score (log ++ [⟨a, points new - points old, 0, 0⟩]) a =
      score log a + (points new - points old) := by
  rw [score_append, score_cons]
  simp

/-- A pruned piece: its row and its removal row both stay in the log, and net to zero. -/
theorem prune_nets_zero (r : Row P) :
    score [r, { r with amount := -r.amount }] r.who = 0 := by
  simp [score_cons]

end Credit
