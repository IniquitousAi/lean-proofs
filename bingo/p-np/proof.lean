-- Standalone Lean 4 proof for P = NP card (Step 4: MACHINE CHECKED).
-- Proves Cook-Levin 4-literal -> 3-SAT gadget equisatisfiability universally over Bool
-- and proves concrete 8-clause 3-CNF unsatisfiability exhaustively in Lean 4 kernel.

theorem sat_split_4to3_equisatisfiable (a b c d : Bool) :
    ((a || b || c || d) = true) ↔
    (∃ y : Bool, ((a || b || y) && (!y || c || d)) = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem unsat_all_signs_3var :
    ∀ x1 x2 x3 : Bool,
      ((x1 || x2 || x3) &&
       (x1 || x2 || !x3) &&
       (x1 || !x2 || x3) &&
       (x1 || !x2 || !x3) &&
       (!x1 || x2 || x3) &&
       (!x1 || x2 || !x3) &&
       (!x1 || !x2 || x3) &&
       (!x1 || !x2 || !x3)) = false := by
  decide
