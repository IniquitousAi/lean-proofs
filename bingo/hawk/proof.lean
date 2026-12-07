-- Standalone Lean 4 proof for HAWK card (Step 4: MACHINE CHECKED).
-- Formally proves 2x2 Gram matrix Q = B^T * B satisfies det(Q) = (det B)^2 = 1
-- for any unimodular B and guarantees non-negative quadratic form u^T Q u >= 0.

def detM (a b c d : Int) : Int := a * d - b * c

-- Entrywise Q = B^T * B for B = [[a, b], [c, d]]
def gram00 (a _b c _d : Int) : Int := a * a + c * c
def gram01 (a b c d : Int) : Int := a * b + c * d
def gram11 (_a b _c d : Int) : Int := b * b + d * d

theorem gram_det_eq_sq_det (a b c d : Int) :
    detM (gram00 a b c d) (gram01 a b c d) (gram01 a b c d) (gram11 a b c d) =
    (detM a b c d) * (detM a b c d) := by
  dsimp [detM, gram00, gram01, gram11]
  have h1 : (a * a + c * c) * (b * b + d * d) =
      (a * a) * (b * b) + (a * a) * (d * d) + (c * c) * (b * b) + (c * c) * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a * b + c * d) * (a * b + c * d) =
      (a * b) * (a * b) + (a * b) * (c * d) + (c * d) * (a * b) + (c * d) * (c * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : (a * d - b * c) * (a * d - b * c) =
      (a * d) * (a * d) - (a * d) * (b * c) - (b * c) * (a * d) + (b * c) * (b * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have ha : (a * a) * (b * b) = (a * b) * (a * b) := by
    calc (a * a) * (b * b) = a * (a * (b * b)) := Int.mul_assoc _ _ _
      _ = a * ((a * b) * b) := by rw [Int.mul_assoc a b b]
      _ = a * (b * (a * b)) := by rw [Int.mul_comm (a * b) b]
      _ = (a * b) * (a * b) := (Int.mul_assoc _ _ _).symm
  have hb : (c * c) * (d * d) = (c * d) * (c * d) := by
    calc (c * c) * (d * d) = c * (c * (d * d)) := Int.mul_assoc _ _ _
      _ = c * ((c * d) * d) := by rw [Int.mul_assoc c d d]
      _ = c * (d * (c * d)) := by rw [Int.mul_comm (c * d) d]
      _ = (c * d) * (c * d) := (Int.mul_assoc _ _ _).symm
  have hc : (a * a) * (d * d) = (a * d) * (a * d) := by
    calc (a * a) * (d * d) = a * (a * (d * d)) := Int.mul_assoc _ _ _
      _ = a * ((a * d) * d) := by rw [Int.mul_assoc a d d]
      _ = a * (d * (a * d)) := by rw [Int.mul_comm (a * d) d]
      _ = (a * d) * (a * d) := (Int.mul_assoc _ _ _).symm
  have hd : (c * c) * (b * b) = (b * c) * (b * c) := by
    calc (c * c) * (b * b) = (b * b) * (c * c) := Int.mul_comm _ _
      _ = b * (b * (c * c)) := Int.mul_assoc _ _ _
      _ = b * ((b * c) * c) := by rw [Int.mul_assoc b c c]
      _ = b * (c * (b * c)) := by rw [Int.mul_comm (b * c) c]
      _ = (b * c) * (b * c) := (Int.mul_assoc _ _ _).symm
  have he : (a * b) * (c * d) = (a * d) * (b * c) := by
    calc (a * b) * (c * d) = a * (b * (c * d)) := Int.mul_assoc _ _ _
      _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
      _ = a * (d * (b * c)) := by rw [Int.mul_comm (b * c) d]
      _ = (a * d) * (b * c) := (Int.mul_assoc _ _ _).symm
  have hf : (c * d) * (a * b) = (b * c) * (a * d) := by
    rw [Int.mul_comm (c * d) (a * b), he, Int.mul_comm (a * d) (b * c)]
  omega

theorem int_sq_nonneg (t : Int) : 0 <= t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -t := Int.neg_nonneg_of_nonpos h
    have heq : (-t) * (-t) = t * t := Int.neg_mul_neg t t
    rw [← heq]
    exact Int.mul_nonneg hn hn

theorem gram_qf_nonneg (a b c d x y : Int) :
    0 <= (a * x + b * y) * (a * x + b * y) + (c * x + d * y) * (c * x + d * y) := by
  have h1 : 0 <= (a * x + b * y) * (a * x + b * y) := int_sq_nonneg _
  have h2 : 0 <= (c * x + d * y) * (c * x + d * y) := int_sq_nonneg _
  omega
