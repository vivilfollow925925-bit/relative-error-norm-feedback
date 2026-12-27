import StopGuarantee

/-!
Private stopping for the squared-gradient score. The expectation is a finite
sum over the private index, conditional on a fixed instance and oracle tape.
Only the smooth upper model is needed, so convexity can be omitted.
-/
noncomputable section
open scoped Gradient RealInnerProductSpace
namespace NormStop.PrivateStop

variable {n i j : ℕ} {p δ : ℝ}

section Descent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {X Y : ℕ → E} {low : ℝ}

lemma unitDrop (diff : Differentiable ℝ f) (smooth : LipschitzWith 1 (∇ f))
    {x y : E} (err : ‖y - ∇ f x‖ ≤ δ * ‖∇ f x‖) :
    (1-δ^2)*‖∇ f x‖^2 ≤ 2*(f x - f (x-y)) := by
  have u := ObjectiveBridge.upper diff smooth x (x-y)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, LC.Q,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at u
  have e : ‖y - ∇ f x‖^2 ≤ (δ * ‖∇ f x‖)^2 := by
    nlinarith only [err, norm_nonneg (y - ∇ f x)]
  rw [mul_pow, ← real_inner_self_eq_norm_sq (y - ∇ f x), inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_comm (∇ f x) y,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  linarith only [u,e]

/-- The terminal gradient is paid for by the remaining objective gap.
No report at time n and no attainment of the lower bound are required. -/
theorem budget (diff : Differentiable ℝ f) (smooth : LipschitzWith 1 (∇ f))
    (lb : ∀ x, low ≤ f x)
    (move : ∀ i < n, X (i+1) = X i - Y i)
    (err : ∀ i < n, ‖Y i - ∇ f (X i)‖ ≤ δ * ‖∇ f (X i)‖) :
    (1-δ^2)*(∑ i ∈ Finset.range n, ‖∇ f (X i)‖^2) + ‖∇ f (X n)‖^2
      ≤ 2*(f (X 0)-low) := by
  have cost : (1-δ^2)*(∑ i ∈ Finset.range n, ‖∇ f (X i)‖^2)
      ≤ 2*(f (X 0)-f (X n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (fun i hi => move i (Nat.lt_succ_of_lt hi))
        (fun i hi => err i (Nat.lt_succ_of_lt hi))
      have last := unitDrop diff smooth (err n (Nat.lt_succ_self n))
      rw [← move n (Nat.lt_succ_self n)] at last
      rw [Finset.sum_range_succ]
      linarith only [prev,last]
  have last := unitDrop diff smooth (x := X n) (y := ∇ f (X n)) (δ := 0) (by simp)
  linarith only [cost,last,lb (X n - ∇ f (X n))]
end Descent

/-- Private index law on 0 through n, with zero mass outside the horizon. -/
def law (p : ℝ) (n j : ℕ) : ℝ :=
  (if j < n then p else if j = n then 1 else 0) / (1 + (n:ℝ)*p)

def mean (p : ℝ) (n : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), law p n j * G j

lemma mean_eq (p : ℝ) (n : ℕ) (G : ℕ → ℝ) :
    mean p n G = (p * (∑ j ∈ Finset.range n, G j) + G n) / (1 + (n:ℝ)*p) := by
  have pre : (∑ j ∈ Finset.range n, law p n j * G j) =
      p / (1 + (n:ℝ)*p) * (∑ j ∈ Finset.range n, G j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [law, if_pos (Finset.mem_range.mp hj)]
  rw [mean,Finset.sum_range_succ,pre,law,if_neg (lt_irrefl n),if_pos rfl]
  ring

theorem distribution (hp : 0 ≤ p) (n : ℕ) :
    (∀ j, 0 ≤ law p n j) ∧ (∑ j ∈ Finset.range (n+1), law p n j) = 1 := by
  constructor
  · intro j
    unfold law
    split_ifs <;> positivity
  · have e := mean_eq p n (fun _ => 1)
    simp only [mean,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
    rw [e, mul_comm p, add_comm _ (1 : ℝ), div_self (by positivity)]

/-- Convert a pathwise cost bound to the normalized expected score. -/
lemma score (hp : 0 ≤ p) {D : ℝ} (hD : 0 < D) {G : ℕ → ℝ}
    (cost : p * (∑ i ∈ Finset.range n, G i) + G n ≤ D) :
    mean p n (fun j => G j / D) ≤ 1 / (1 + (n:ℝ)*p) := by
  rw [mean_eq, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((div_le_one hD).mpr cost) (by positivity)

/-- A fixed oracle tape gives a state transition independent of the private
index. The state may record the entire past, including steps and reports.
The current report is a function of this state, before the next action. -/
structure Oracle (S E : Type*) [Sub E] where
  start : S
  point : S → E
  report : S → E
  next : S → ℝ → S
  zero : ∀ s, point (next s 0) = point s
  one : ∀ s, point (next s 1) = point s - report s

def step (j i : ℕ) : ℝ := if i < j then 1 else 0

lemma length (hj : j ≤ n) :
    (∑ i ∈ Finset.range n, step j i) = (j:ℝ) := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    simp [h]
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      calc
        _ = ∑ _i ∈ Finset.range (n+1), (1:ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [step, if_pos (Finset.mem_range.mp hi)]
        _ = _ := by simp
    · have h' : j ≤ n := by omega
      rw [Finset.sum_range_succ,ih h',step,if_neg (not_lt_of_ge h'),add_zero]

theorem admissible (hj : j ∈ Finset.range (n+1)) :
    (∀ i, 0 ≤ step j i) ∧ (∑ i ∈ Finset.range n, step j i) ≤ (n:ℝ) := by
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨fun i => ?_, ?_⟩
  · unfold step
    split_ifs <;> norm_num
  · rw [length le]
    exact Nat.cast_le.mpr le

namespace Oracle
variable {S E : Type*} [Sub E] (o : Oracle S E)

def run (h : ℕ → ℝ) : ℕ → S
  | 0 => o.start
  | k+1 => o.next (run h k) (h k)

def full : ℕ → S := o.run (fun _ => 1)
def stopped (j : ℕ) : ℕ → S := o.run (step j)

/-- The entire state, hence also the report, agrees through time j. -/
theorem common (hij : i ≤ j) : o.stopped j i = o.full i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i < j := hij
    change o.next (o.stopped j i) (step j i) = o.next (o.full i) 1
    rw [ih lt.le,step,if_pos lt]

/-- Past time j the state may change, but the position remains fixed. -/
theorem endpoint (hj : j ≤ n) : o.point (o.stopped j n) = o.point (o.full j) := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rw [o.common le_rfl]
    · have h' : j ≤ n := by omega
      change o.point (o.next (o.stopped j n) (step j n)) = _
      rw [step,if_neg (not_lt_of_ge h'),o.zero,ih h']

lemma mean_endpoint (p : ℝ) (n : ℕ) (F : E → ℝ) :
    mean p n (fun j => F (o.point (o.stopped j n))) =
    mean p n (fun j => F (o.point (o.full j))) := by
  unfold mean
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun x => law p n j * F x)
    (o.endpoint (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
end Oracle

variable {S E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {f : E → ℝ} {low : ℝ}

/-- Conditional expected score for every fixed tape. The only error bounds
needed are those on the uninterrupted path. In particular, after stopping
the oracle can respond to the zero actions without any coupling of reports. -/
theorem guarantee (o : Oracle S E) (diff : Differentiable ℝ f)
    (smooth : LipschitzWith 1 (∇ f)) (lb : ∀ x, low ≤ f x)
    (gap : low < f (o.point o.start)) (hd : 0 ≤ δ) (hu : δ < 1)
    (err : ∀ i < n, ‖o.report (o.full i) - ∇ f (o.point (o.full i))‖ ≤
      δ * ‖∇ f (o.point (o.full i))‖) :
    mean (1-δ^2) n (fun j =>
      ‖∇ f (o.point (o.stopped j n))‖^2 / (2*(f (o.point o.start)-low))) ≤
      1 / (1 + (n:ℝ)*(1-δ^2)) := by
  have hp : 0 ≤ 1-δ^2 := by nlinarith
  have hD : 0 < 2*(f (o.point o.start)-low) := mul_pos (by norm_num) (sub_pos.mpr gap)
  have cost := budget (X := fun i => o.point (o.full i))
    (Y := fun i => o.report (o.full i)) diff smooth lb (fun i _ => o.one (o.full i)) err
  have eq := o.mean_endpoint (1-δ^2) n
    (fun x => ‖∇ f x‖^2 / (2*(f (o.point o.start)-low)))
  exact le_trans eq.le (score hp hD (G := fun i => ‖∇ f (o.point (o.full i))‖^2) cost)

#print axioms NormStop.PrivateStop.budget
#print axioms NormStop.PrivateStop.distribution
#print axioms NormStop.PrivateStop.admissible
#print axioms NormStop.PrivateStop.Oracle.endpoint
#print axioms NormStop.PrivateStop.guarantee
end NormStop.PrivateStop
