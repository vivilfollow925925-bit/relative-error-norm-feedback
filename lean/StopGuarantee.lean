import Threshold
import Smooth

/-! Uniform finite threshold for a constant-step trajectory in a real Hilbert space. -/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace NormStop
set_option maxHeartbeats 2200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {g : E → E} {δ h : ℝ} {X D : ℕ → E} {N m k : ℕ}

omit [InnerProductSpace ℝ E] in
lemma report {v y : E} (err : ‖y-v‖ ≤ δ * ‖v‖) :
    (1-δ)*‖v‖ ≤ ‖y‖ ∧ ‖y‖ ≤ (1+δ)*‖v‖ := by
  have u := norm_sub_norm_le y v
  have l := norm_sub_norm_le v y
  rw [norm_sub_rev v y] at l
  exact ⟨by linarith,by linarith⟩

lemma angle {v y : E} (hd : 0 ≤ δ) (hu : δ < 1) (step : (1+δ)*h = 1)
    (err : ‖y-v‖ ≤ δ * ‖v‖) :
    h*‖y‖^2 ≤ ⟪v,y⟫ := by
  have z : ‖y-v‖^2 ≤ (δ*‖v‖)^2 := by nlinarith only [err, norm_nonneg (y-v)]
  rw [mul_pow, ← real_inner_self_eq_norm_sq (y-v), inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm v y, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at z
  have u := (report err).2
  have d : ‖y‖^2 ≤ ((1+δ)*‖v‖)^2 := by nlinarith only [u,norm_nonneg y]
  have dp : 0 < 1+δ := by linarith
  apply le_of_mul_le_mul_left _ dp
  rw [← mul_assoc,step,one_mul]
  linarith only [mul_le_mul_of_nonneg_left z dp.le,
    mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hu.le)]

lemma progress (model : LC.Model f g) {x y : E}
    (hd : 0 ≤ δ) (hu : δ < 1) (hp : 0 < h) (step : (1+δ)*h = 1)
    (err : ‖y-g x‖ ≤ δ * ‖g x‖) :
    h^2*‖y‖^2 ≤ 2*(f x - f (x-h • y)) := by
  have u := model.upper x (x-h • y)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    LC.Q, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at u
  linarith only [u,mul_le_mul_of_nonneg_left (angle hd hu step err) hp.le]

def norms (D : ℕ → E) (i : ℕ) := ‖D i‖

lemma segment (model : LC.Model f g) (hd : 0 ≤ δ) (hu : δ < 1)
    (hp : 0 < h) (step : (1+δ)*h = 1)
    (move : ∀ i < N, X (i+1) = X i - h • D i)
    (err : ∀ i < N, ‖D i - g (X i)‖ ≤ δ * ‖g (X i)‖)
    (j i : ℕ) (ji : j ≤ i) (hi : i ≤ N) :
    h^2*(Q (norms D) i - Q (norms D) j) ≤ 2*(f (X j)-f (X i)) ∧
    ‖X i-X j‖ ≤ h*(L (norms D) i - L (norms D) j) := by
  induction i with
  | zero =>
    have e : j = 0 := by omega
    simp [e]
  | succ i ih =>
    by_cases same : j = i+1
    · simp [same]
    have lt : i < N := hi
    obtain ⟨cost, dist⟩ := ih (by omega) lt.le
    have drop := progress model hd hu hp step (err i lt)
    have tri := norm_sub_le (X i-X j) (h • D i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at tri
    rw [move i lt, Qstep, Lstep, sub_right_comm (X i) (h • D i)]
    simp only [norms] at *
    exact ⟨by linarith only [cost,drop],by linarith only [tri,dist]⟩

lemma slope (model : LC.Model f g) (hd : 0 ≤ δ) (hu : δ < 1)
    (hp : 0 < h) (step : (1+δ)*h = 1)
    (move : ∀ i < N, X (i+1) = X i - h • D i)
    (err : ∀ i < N, ‖D i - g (X i)‖ ≤ δ * ‖g (X i)‖)
    (j : ℕ) (hj : j < N) :
    (h*(1-δ))*(Q (norms D) N-Q (norms D) j) ≤
     2*norms D j*(L (norms D) N-L (norms D) j) := by
  obtain ⟨cost,dist⟩ := segment model hd hu hp step move err j N hj.le le_rfl
  have cv := model.lower (X j) (X N)
  have cs := abs_real_inner_le_norm (g (X j)) (X N-X j)
  have pe : 0 ≤ 1-δ := by linarith
  have bound : h^2*(Q (norms D) N-Q (norms D) j) ≤
      2*‖g (X j)‖*‖X N-X j‖ := by
    linarith only [cv,cost,(abs_le.mp cs).1]
  have v := mul_le_mul_of_nonneg_right (report (err j hj)).1 (norm_nonneg (X N-X j))
  have l := mul_le_mul_of_nonneg_left dist (norm_nonneg (D j))
  apply le_of_mul_le_mul_left _ hp
  unfold norms at bound l ⊢
  linarith only [mul_le_mul_of_nonneg_left bound pe,v,l]

variable [CompleteSpace E]

/-- The uninterrupted trajectory has a hit, and every hit suffices. -/
theorem guarantee (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) {low : ℝ} (lb : ∀ x, low ≤ f x)
    (hd : 0 ≤ δ) (hu : δ < 1) (hp : 0 < h) (step : (1+δ)*h = 1)
    {a c : ℝ} (hm : 0 < m) (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) (ec : c^2 = 1+a)
    (warm : 1 ≤ (m:ℝ)*a) (limit : 2*(c+1) ≤ (h*(1-δ))*(c^k-1))
    (move : ∀ i < m+k, X (i+1) = X i - h • D i)
    (err : ∀ i < m+k, ‖D i - ∇ f (X i)‖ ≤ δ * ‖∇ f (X i)‖) :
    (∃ i, m ≤ i ∧ i < m+k ∧ ‖D i‖^2 ≤ a * Q (norms D) i) ∧
    (∀ i < m+k, ‖D i‖^2 ≤ a * Q (norms D) i →
      (h*(1-δ))^2*‖∇ f (X i)‖^2 ≤ a * (2*(f (X 0)-low))) := by
  have model := ObjectiveBridge.model diff conv smooth
  have pe := sub_pos.mpr hu
  refine ⟨hit (mul_pos hp pe) (q:=norms D) (fun i => norm_nonneg _) hm hk ha hc ec warm limit
    (fun j hj => slope model hd hu hp step move err j (by omega)), ?_⟩
  intro i hi quiet
  have z := (segment model hd hu hp step move err 0 i (Nat.zero_le _) hi.le).1
  have z0 : Q (norms D) 0 = 0 := by simp [Q]
  rw [z0,sub_zero] at z
  have e := (report (err i hi)).1
  have u : ((1-δ)*‖∇ f (X i)‖)^2 ≤ ‖D i‖^2 := by
    nlinarith only [e,mul_nonneg pe.le (norm_nonneg (∇ f (X i)))]
  linarith only [mul_le_mul_of_nonneg_left (u.trans quiet) (sq_nonneg h),
      mul_le_mul_of_nonneg_left z ha.le, mul_le_mul_of_nonneg_left (lb (X i)) ha.le]

#print axioms NormStop.angle
#print axioms NormStop.segment
#print axioms NormStop.slope
#print axioms NormStop.guarantee
end NormStop
