import EdgeStop

/-! A one-dimensional attained lower example, valid on every feasible path. -/
noncomputable section
open Real Set Filter Asymptotics
open scoped Gradient RealInnerProductSpace Topology
namespace EdgeStop.Flat
set_option maxHeartbeats 1000000
variable {b A : ℝ} {h δ : ℕ → ℝ} {n : ℕ}

def f (b x : ℝ) := x * min b x - (min b x)^2 / 2

lemma model (b x y : ℝ) :
    0 ≤ f b y - f b x - min b x*(y-x) ∧
    f b y - f b x - min b x*(y-x) ≤ (y-x)^2 := by
  unfold f
  rcases le_total x b with hx|hx <;> rcases le_total y b with hy|hy
  · rw [min_eq_right hx,min_eq_right hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]
  · rw [min_eq_right hx,min_eq_left hy]
    constructor <;> nlinarith [sq_nonneg (b-x),sq_nonneg (y-b),sq_nonneg (y-x),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [min_eq_left hx,min_eq_right hy]
    constructor <;> nlinarith [sq_nonneg (y-b),sq_nonneg (x-b),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [min_eq_left hx,min_eq_left hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]

theorem gradient (b x : ℝ) : HasGradientAt (f b) (min b x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hp
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hp] with v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  have he := model b x (x+v)
  rw [add_sub_cancel_left] at he
  have innerEq : ⟪min b x, v⟫_ℝ = min b x * v := by simp [RCLike.inner_apply,mul_comm]
  rw [Real.norm_eq_abs,innerEq,abs_of_nonneg he.1,Real.norm_eq_abs]
  refine he.2.trans ?_
  rw [Real.norm_eq_abs] at hv
  nlinarith [abs_nonneg v,sq_abs v]

theorem properties (hb : 0 < b) :
    ConvexOn ℝ univ (f b) ∧ Differentiable ℝ (f b) ∧
    LipschitzWith 1 (∇ (f b)) ∧ f b 0 = 0 ∧ ∀ x, 0 ≤ f b x := by
  have zero : f b 0 = 0 := by simp [f,min_eq_right hb.le]
  refine ⟨⟨convex_univ,?_⟩,fun x => (gradient b x).differentiableAt,?_,zero,?_⟩
  · intro x _ y _ u v hu hv uv
    let z := u*x+v*y
    change f b z ≤ u*f b x+v*f b y
    have hz : min b z * z = u*(min b z*x)+v*(min b z*y) := by
      dsimp only [z]
      ring
    linarith only [hz,mul_nonneg hu (model b z x).1,mul_nonneg hv (model b z y).1,
      congrArg (fun a => a*f b z) uv,congrArg (fun a => a*(min b z*z)) uv]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(gradient b x).gradient,(gradient b y).gradient,Real.dist_eq,Real.dist_eq,
      NNReal.coe_one,one_mul]
    have he := abs_min_sub_min_le_max b x b y
    rwa [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at he
  · intro x
    have h := (model b 0 x).1
    rwa [zero,min_eq_right hb.le,zero_mul,sub_zero,sub_zero] at h

def report (b r x : ℝ) := (1-r)*min b x
lemma relative (b x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖report b r x - ∇ (f b) x‖ ≤ r * ‖∇ (f b) x‖ := by
  rw [(gradient b x).gradient,report,show (1-r)*min b x-min b x = -r*min b x by ring,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hr]

def run (b A : ℝ) (h δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => b*(1+A)
  | i+1 => run b A h δ i - h i * report b (δ i) (run b A h δ i)

lemma path (hb : 0 < b) (hh : ∀ i < n, 0 ≤ h i) (hd : ∀ i < n, δ i ≤ 1)
    (ha : (∑ i ∈ Finset.range n, weight h δ i) ≤ A) :
    run b A h δ n = b*(1+A-(∑ i ∈ Finset.range n, weight h δ i)) ∧
    b ≤ run b A h δ n := by
  have eq : run b A h δ n = b*(1+A-(∑ i ∈ Finset.range n, weight h δ i)) := by
    induction n with
    | zero => simp [run]
    | succ k ih =>
      have le : 0 ≤ weight h δ k := mul_nonneg (hh k (Nat.lt_succ_self k))
        (sub_nonneg.mpr (hd k (Nat.lt_succ_self k)))
      rw [Finset.sum_range_succ] at ha
      have prev := ih (fun i hi => hh _ (Nat.lt_succ_of_lt hi))
        (fun i hi => hd _ (Nat.lt_succ_of_lt hi)) (by linarith only [ha,le])
      have sat : b ≤ run b A h δ k := by
        rw [prev]
        nlinarith only [mul_le_mul_of_nonneg_left
          (show (∑ i ∈ Finset.range k, weight h δ i) ≤ A by linarith only [ha,le]) hb.le]
      rw [run,report,min_eq_left sat,prev,Finset.sum_range_succ]
      unfold weight
      ring
  refine ⟨eq,?_⟩
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left ha hb.le]

theorem score (hb : 0 < b) (hh : ∀ i < n, 0 ≤ h i) (hd : ∀ i < n, δ i ≤ 1)
    (ha : (∑ i ∈ Finset.range n, weight h δ i) ≤ A) :
    2*f b (run b A h δ 0) = b^2*(1+2*A) ∧
    ‖∇ (f b) (run b A h δ n)‖^2 / (2*f b (run b A h δ 0)) = 1/(1+2*A) := by
  have hA : 0 ≤ A := le_trans (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hh i (Finset.mem_range.mp hi)) (sub_nonneg.mpr (hd i (Finset.mem_range.mp hi)))) ha
  have start : b ≤ b*(1+A) := by nlinarith
  have cost : 2*f b (run b A h δ 0) = b^2*(1+2*A) := by
    rw [run,f,min_eq_left start]
    ring
  refine ⟨cost,?_⟩
  rw [cost,(gradient b _).gradient,min_eq_left (path hb hh hd ha).2,Real.norm_eq_abs,sq_abs]
  field_simp

#print axioms EdgeStop.Flat.gradient
#print axioms EdgeStop.Flat.properties
#print axioms EdgeStop.Flat.relative
#print axioms EdgeStop.Flat.path
#print axioms EdgeStop.Flat.score
end EdgeStop.Flat
