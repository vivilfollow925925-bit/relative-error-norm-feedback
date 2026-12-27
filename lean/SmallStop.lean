import Small

/-! A finite threshold including the unspent terminal gap. -/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace EdgeStop.Small
set_option maxHeartbeats 2200000

variable {p t δ a : ℝ} {n : ℕ}

def coef (t p : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => t*((coef t p k + p)/(t+p))

def blend (t p : ℝ) (k : ℕ) := (coef t p k + p)/(t+p)
def mass (t p : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, blend t p i

theorem range (ht : 0 < t) (hp : 0 < p) (i : ℕ) :
    0 ≤ coef t p i ∧ coef t p i ≤ t ∧ 0 < blend t p i ∧ blend t p i ≤ 1 := by
  have rec (k : ℕ) : 0 ≤ coef t p k ∧ coef t p k ≤ t := by
    induction k with
    | zero => exact ⟨le_rfl,ht.le⟩
    | succ k ih =>
      rw [coef]
      have le := ih.1
      refine ⟨by positivity,?_⟩
      exact mul_le_of_le_one_right ht.le ((div_le_one (by positivity : 0 < t+p)).mpr
        (add_le_add_right ih.2 p))
  have r := rec i
  have h0 := r.1
  unfold blend
  exact ⟨r.1,r.2,by positivity,(div_le_one (by positivity : 0 < t+p)).mpr
    (add_le_add_right r.2 p)⟩

theorem mass_eq (ht : 0 < t) (hp : 0 < p) (n : ℕ) :
    p*((n:ℝ)-mass t p n) = coef t p n := by
  induction n with
  | zero => simp [coef,mass]
  | succ k ih =>
    have rel : blend t p k * (t+p) = coef t p k + p :=
      div_mul_cancel₀ _ (by positivity : 0 < t+p).ne'
    have eq : coef t p (k+1) = t*blend t p k := rfl
    unfold mass at ih ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ,eq]
    linarith only [ih,rel]

lemma combine {b c q v v' : ℝ} (ht : 0 < t) (hp : 0 < p)
    (i : ℕ) (weak : p*v ≤ b) (strong : c*q ≤ b+t*(v-v')) :
    c*(blend t p i*q) + coef t p (i+1)*v' ≤ b + coef t p i*v := by
  obtain ⟨_,_,pos,le⟩ := range ht hp i
  have rel : blend t p i * (t+p) = coef t p i + p :=
    div_mul_cancel₀ _ (by positivity : 0 < t+p).ne'
  rw [show coef t p (i+1) = t*blend t p i from rfl]
  linarith only [mul_le_mul_of_nonneg_left weak (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_left strong pos.le,congrArg (fun u => u*v) rel]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {low : ℝ} {X Y : ℕ → E}

theorem bound (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) (lb : ∀ z, low ≤ f z)
    (hd : 0 < δ) (hu : δ < 1) (radius : 4*δ*(1+δ) ≤ (1-δ)^3)
    (move : ∀ i < n, X (i+1) = X i - Y i)
    (err : ∀ i < n, ‖Y i-∇ f (X i)‖ ≤ δ * ‖∇ f (X i)‖) :
    let t := 2*(1+δ)/(1-δ)
    let p := 1-δ^2
    (1+coef t p n)*‖∇ f (X n)‖^2 +
       2*(1/(1+δ))*(∑ i ∈ Finset.range n, blend t p i*‖Y i‖^2) ≤ 2*(f (X 0)-low) := by
  intro t p
  have hp : 0 < p := by dsimp only [p]; nlinarith
  have model := ObjectiveBridge.model diff conv smooth
  obtain ⟨ha,ht,eq,small⟩ := parameters hd hu radius
  let c := 2*(1/(1+δ))
  have rec : coef t p n*‖∇ f (X n)‖^2 +
       c*(∑ i ∈ Finset.range n, blend t p i*‖Y i‖^2) ≤ 2*(f (X 0)-f (X n)) := by
    induction n with
    | zero => simp [coef]
    | succ k ih =>
      have prev := ih (fun i hi => move i (Nat.lt_succ_of_lt hi))
        (fun i hi => err i (Nat.lt_succ_of_lt hi))
      have hk := Nat.lt_succ_self k
      have weak := NormStop.PrivateStop.unitDrop diff smooth (err k hk)
      have strong := charge model hd ha ht eq small (err k hk)
      rw [← move k hk] at strong weak
      have h := combine (p:=p) (t:=t) (c:=c) ht hp k weak strong
      rw [Finset.sum_range_succ]
      linarith only [h,prev]
  change _ + c*_ ≤ _
  linarith only [rec,last model lb (X n)]

theorem guarantee (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) (lb : ∀ z, low ≤ f z)
    (hd : 0 < δ) (hu : δ < 1) (radius : 4*δ*(1+δ) ≤ (1-δ)^3)
    (move : ∀ i < n, X (i+1) = X i - Y i)
    (err : ∀ i < n, ‖Y i-∇ f (X i)‖ ≤ δ * ‖∇ f (X i)‖) :
    let t := 2*(1+δ)/(1-δ)
    let p := 1-δ^2
    ∀ T : ℝ, 2*(f (X 0)-low) ≤
        (1+coef t p n + 2*(1/(1+δ))*(1-δ)^2*mass t p n)*T →
    (∀ i < n, ‖Y i‖^2 ≤ (1-δ)^2*T → ‖∇ f (X i)‖^2 ≤ T) ∧
    ((∀ i < n, (1-δ)^2*T < ‖Y i‖^2) → ‖∇ f (X n)‖^2 ≤ T) := by
  intro t p T cond
  constructor
  · intro i hi hit
    have cmp := (NormStop.report (err i hi)).1
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr hu))
    rw [← mul_pow]
    exact (pow_le_pow_left (mul_nonneg (sub_nonneg.mpr hu.le) (norm_nonneg _)) cmp 2).trans hit
  · intro miss
    have ht : 0 < t := by dsimp only [t]; exact div_pos (by positivity) (sub_pos.mpr hu)
    have hp : 0 < p := by dsimp only [p]; nlinarith
    have bd := bound diff conv smooth lb hd hu radius move err
    change (1+coef t p n)*_ + 2*(1/(1+δ))*
      (∑ i ∈ Finset.range n, blend t p i*‖Y i‖^2) ≤ _ at bd
    have s : mass t p n * ((1-δ)^2*T) ≤ ∑ i ∈ Finset.range n, blend t p i*‖Y i‖^2 := by
      rw [mass, Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (miss i (Finset.mem_range.mp hi)).le (range ht hp i).2.2.1.le
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (range ht hp n).1)
    linarith only [bd,cond,mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*(1/(1+δ)))]

#print axioms EdgeStop.Small.range
#print axioms EdgeStop.Small.mass_eq
#print axioms EdgeStop.Small.combine
#print axioms EdgeStop.Small.bound
#print axioms EdgeStop.Small.guarantee
end EdgeStop.Small
