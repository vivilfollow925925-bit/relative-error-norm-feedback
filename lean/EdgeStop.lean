import Smooth

/-!
A private mixture of prefixes, with one endpoint atom and two atoms per edge.
The oracle may remember every earlier action. Fixing its tape is sufficient.
-/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace EdgeStop
set_option maxHeartbeats 1600000
variable {n i j : ℕ} {h δ w : ℕ → ℝ}
section Costs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {f : E → ℝ} {x y : E} {a r : ℝ}

lemma adjacent (m : LC.Model f g) (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 0 ≤ r)
    (err : ‖y - g x‖ ≤ r * ‖g x‖) :
    a*(1-r)*(‖g x‖^2+‖g (x-a • y)‖^2) ≤ 2*(f x-f (x-a • y)) := by
  let u := g (x-a • y)
  have ip := LC.interp m x (x-a • y)
  rw [sub_sub_cancel,real_inner_smul_right] at ip
  change f _ + a*⟪u,y⟫ + LC.Q (g x-u)/2 ≤ f x at ip
  have er := (real_inner_le_norm u (g x-y)).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_rev _ _).le.trans err) (norm_nonneg _))
  rw [inner_sub_right] at er
  have dist : LC.Q (g x-u) = ‖g x‖^2+‖u‖^2-2*⟪u,g x⟫ := by
    rw [LC.Q,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (g x) u,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  change a*(1-r)*(‖g x‖^2+‖u‖^2) ≤ _
  linarith only [ip,mul_le_mul_of_nonneg_left er ha,
    mul_nonneg (mul_nonneg ha hr) (sq_nonneg (‖g x‖-‖u‖)),
    mul_nonneg (sub_nonneg.mpr hu) (LC.q0 (g x-u)),congrArg (fun t => a*t) dist]

lemma last (m : LC.Model f g) {low : ℝ} (lb : ∀ z, low ≤ f z) (x : E) :
    ‖g x‖^2 ≤ 2*(f x-low) := by
  have hi := m.upper x (x-g x)
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,LC.Q,inner_neg_left,
      inner_neg_right,neg_neg,real_inner_self_eq_norm_sq] at hi
  linarith only [hi,lb (x-g x)]

def weight (h δ : ℕ → ℝ) (i : ℕ) := h i * (1 - δ i)
def total (w : ℕ → ℝ) (n : ℕ) := 1 + 2*(∑ i ∈ Finset.range n, w i)
def raw (w : ℕ → ℝ) (n : ℕ) (q : ℕ → ℝ) :=
  q n + ∑ i ∈ Finset.range n, w i * (q i + q (i+1))
def mean (w : ℕ → ℝ) (n : ℕ) (q : ℕ → ℝ) := raw w n q / total w n

lemma budget (m : LC.Model f g) {low : ℝ} (lb : ∀ z, low ≤ f z)
    {X Y : ℕ → E} (hh : ∀ i < n, 0 ≤ h i ∧ h i ≤ 1)
    (hd : ∀ i < n, 0 ≤ δ i)
    (move : ∀ i < n, X (i+1) = X i - h i • Y i)
    (err : ∀ i < n, ‖Y i-g (X i)‖ ≤ δ i * ‖g (X i)‖) :
    raw (weight h δ) n (fun i => ‖g (X i)‖^2) ≤ 2*(f (X 0)-low) := by
  have b : (∑ i ∈ Finset.range n, weight h δ i * (‖g (X i)‖^2+‖g (X (i+1))‖^2))
        ≤ 2*(f (X 0)-f (X n)) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have pr := ih (fun i hi => hh i (Nat.lt_succ_of_lt hi))
        (fun i hi => hd i (Nat.lt_succ_of_lt hi))
        (fun i hi => move i (Nat.lt_succ_of_lt hi)) (fun i hi => err i (Nat.lt_succ_of_lt hi))
      have hk := Nat.lt_succ_self k
      have step := adjacent m (hh k hk).1 (hh k hk).2 (hd k hk) (err k hk)
      rw [← move k hk] at step
      rw [Finset.sum_range_succ]
      unfold weight at pr ⊢
      linarith only [pr,step]
  simp only [raw]
  linarith only [last m lb (X n),b]
end Costs

lemma tpos (hw : ∀ i < n, 0 ≤ w i) : 0 < total w n :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i hi => hw i (Finset.mem_range.mp hi)))

theorem distribution (hw : ∀ i < n, 0 ≤ w i) :
    mean w n (fun _ => 1) = 1 ∧ ∀ q, (∀ i ≤ n, 0 ≤ q i) → 0 ≤ mean w n q := by
  constructor
  · have tm : raw w n (fun _ => 1) = total w n := by
      unfold raw total
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [mean,tm,div_self (tpos hw).ne']
  · intro q hq
    apply div_nonneg _ (tpos hw).le
    refine add_nonneg (hq n le_rfl) (Finset.sum_nonneg ?_)
    intro i hi
    have lt := Finset.mem_range.mp hi
    exact mul_nonneg (hw i lt) (add_nonneg (hq i lt.le) (hq (i+1) lt))

lemma scale {D : ℝ} (hd : 0 < D) (hw : ∀ i < n, 0 ≤ w i) {q : ℕ → ℝ}
    (bound : raw w n q ≤ D) :
    mean w n (fun i => q i / D) ≤ 1 / total w n := by
  have eq : raw w n (fun i => q i / D) = raw w n q / D := by
    unfold raw
    rw [add_div,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_div,mul_div_assoc]
  rw [mean,eq]
  exact div_le_div_of_nonneg_right ((div_le_one hd).mpr bound) (tpos hw).le

def cut (h : ℕ → ℝ) (j i : ℕ) := if i < j then h i else 0

theorem cut_le (hh : ∀ i < n, 0 ≤ h i) (j : ℕ) :
    (∀ i < n, 0 ≤ cut h j i ∧ cut h j i ≤ h i) ∧
    (∑ i ∈ Finset.range n, cut h j i) ≤ ∑ i ∈ Finset.range n, h i := by
  have box (i : ℕ) (hi : i < n) : 0 ≤ cut h j i ∧ cut h j i ≤ h i := by
    unfold cut
    split_ifs <;> simp [hh i hi]
  exact ⟨box,Finset.sum_le_sum fun i hi => (box i (Finset.mem_range.mp hi)).2⟩

structure Oracle (S E : Type*) [Sub E] [SMul ℝ E] where
  start : S
  point : S → E
  report : S → E
  next : S → ℝ → S
  move : ∀ s a, point (next s a) = point s - a • report s

section Coupling
variable {S E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (o : Oracle S E)

def Oracle.run (h : ℕ → ℝ) : ℕ → S
  | 0 => o.start
  | k+1 => o.next (run h k) (h k)

lemma Oracle.common (h : ℕ → ℝ) (hij : i ≤ j) :
    o.run (cut h j) i = o.run h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ij : i < j := hij
    change o.next (o.run (cut h j) i) (cut h j i) = o.next (o.run h i) (h i)
    rw [ih ij.le,cut,if_pos ij]

theorem Oracle.endpoint (h : ℕ → ℝ) (hj : j ≤ n) :
    o.point (o.run (cut h j) n) = o.point (o.run h j) := by
  induction n with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases he : j = n+1
    · subst j
      rw [o.common h le_rfl]
    · have hn : j ≤ n := by omega
      rw [run,o.move,cut,if_neg (not_lt_of_ge hn),zero_smul,sub_zero,ih hn]

lemma same_mean {q r : ℕ → ℝ} (eq : ∀ i ≤ n, q i = r i) :
    mean w n q = mean w n r := by
  unfold mean raw
  rw [eq n le_rfl]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [eq i lt.le,eq (i+1) lt]

variable [CompleteSpace E] {f : E → ℝ} {low : ℝ}

theorem guarantee (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) (lb : ∀ z, low ≤ f z)
    (gap : low < f (o.point o.start))
    (hh : ∀ i < n, 0 ≤ h i ∧ h i ≤ 1)
    (hd : ∀ i < n, 0 ≤ δ i ∧ δ i ≤ 1)
    (err : ∀ i < n, ‖o.report (o.run h i) - ∇ f (o.point (o.run h i))‖ ≤
      δ i * ‖∇ f (o.point (o.run h i))‖) :
    mean (weight h δ) n (fun j =>
      ‖∇ f (o.point (o.run (cut h j) n))‖^2 / (2*(f (o.point o.start)-low))) ≤
      1 / total (weight h δ) n := by
  have hw (i : ℕ) (hi : i < n) : 0 ≤ weight h δ i :=
    mul_nonneg (hh i hi).1 (sub_nonneg.mpr (hd i hi).2)
  have bd := budget (X := fun i => o.point (o.run h i)) (Y := fun i => o.report (o.run h i))
    (ObjectiveBridge.model diff conv smooth) lb hh (fun i hi => (hd i hi).1)
    (fun i _ => o.move (o.run h i) (h i)) err
  apply le_trans _ (scale (D := 2*(f (o.point o.start)-low)) (by linarith only [gap])
    hw (q := fun i => ‖∇ f (o.point (o.run h i))‖^2) bd)
  apply le_of_eq
  apply same_mean
  intro j hj
  rw [o.endpoint h hj]
end Coupling
#print axioms EdgeStop.adjacent
#print axioms EdgeStop.budget
#print axioms EdgeStop.distribution
#print axioms EdgeStop.cut_le
#print axioms EdgeStop.Oracle.endpoint
#print axioms EdgeStop.guarantee
end EdgeStop
