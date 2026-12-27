import EdgeStop

/-!
Mean gradient control on all terminal windows. The product is kept finite.
-/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace EdgeStop.Window
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ κ : ℝ} {i j m n : ℕ} {x y : E} {g : E → E} {f : E → ℝ}

lemma increment (model : LC.Model f g) (err : ‖y-g x‖ ≤ δ*‖g x‖) :
    ‖y‖^2+(1-5*δ^2)*‖g x‖^2 - 2*(‖g x‖^2-‖g (x-y)‖^2) ≤ 2*(f x-f (x-y)) := by
  have ip := LC.interp model x (x-y)
  have rev := LC.interp model (x-y) x
  rw [sub_sub_cancel] at ip
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,← neg_sub (g x) (g (x-y)),
    show LC.Q (-(g x-g (x-y))) = LC.Q (g x-g (x-y)) by
      simp only [LC.Q,inner_neg_left,inner_neg_right,neg_neg]] at rev
  have er : ‖y-g x‖^2 ≤ (δ*‖g x‖)^2 := by nlinarith only [err,norm_nonneg (y-g x)]
  rw [mul_pow,← real_inner_self_eq_norm_sq (y-g x)] at er
  have sq := LC.q0 (g x-g (x-y) - (2:ℝ) • (y-g x))
  rw [LC.expand] at sq
  simp only [LC.Q,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (g x) (g (x-y)),real_inner_comm (g x) y,real_inner_comm (g (x-y)) y,
    real_inner_self_eq_norm_sq] at ip rev er sq
  linarith only [ip,rev,er,sq]

def window (q : ℕ → ℝ) (j n : ℕ) := ∑ i ∈ Finset.range n, q (j-(i+1))

lemma shift {q : ℕ → ℝ} (j n : ℕ) :
    window q j (n+1) = window q j n + q (j-(n+1)) := Finset.sum_range_succ _ _

variable {X Y : ℕ → E}

theorem segment (model : LC.Model f g)
    (move : ∀ i < j, X (i+1) = X i - Y i)
    (err : ∀ i < j, ‖Y i-g (X i)‖ ≤ δ*‖g (X i)‖) (size : n ≤ j) :
    window (fun k => ‖Y k‖^2) j n +
      (1-5*δ^2)*window (fun k => ‖g (X k)‖^2) j n -
      2*(‖g (X (j-n))‖^2-‖g (X j)‖^2) ≤ 2*(f (X (j-n))-f (X j)) := by
  induction n with
  | zero => simp [window]
  | succ k ih =>
    have prev := ih (by omega)
    have i : j-(k+1) < j := by omega
    have a := increment model (err _ i)
    rw [← move _ i,show j-(k+1)+1 = j-k by omega] at a
    simp only [shift]
    linarith only [prev,a]

lemma proj (move : ∀ i < j, X (i+1) = X i - Y i) (size : n ≤ j) (v : E) :
    2*⟪v,X (j-n)-X j⟫ ≤ (n:ℝ)*‖v‖^2 + window (fun k => ‖Y k‖^2) j n := by
  induction n with
  | zero => simp [window]
  | succ k ih =>
    have prev := ih (by omega)
    have i : j-(k+1) < j := by omega
    have eq := move _ i
    rw [show j-(k+1)+1 = j-k by omega] at eq
    rw [eq,inner_sub_right,inner_sub_right] at prev
    have sq := sq_nonneg (‖v‖-‖Y (j-(k+1))‖)
    rw [Nat.cast_succ,shift,inner_sub_right]
    linarith only [prev,sq,real_inner_le_norm v (Y (j-(k+1)))]

theorem control (model : LC.Model f g)
    (move : ∀ i < j, X (i+1) = X i - Y i)
    (err : ∀ i < j, ‖Y i-g (X i)‖ ≤ δ*‖g (X i)‖) (size : n ≤ j) :
    (1-5*δ^2)*window (fun k => ‖g (X k)‖^2) j n ≤
      ((n:ℝ)+2)*‖g (X (j-n))‖^2 := by
  have cv := model.lower (X (j-n)) (X j)
  have b := proj move size (g (X (j-n)))
  rw [inner_sub_right] at cv b
  linarith only [cv,b,segment model move err size,sq_nonneg ‖g (X j)‖]

def factor (κ : ℝ) (m n : ℕ) :=
  ∏ k ∈ Finset.Ico m n, (1-κ/((k:ℝ)+3))

lemma product {G : ℕ → ℝ} (hn : m ≤ n) (hk : κ ≤ 1)
    (bound : ∀ l ≤ n, κ*window G j l ≤ ((l:ℝ)+2)*G (j-l)) :
    window G j m ≤ factor κ m n * window G j n := by
  induction n, hn using Nat.le_induction with
  | base => simp [factor]
  | succ n hn ih =>
    have b := bound (n+1) le_rfl
    rw [Nat.cast_succ] at b
    have bp : 0 < (n:ℝ)+3 := by positivity
    have s : window G j n ≤ (1-κ/((n:ℝ)+3))*window G j (n+1) := by
      rw [sub_mul,one_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ bp]
      rw [shift] at b ⊢
      linarith only [b]
    have hp : 0 ≤ factor κ m n := by
      apply Finset.prod_nonneg
      intro k _
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (k:ℝ)+3)).mpr
        (by linarith only [hk,Nat.cast_nonneg (α := ℝ) k]))
    rw [factor,Finset.prod_Ico_succ_top hn,mul_assoc]
    exact (ih (fun l hl => bound l (by omega))).trans (mul_le_mul_of_nonneg_left s hp)

theorem tail (model : LC.Model f g)
    (move : ∀ i < j, X (i+1) = X i - Y i)
    (err : ∀ i < j, ‖Y i-g (X i)‖ ≤ δ*‖g (X i)‖) (size : n ≤ j) (order : m ≤ n) :
    window (fun k => ‖g (X k)‖^2) j m ≤
    factor (1-5*δ^2) m n * window (fun k => ‖g (X k)‖^2) j n :=
  product order (by nlinarith [sq_nonneg δ]) fun _ hl =>
    control model move err (hl.trans size)

#print axioms EdgeStop.Window.increment
#print axioms EdgeStop.Window.segment
#print axioms EdgeStop.Window.control
#print axioms EdgeStop.Window.product
#print axioms EdgeStop.Window.tail
end EdgeStop.Window
