import EdgeStop
import PrivateStop

/-! Deterministic stopping when the initial gap is known. -/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace EdgeStop.Small
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ t a : ℝ} {x g u y X Z : E} {n : ℕ}

lemma parameters (hd : 0 < δ) (hu : δ < 1) (radius : 4*δ*(1+δ) ≤ (1-δ)^3) :
    let t := 2*(1+δ)/(1-δ)
    let a := 1/(1+δ)
    (1+δ)*a = 1 ∧ 0 < t ∧ t*(2*a-1) = 2 ∧ δ*t^2 ≤ 1-δ^2 := by
  have hp : 0 < 1-δ := by linarith
  have dp : 0 < 1+δ := by positivity
  intro t a
  dsimp only [t,a]
  refine ⟨by field_simp,by positivity,?_,?_⟩
  · field_simp
    ring
  · rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left radius dp.le]

lemma recenter (hd : 0 < δ) (ha : (1+δ)*a = 1)
    (ht : δ*t^2 ≤ 1-δ^2) (err : ‖y-g‖ ≤ δ*‖g‖) :
    t^2*LC.Q (g-a • y) ≤ 2*⟪g-a • y,y⟫ := by
  have er : ‖y-g‖^2 ≤ (δ*‖g‖)^2 := by nlinarith only [err,norm_nonneg (y-g)]
  rw [mul_pow,← real_inner_self_eq_norm_sq (y-g),inner_sub_left,
    inner_sub_right,inner_sub_right,real_inner_comm g y,← real_inner_self_eq_norm_sq g] at er
  have id1 : (1-δ^2)*a = 1-δ := by linarith only [congrArg (fun b => (1-δ)*b) ha]
  have id2 : (1-δ^2)*a^2 + 2*δ*a = 1 := by
    linarith only [congrArg (fun b => a*b) id1,ha]
  have key : (1-δ^2)*LC.Q (g-a • y) ≤ δ*(2*⟪g-a • y,y⟫) := by
    rw [LC.expand,inner_sub_left,real_inner_smul_left,LC.Q,LC.Q]
    linarith only [er,congrArg (fun b => b*⟪g,y⟫) id1,congrArg (fun b => b*⟪y,y⟫) id2]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht (LC.q0 _)).trans key

lemma square (ht : 0 < t) (eq : t*(2*a-1) = 2)
    (bound : t^2*LC.Q X ≤ 2*⟪X,y⟫) (co : LC.Q Z ≤ ⟪Z,y⟫) :
    0 ≤ 2*⟪X,y⟫ + 2*t*⟪X,Z⟫ + (2*t*a-2)*⟪Z,y⟫ + (1-t)*LC.Q Z := by
  have sq := LC.q0 (Z - (-t) • X)
  rw [LC.expand,real_inner_comm X Z] at sq
  linarith only [sq,bound,mul_le_mul_of_nonneg_left co ht.le,
    congrArg (fun b => b*⟪Z,y⟫) eq]

lemma charge {f : E → ℝ} {v : E → E} (m : LC.Model f v)
    (hd : 0 < δ) (ha : (1+δ)*a = 1)
    (ht : 0 < t) (eq : t*(2*a-1) = 2) (small : δ*t^2 ≤ 1-δ^2)
    (err : ‖y-v x‖ ≤ δ*‖v x‖) :
    2*a*‖y‖^2 ≤ 2*(f x-f (x-y)) + t*(‖v x‖^2-‖v (x-y)‖^2) := by
  let g := v x
  let u := v (x-y)
  have ip := LC.interp m x (x-y)
  rw [sub_sub_cancel] at ip
  have rev := LC.interp m (x-y) x
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,← neg_sub (v x) (v (x-y)),
      show LC.Q (-(v x-v (x-y))) = LC.Q (v x-v (x-y)) by simp only [LC.Q,inner_neg_left,inner_neg_right,neg_neg]] at rev
  have co : LC.Q (g-u) ≤ ⟪g-u,y⟫ := by
    rw [inner_sub_left]
    dsimp only [g,u]
    linarith only [ip,rev]
  have h := square ht eq (recenter hd ha small err) co
  have diff : ‖g‖^2-‖u‖^2 = 2*⟪g,g-u⟫-LC.Q (g-u) := by
    rw [← real_inner_self_eq_norm_sq g,← real_inner_self_eq_norm_sq u]
    simp only [LC.Q,inner_sub_left,inner_sub_right,real_inner_comm u g]
    ring
  rw [inner_sub_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
      real_inner_comm (g-u) y,inner_sub_left g u y,real_inner_self_eq_norm_sq] at h
  change 2*a*‖y‖^2 ≤ 2*(f x-f (x-y))+t*(‖g‖^2-‖u‖^2)
  rw [diff]
  dsimp only [g,u] at h ⊢
  linarith only [ip,h]

#print axioms EdgeStop.Small.parameters
#print axioms EdgeStop.Small.recenter
#print axioms EdgeStop.Small.charge
end EdgeStop.Small
