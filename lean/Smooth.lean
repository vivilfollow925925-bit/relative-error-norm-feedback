import Objective
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace ObjectiveBridge
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ}

lemma line_deriv (diff : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (x + u • v)) ⟪∇ f (x + t • v), v⟫ t := by
  have dl : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (diff (x + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t dl

lemma lower (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f) (x y : E) :
    f x + ⟪∇ f x,y-x⟫ ≤ f y := by
  let v := y-x
  have hl : ConvexOn ℝ univ (fun u : ℝ => f (x + u • v)) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ t _ a b ha hb hab
    have h := conv.2 (mem_univ (x + u • v)) (mem_univ (x + t • v)) ha hb hab
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
      smul_smul, smul_smul, ← add_smul] at h
    exact h
  have hd := line_deriv diff x v 0
  have hs := hl.deriv_le_slope (mem_univ 0) (mem_univ 1) zero_lt_one hd.differentiableAt
  rw [hd.deriv, slope_def_field] at hs
  simp only [v, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hs
  linarith

lemma upper (diff : Differentiable ℝ f) (smooth : LipschitzWith 1 (∇ f)) (x y : E) :
    f y ≤ f x + ⟪∇ f x,y-x⟫ + LC.Q (y-x)/2 := by
  let v := y-x
  let F := fun t : ℝ => t*⟪∇ f x,v⟫ + t^2 * (‖v‖^2/2) - f (x+t • v)
  have hd (t : ℝ) : HasDerivAt F (⟪∇ f x,v⟫ + t*‖v‖^2 - ⟪∇ f (x+t • v),v⟫) t := by
    have h := (((hasDerivAt_id' t).mul_const ⟪∇ f x,v⟫).add
      (((hasDerivAt_id' t).pow 2).mul_const (‖v‖^2/2))).sub (line_deriv diff x v t)
    convert h using 1
    norm_num
    ring
  have df : Differentiable ℝ F := fun t => (hd t).differentiableAt
  have mo : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) df.continuous.continuousOn
      df.differentiableOn ?_
    intro t ht
    have tn : 0 ≤ t := interior_subset ht
    rw [(hd t).deriv]
    have h := smooth.dist_le_mul (x+t • v) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg tn, NNReal.coe_one, one_mul] at h
    have u := (real_inner_le_norm (∇ f (x+t • v)-∇ f x) v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    rw [inner_sub_left] at u
    linarith
  have h := mo (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  simp only [F, v, zero_smul, add_zero, one_smul, add_sub_cancel, zero_pow, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_mul, one_mul, one_pow] at h
  rw [LC.Q, real_inner_self_eq_norm_sq]
  linarith

theorem model (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) : LC.Model f (∇ f) :=
  ⟨lower diff conv,upper diff smooth⟩

#print axioms ObjectiveBridge.model
end ObjectiveBridge
