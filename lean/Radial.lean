import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# One radial plane for the norm-feedback lower bound

The two plane coordinates, one plateau coordinate and one flat coordinate
form an actual report in four-dimensional Euclidean space. The scalar P
stands for (1 - δ²) (b² + 2). All step lengths h ≥ 0 are allowed.
-/

noncomputable section
open Real Set Filter Asymptotics
open scoped BigOperators RealInnerProductSpace Gradient Topology
namespace Radial
set_option maxHeartbeats 1600000

def a (h : ℝ) := min 1 h
def κ (h : ℝ) : ℝ := if h < 2 then 1 else 1/2
def v (b P t h : ℝ) := ((1 - a h) * t^2 + P) / (2*b - 1)
def s (b P t h : ℝ) := t^2 - (v b P t h)^2
def flat (b P t h : ℝ) := √((1 - κ h) * s b P t h)

variable {b P t h : ℝ}

structure Params (b P t h : ℝ) : Prop where
  base : 2 ≤ b
  pos : 0 < P
  le : P ≤ t
  unit : t ≤ 1
  step : 0 ≤ h

theorem coeff (hh : 0 ≤ h) :
    0 ≤ a h ∧ a h ≤ 1 ∧ 1/2 ≤ κ h ∧ κ h ≤ 1 ∧ a h ≤ h * κ h := by
  have al : 0 ≤ a h := le_min zero_le_one hh
  have au : a h ≤ 1 := min_le_left _ _
  have ah : a h ≤ h := min_le_right _ _
  refine ⟨al, au, ?_⟩
  by_cases lt : h < 2
  · rw [κ, if_pos lt]
    exact ⟨by norm_num, le_rfl, by simpa only [mul_one] using ah⟩
  · rw [κ, if_neg lt]
    exact ⟨le_rfl, by norm_num, by linarith⟩

namespace Params
variable (p : Params b P t h)
include p

lemma bounds :
    0 ≤ v b P t h ∧ v b P t h ≤ 2*t/3 ∧
    0 ≤ s b P t h ∧ s b P t h ≤ 1 ∧ t^2/2 ≤ s b P t h := by
  have tp := p.pos.trans_le p.le
  have hp : 0 < 2*b - 1 := by linarith [p.base]
  obtain ⟨al,au,_⟩ := coeff p.step
  have vp : 0 ≤ v b P t h :=
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr au) (sq_nonneg t)) p.pos.le) hp.le
  have ts : t^2 ≤ t := by nlinarith [p.unit]
  have vu : v b P t h ≤ 2*t/3 := by
    rw [v, div_le_iff₀ hp]
    nlinarith only [p.le, ts, mul_nonneg al (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr p.base) tp.le]
  have vv := pow_le_pow_left vp vu 2
  refine ⟨vp,vu,?_⟩
  unfold s
  constructor
  · nlinarith only [vv,sq_nonneg t]
  constructor
  · linarith only [ts,p.unit,sq_nonneg (v b P t h)]
  · nlinarith only [vv,sq_nonneg t]

theorem cost : t^2 + P ≤ 2*b*v b P t h + a h * s b P t h := by
  have hp : 0 < 2*b - 1 := by linarith [p.base]
  have he : (2*b-1)*v b P t h = (1-a h)*t^2+P :=
    mul_div_cancel₀ _ hp.ne'
  obtain ⟨vp,vu,_⟩ := p.bounds
  have vl : v b P t h ≤ 1 := by linarith [p.unit]
  have av := mul_le_mul_of_nonneg_right (coeff p.step).2.1 (sq_nonneg (v b P t h))
  unfold s
  nlinarith only [he,av,mul_nonneg vp (sub_nonneg.mpr vl)]

theorem flat_sq :
    (flat b P t h)^2 = (1 - κ h) * s b P t h :=
  Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (coeff p.step).2.2.2.1)
    p.bounds.2.2.1)

theorem spare (hh : 2 ≤ h) : t/2 ≤ flat b P t h := by
  have hf := p.flat_sq
  rw [κ,if_neg (not_lt.mpr hh)] at hf
  have fn : 0 ≤ flat b P t h := Real.sqrt_nonneg _
  nlinarith only [hf,fn,p.bounds.2.2.2.2]

end Params

/-- The radius is measured in units of √2. The actual squared radius is 2u². -/
theorem radius {u w : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h) (hw : 0 ≤ w) (wu : w ≤ 1) :
    2 ≤ 2*u^2 + h*w*(h*κ h - a h*u) := by
  obtain ⟨al,au,kl,_,ak⟩ := coeff hh
  have up : 0 ≤ u := by linarith
  rcases le_total (a h*u) (h*κ h) with good|bad
  · have extra := mul_nonneg (mul_nonneg hh hw) (sub_nonneg.mpr good)
    nlinarith only [hu,extra,sq_nonneg (u-1)]
  have small : h ≤ 2*u := by
    linarith only [bad,mul_le_mul_of_nonneg_left kl hh,
      mul_le_mul_of_nonneg_right au up]
  have hs : h*a h*w ≤ 2*u :=
    (mul_le_of_le_one_right (mul_nonneg hh al) wu).trans
      ((mul_le_of_le_one_right hh au).trans small)
  have first := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*u + 2 - h*a h*w by linarith)
  have second := mul_nonneg (mul_nonneg hh hw) (sub_nonneg.mpr ak)
  linarith only [first,second]

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 4)

def rot (g : Plane) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  (fun i => if i.val = 0 then -g 1 else g 0)

def pack (b : ℝ) (g : Plane) (e : ℝ) : Space := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  (fun i => if i.val = 0 then b else if i.val = 1 then g 0 else
    if i.val = 2 then g 1 else e)

lemma plane_sq (g : Plane) : ‖g‖^2 = (g 0)^2 + (g 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

lemma rot_sq (g : Plane) : ‖rot g‖^2 = ‖g‖^2 := by
  rw [plane_sq,plane_sq]
  change (-g 1)^2 + (g 0)^2 = _
  ring

lemma rot_orthogonal (g : Plane) : ⟪g,rot g⟫ = 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change ⟪g 0,-g 1⟫ + ⟪g 1,g 0⟫ = 0
  simp [RCLike.inner_apply,mul_comm]

lemma pack_sq (b e : ℝ) (g : Plane) : ‖pack b g e‖^2 = b^2 + ‖g‖^2 + e^2 := by
  rw [PiLp.norm_sq_eq_of_L2,plane_sq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Real.norm_eq_abs,sq_abs,add_zero]
  change b^2 + ((g 0)^2 + ((g 1)^2 + e^2)) = _
  ring

lemma pack_sub (b e c f : ℝ) (g k : Plane) :
    pack b g e - pack c k f = pack (b-c) (g-k) (e-f) := by
  ext i
  rw [PiLp.sub_apply]
  change (if i.val = 0 then b else if i.val = 1 then g 0 else
    if i.val = 2 then g 1 else e) -
    (if i.val = 0 then c else if i.val = 1 then k 0 else
    if i.val = 2 then k 1 else f) =
    (if i.val = 0 then b-c else if i.val = 1 then (g-k) 0 else
    if i.val = 2 then (g-k) 1 else e-f)
  simp only [PiLp.sub_apply]
  split_ifs <;> rfl

/-- Projection onto the closed ball of radius √2. -/
def grad (z : Plane) : Plane :=
  if ‖z‖ ≤ √2 then z else (√2 / ‖z‖) • z

def huber (z : Plane) : ℝ := ⟪grad z,z⟫ - ‖grad z‖^2/2

theorem saturated {z : Plane} (hz : 2 ≤ ‖z‖^2) :
    ‖grad z‖^2 = 2 ∧ ∃ u : ℝ, 1 ≤ u ∧ z = u • grad z := by
  have hr := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases small : ‖z‖ ≤ √2
  · rw [grad,if_pos small]
    exact ⟨le_antisymm ((pow_le_pow_left (norm_nonneg z) small 2).trans he.le) hz,
      1,le_rfl,(one_smul ℝ z).symm⟩
  have big := lt_of_not_ge small
  have nz := hr.trans big
  rw [grad,if_neg small]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr nz),div_mul_cancel₀ _ nz.ne',he]
  · refine ⟨‖z‖ / √2, (one_le_div hr).mpr big.le, ?_⟩
    have prod : ‖z‖ / √2 * (√2 / ‖z‖) = 1 := by
      field_simp [hr.ne',nz.ne']
    rw [smul_smul,prod,one_smul]

theorem huber_formula (z : Plane) :
    huber z = if ‖z‖ ≤ √2 then ‖z‖^2/2 else √2*‖z‖-1 := by
  unfold huber
  by_cases small : ‖z‖ ≤ √2
  · rw [if_pos small,grad,if_pos small,real_inner_self_eq_norm_sq]
    ring
  have big := lt_of_not_ge small
  have nz := lt_trans (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) big
  have hs := (saturated ((Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm.le.trans
    (pow_le_pow_left (Real.sqrt_nonneg 2) big.le 2))).1
  rw [if_neg small,hs,grad,if_neg small,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp [nz.ne']
  ring

/-- The coefficient in the gradient direction, with the perpendicular
coefficient fixed by the intended squared norm. -/
def along (h w : ℝ) := a h*w/4
def across (h w : ℝ) := √(κ h*w/2-(along h w)^2)
def direction (g : Plane) (h w : ℝ) : Plane :=
  along h w • g + across h w • rot g

theorem feasible {w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) (wu : w ≤ 1) :
    0 ≤ κ h*w/2 - (along h w)^2 := by
  obtain ⟨al,au,kl,_⟩ := coeff hh
  have nn := mul_nonneg al hw
  have aw := mul_le_of_le_one_left hw au
  have ss := mul_le_of_le_one_right nn (aw.trans wu)
  have bound := mul_le_mul_of_nonneg_right kl hw
  unfold along
  nlinarith only [hw,ss,bound,aw]

theorem geometry {w : ℝ} {g : Plane} (hh : 0 ≤ h) (hw : 0 ≤ w)
    (wu : w ≤ 1) (hg : ‖g‖^2 = 2) :
    ‖direction g h w‖^2 = κ h*w ∧ 2*⟪g,direction g h w⟫ = a h*w := by
  have sq : (across h w)^2 = κ h*w/2-(along h w)^2 := Real.sq_sqrt (feasible hh hw wu)
  have orth : ⟪rot g,g⟫ = 0 := (real_inner_comm _ _).trans (rot_orthogonal g)
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    simp only [direction,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,rot_orthogonal,orth,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,rot_sq,hg]
    linarith only [sq]
  · simp only [direction,inner_add_right,real_inner_smul_right,rot_orthogonal,
      real_inner_self_eq_norm_sq,hg,along]
    ring

theorem stays {w : ℝ} {z : Plane} (hh : 0 ≤ h) (hw : 0 ≤ w) (wu : w ≤ 1)
    (hz : 2 ≤ ‖z‖^2) :
    2 ≤ ‖z - h • direction (grad z) h w‖^2 := by
  obtain ⟨hg,u,hu,eq⟩ := saturated hz
  obtain ⟨dn,dp⟩ := geometry hh hw wu hg
  let y := direction (grad z) h w
  have ex : ‖z - h • y‖^2 = 2*u^2 + h*w*(h*κ h - a h*u) := by
    have rep : z - h • y = u • grad z - h • y := congrArg (fun x => x - h • y) eq
    rw [rep,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hg,real_inner_comm (grad z) y,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change ‖y‖^2 = κ h*w at dn
    change 2*⟪grad z,y⟫ = a h*w at dp
    rw [dn]
    linear_combination -h*u*dp
  exact (radius hu hh hw wu).trans ex.symm.le

def report (b P t h : ℝ) (z : Plane) : Space :=
  pack (v b P t h) (direction (grad z) h (s b P t h)) (flat b P t h)

def truth (b : ℝ) (z : Plane) : Space := pack b (grad z) 0

theorem truth_sq {z : Plane} (hz : 2 ≤ ‖z‖^2) (b : ℝ) : ‖truth b z‖^2 = b^2+2 := by
  rw [truth,pack_sq,(saturated hz).1]
  ring

namespace Params
variable (p : Params b P t h) {z : Plane}
include p

theorem total (hz : 2 ≤ ‖z‖^2) : ‖report b P t h z‖ = t := by
  obtain ⟨_,_,sp,su,_⟩ := p.bounds
  have dn := (geometry p.step sp su (saturated hz).1).1
  have e : ‖report b P t h z‖^2 = t^2 := by
    rw [report,pack_sq,dn,p.flat_sq,s]
    ring
  have l := e.le
  have r := e.ge
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (p.pos.le.trans p.le)] at l r
  exact le_antisymm l r

theorem error (hz : 2 ≤ ‖z‖^2) :
    ‖report b P t h z - truth b z‖^2 ≤ b^2 + 2 - P := by
  obtain ⟨_,_,sp,su,_⟩ := p.bounds
  have hg := (saturated hz).1
  obtain ⟨dn,dp⟩ := geometry p.step sp su hg
  let u := direction (grad z) h (s b P t h)
  have dist : ‖u - grad z‖^2 = κ h*s b P t h + 2 - a h*s b P t h := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hg,
      real_inner_comm (grad z) u]
    change ‖u‖^2 = κ h*s b P t h at dn
    change 2*⟪grad z,u⟫ = a h*s b P t h at dp
    linarith only [dn,dp]
  rw [report,truth,pack_sub,pack_sq,sub_zero,p.flat_sq,dist]
  have he : s b P t h = t^2 - (v b P t h)^2 := rfl
  linarith only [he,p.cost]

theorem next (hz : 2 ≤ ‖z‖^2) :
    2 ≤ ‖z - h • direction (grad z) h (s b P t h)‖^2 :=
  stays p.step p.bounds.2.2.1 p.bounds.2.2.2.1 hz

theorem relative {δ : ℝ} (hd : 0 ≤ δ) (he : P = (1-δ^2)*(b^2+2))
    (hz : 2 ≤ ‖z‖^2) :
    ‖report b P t h z - truth b z‖ ≤ δ * ‖truth b z‖ := by
  have h2 : ‖report b P t h z - truth b z‖^2 ≤ (δ * ‖truth b z‖)^2 := by
    rw [mul_pow,truth_sq hz]
    nlinarith only [p.error hz,he]
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hd (norm_nonneg _))] at h2
  exact h2
end Params

/-! The gradient used above is the gradient of the radial Huber function
on the entire plane, including the boundary of the ball. -/

lemma grad_ball (z : Plane) : ‖grad z‖^2 ≤ 2 := by
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases small : ‖z‖ ≤ √2
  · rw [grad,if_pos small]
    exact (pow_le_pow_left (norm_nonneg z) small 2).trans he.le
  exact (saturated (he.symm.le.trans
    (pow_le_pow_left (Real.sqrt_nonneg 2) (lt_of_not_ge small).le 2))).1.le

lemma projection (z w : Plane) (hw : ‖w‖^2 ≤ 2) :
    ⟪z-grad z,w-grad z⟫ ≤ 0 := by
  by_cases small : ‖z‖ ≤ √2
  · rw [grad,if_pos small,sub_self,inner_zero_left]
  have hz : 2 ≤ ‖z‖^2 :=
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm.le.trans
      (pow_le_pow_left (Real.sqrt_nonneg 2) (lt_of_not_ge small).le 2)
  obtain ⟨hg,u,hu,eq⟩ := saturated hz
  have ha : ⟪grad z,w⟫ ≤ 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith only [hw,hg,sq_nonneg (‖grad z‖-‖w‖)])
  have hd : z - grad z = (u-1) • grad z := by
    rw [sub_smul,one_smul,← eq]
  rw [hd,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,hg]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr ha)

lemma interp (x y : Plane) :
    ‖grad x-grad y‖^2/2 ≤ huber y-huber x-⟪grad x,y-x⟫ := by
  have p := projection y (grad x) (grad_ball x)
  simp only [huber,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    real_inner_comm (grad x) y,real_inner_comm (grad y) y,
    real_inner_comm (grad x) (grad y)] at p ⊢
  linarith only [p]

theorem model (x y : Plane) :
    0 ≤ huber y-huber x-⟪grad x,y-x⟫ ∧
    huber y-huber x-⟪grad x,y-x⟫ ≤ ‖y-x‖^2/2 := by
  refine ⟨le_trans (by positivity) (interp x y), ?_⟩
  have i := interp y x
  rw [← neg_sub y x,inner_neg_right] at i
  have v := real_inner_le_norm (grad y-grad x) (y-x)
  rw [inner_sub_left] at v
  nlinarith only [i,v,sq_nonneg (‖grad y-grad x‖-‖y-x‖)]

theorem huber_gradient (z : Plane) : HasGradientAt huber (grad z) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hε] with x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have h := model z (z+x)
  rw [add_sub_cancel_left] at h
  simp only [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2.trans (by nlinarith [norm_nonneg x])

theorem huber_convex : ConvexOn ℝ univ huber := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u w hu hw he
  let z := u • x + w • y
  have l := mul_nonneg hu (model z x).1
  have r := mul_nonneg hw (model z y).1
  rw [inner_sub_right] at l r
  have eq : ⟪grad z,z⟫ = u*⟪grad z,x⟫ + w*⟪grad z,y⟫ := by
    conv => lhs; arg 2; change u • x + w • y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  change huber z ≤ u*huber x + w*huber y
  linarith only [l,r,eq,congrArg (fun a => a*huber z) he,
    congrArg (fun a => a*⟪grad z,z⟫) he]

theorem huber_smooth : LipschitzWith 1 (∇ huber) := by
  rw [show ∇ huber = grad from gradient_eq huber_gradient]
  apply LipschitzWith.of_dist_le_mul
  intro y x
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  have i := interp x y
  have j := interp y x
  rw [norm_sub_rev (grad x) (grad y)] at i
  rw [← neg_sub y x,inner_neg_right] at j
  have v := real_inner_le_norm (grad y-grad x) (y-x)
  rw [inner_sub_left] at v
  by_contra! bad
  have hlt := mul_lt_mul_of_pos_left bad ((norm_nonneg _).trans_lt bad)
  linarith only [i,j,v,hlt]

def trajectory (b P : ℝ) (T H : ℕ → ℝ) (z : Plane) : ℕ → Plane
  | 0 => z
  | i+1 =>
    let x := trajectory b P T H z i
    x - H i • direction (grad x) (H i) (s b P (T i) (H i))

/-- A finite prefix of arbitrary nonnegative lengths. The first coordinate
is assumed to stay on its plateau. Its displacement is accounted for
separately from the radial dynamics. -/
theorem prefixRun {δ : ℝ} {T H : ℕ → ℝ} {z : Plane} (n : ℕ)
    (hd : 0 ≤ δ) (he : P = (1-δ^2)*(b^2+2))
    (hz : 2 ≤ ‖z‖^2) (hp : ∀ i < n, Params b P (T i) (H i)) :
    let Z := trajectory b P T H z
    (∀ i ≤ n, 2 ≤ ‖Z i‖^2 ∧ ‖∇ huber (Z i)‖^2 = 2) ∧
    ∀ i < n, let y := report b P (T i) (H i) (Z i)
             let g := pack b (∇ huber (Z i)) 0
             ‖y‖ = T i ∧ ‖y-g‖ ≤ δ*‖g‖ ∧ (2 ≤ H i → T i/2 ≤ y 3) := by
  intro Z
  have inv (i : ℕ) (hi : i ≤ n) : 2 ≤ ‖Z i‖^2 := by
    induction i with
    | zero => exact hz
    | succ i ih => exact (hp i hi).next (ih (Nat.le_of_succ_le hi))
  constructor
  · intro i hi
    rw [(huber_gradient _).gradient]
    exact ⟨inv i hi,(saturated (inv i hi)).1⟩
  · intro i hi
    have h := inv i hi.le
    rw [(huber_gradient _).gradient]
    exact ⟨(hp i hi).total h, (hp i hi).relative hd he h, fun hl => (hp i hi).spare hl⟩

#print axioms Radial.coeff
#print axioms Radial.Params.bounds
#print axioms Radial.Params.cost
#print axioms Radial.Params.spare
#print axioms Radial.radius
#print axioms Radial.saturated
#print axioms Radial.huber_formula
#print axioms Radial.feasible
#print axioms Radial.geometry
#print axioms Radial.stays
#print axioms Radial.Params.total
#print axioms Radial.Params.error
#print axioms Radial.Params.next
#print axioms Radial.Params.relative
#print axioms Radial.model
#print axioms Radial.huber_gradient
#print axioms Radial.huber_convex
#print axioms Radial.huber_smooth
#print axioms Radial.prefixRun
end Radial
