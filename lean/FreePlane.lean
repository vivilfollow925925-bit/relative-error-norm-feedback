import Radial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Norm feedback without a total step budget

At sufficiently long steps the radial Huber plane pays for the whole
inner-product test. The plateau report is then zero. This file treats
the two branches using the same four Euclidean coordinates as Radial.
-/

noncomputable section
open Real Radial
open scoped BigOperators RealInnerProductSpace Gradient
namespace FreePlane
set_option maxHeartbeats 2000000

variable {b P t h : ℝ}

structure Conditions (b P t h : ℝ) : Prop where
  base : 2 ≤ b
  pos : 0 < P
  tiny : P ≤ t/16
  unit : t ≤ 1
  step : 0 ≤ h

def threshold (P t : ℝ) := 4*(t^2+P)/t^2
def weight (h : ℝ) := min 1 (4*h)
def factor (b : ℝ) := 2*b/(2*b-1)
def price (P t : ℝ) := t^2/4 + 4*P + 4*P^2/t^2

namespace Conditions
variable (p : Conditions b P t h)
include p

lemma positive : 0 < t := by linarith only [p.pos,p.tiny]

lemma ordinary : Radial.Params b P t h :=
  ⟨p.base,p.pos,by linarith only [p.tiny,p.pos],p.unit,p.step⟩

lemma small : (t^2+P)^2 ≤ 2*t^2 := by
  have z := p.positive
  have l : t^2 ≤ t := by nlinarith only [mul_nonneg z.le (sub_nonneg.mpr p.unit)]
  have u : t^2+P ≤ 17*t/16 := by linarith only [l,p.tiny]
  have nn := add_nonneg (sq_nonneg t) p.pos.le
  nlinarith only [pow_le_pow_left nn u 2,sq_nonneg t]

end Conditions

lemma threshold_eq (ht : 0 < t) : threshold P t = 4*(1+P/t^2) := by
  rw [threshold,mul_div_assoc,add_div,div_self (by positivity : t^2 ≠ 0)]

/-- If the radius drops, the initial radius was at least twice the cap.
Completing the square then keeps at least half its square. -/
theorem radius {u : ℝ} (hu : 1 ≤ u) (ht : 0 < t) (hh : 0 ≤ h)
    (hp : 0 < P) (long : threshold P t ≤ h) (small : (t^2+P)^2 ≤ 2*t^2) :
    2 ≤ 2*u^2 + h^2*t^2/2 - h*u*(t^2+P) := by
  have ts : 0 < t^2 := by positivity
  have charge : 4*(t^2+P) ≤ h*t^2 := (div_le_iff₀ ts).mp long
  rcases le_total (2*u*(t^2+P)) (h*t^2) with grow|drop
  · have sq := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1) hu 2
    linarith only [sq,mul_le_mul_of_nonneg_left grow hh]
  have high : 2 ≤ u := by
    apply le_of_mul_le_mul_right _ (add_pos ts hp)
    linarith only [charge,drop]
  have half : u^2 ≤ 2*u^2 + h^2*t^2/2 - h*u*(t^2+P) := by
    apply le_of_mul_le_mul_right _ ts
    linarith only [sq_nonneg (h*t^2-u*(t^2+P)),
      mul_le_mul_of_nonneg_left small (sq_nonneg u)]
  linarith only [half,pow_le_pow_left (by norm_num : (0:ℝ) ≤ 2) high 2]

def parallelPart (P t : ℝ) := (t^2+P)/4
def normalPart (P t : ℝ) := √(t^2/4-(parallelPart P t)^2)
def largePlane (g : Plane) (P t : ℝ) : Plane :=
  parallelPart P t • g + normalPart P t • rot g
def largeFlat (t : ℝ) := √(t^2/2)
def largeReport (z : Plane) (P t : ℝ) := pack 0 (largePlane (grad z) P t) (largeFlat t)

theorem feasible (small : (t^2+P)^2 ≤ 2*t^2) :
    0 ≤ t^2/4-(parallelPart P t)^2 := by
  unfold parallelPart
  linarith only [small,sq_nonneg t]

theorem geometry {g : Plane} (hg : ‖g‖^2 = 2) (small : (t^2+P)^2 ≤ 2*t^2) :
    ‖largePlane g P t‖^2 = t^2/2 ∧ 2*⟪g,largePlane g P t⟫ = t^2+P := by
  have sq : (normalPart P t)^2 = t^2/4-(parallelPart P t)^2 :=
    Real.sq_sqrt (feasible small)
  have orth : ⟪rot g,g⟫ = 0 := (real_inner_comm _ _).trans (rot_orthogonal g)
  constructor
  · rw [← real_inner_self_eq_norm_sq]
    simp only [largePlane,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,rot_orthogonal,orth,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,rot_sq,hg]
    linarith only [sq]
  · simp only [largePlane,inner_add_right,real_inner_smul_right,rot_orthogonal,
      real_inner_self_eq_norm_sq,hg,parallelPart]
    ring

lemma largeFlat_sq (t : ℝ) : largeFlat t ^ 2 = t^2/2 :=
  Real.sq_sqrt (by positivity)

lemma largeFlat_ge (t : ℝ) : t/2 ≤ largeFlat t := by
  have hp : 0 ≤ largeFlat t := Real.sqrt_nonneg _
  nlinarith only [hp,largeFlat_sq t,sq_nonneg t]

namespace Conditions
variable (p : Conditions b P t h) {z : Plane}
include p

theorem large_stays (hz : 2 ≤ ‖z‖^2) (long : threshold P t ≤ h) :
    2 ≤ ‖z - h • largePlane (grad z) P t‖^2 := by
  obtain ⟨hg,u,hu,eq⟩ := saturated hz
  obtain ⟨dn,dp⟩ := geometry hg p.small
  let y := largePlane (grad z) P t
  have ex : ‖z - h • y‖^2 = 2*u^2 + h^2*t^2/2 - h*u*(t^2+P) := by
    have rep : z - h • y = u • grad z - h • y := congrArg (fun x => x - h • y) eq
    rw [rep,← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hg,real_inner_comm (grad z) y,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    change ‖y‖^2 = t^2/2 at dn
    change 2*⟪grad z,y⟫ = t^2+P at dp
    rw [dn]
    linear_combination -h*u*dp
  exact (radius hu p.positive p.step p.pos long p.small).trans ex.symm.le

theorem large_norm (hz : 2 ≤ ‖z‖^2) : ‖largeReport z P t‖ = t := by
  have eq : ‖largeReport z P t‖^2 = t^2 := by
    rw [largeReport,pack_sq,(geometry (saturated hz).1 p.small).1,largeFlat_sq]
    ring
  have l := eq.le
  have r := eq.ge
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),abs_of_nonneg p.positive.le] at l r
  exact le_antisymm l r

theorem large_error (hz : 2 ≤ ‖z‖^2) :
    ‖largeReport z P t - truth b z‖^2 = b^2+2-P := by
  have hg := (saturated hz).1
  obtain ⟨dn,dp⟩ := geometry hg p.small
  let u := largePlane (grad z) P t
  have dist : ‖u - grad z‖^2 = t^2/2 + 2 - (t^2+P) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq,hg,
      real_inner_comm (grad z) u]
    change ‖u‖^2 = t^2/2 at dn
    change 2*⟪grad z,u⟫ = t^2+P at dp
    linarith only [dn,dp]
  rw [largeReport,truth,pack_sub,pack_sq,sub_zero,largeFlat_sq,dist]
  ring

end Conditions

def pay (b P t h : ℝ) := if threshold P t ≤ h then 0 else v b P t h

def plane (b P t h : ℝ) (z : Plane) : Plane :=
  if threshold P t ≤ h then largePlane (grad z) P t
  else direction (grad z) h (s b P t h)

def output (b P t h : ℝ) (z : Plane) : Space :=
  if threshold P t ≤ h then largeReport z P t else report b P t h z

lemma weight_nonneg (hh : 0 ≤ h) : 0 ≤ weight h :=
  le_min zero_le_one (by linarith only [hh])

lemma effective (hh : 0 ≤ h) : 4*h*(1-a h) ≤ weight h := by
  unfold a weight
  rcases le_total h 1 with u|u
  · rw [min_eq_right u]
    exact le_min (by nlinarith only [sq_nonneg (2*h-1)]) (by nlinarith only [sq_nonneg h])
  · rw [min_eq_left u,sub_self,mul_zero]
    exact le_min zero_le_one (by linarith only [hh])

lemma factor_pos (hb : 2 ≤ b) : 0 < factor b :=
  div_pos (by linarith only [hb]) (by linarith only [hb])

namespace Conditions
variable (p : Conditions b P t h) {z : Plane}
include p

theorem combined (hz : 2 ≤ ‖z‖^2) :
    ‖output b P t h z‖ = t ∧ ‖output b P t h z - truth b z‖^2 ≤ b^2+2-P ∧
    2 ≤ ‖z - h • plane b P t h z‖^2 ∧ (output b P t h z) 0 = pay b P t h ∧
    (2 ≤ h → t/2 ≤ (output b P t h z) 3) := by
  by_cases long : threshold P t ≤ h
  · simp only [output,plane,pay,if_pos long]
    exact ⟨p.large_norm hz,(p.large_error hz).le,p.large_stays hz long,rfl,fun _ => largeFlat_ge t⟩
  · simp only [output,plane,pay,if_neg long]
    exact ⟨p.ordinary.total hz,p.ordinary.error hz,p.ordinary.next hz,rfl,
      fun hh => p.ordinary.spare hh⟩

/-- F is the actual squared gradient norm in all frozen coordinates.
E is the allowance used to set P. Their report is identically zero. -/
theorem relative_frozen {δ F E : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hF : F ≤ E)
    (he : P = (1-δ^2)*(b^2+2+E)) (hz : 2 ≤ ‖z‖^2) :
    ‖output b P t h z - truth b z‖^2 + F ≤ δ^2 * (‖truth b z‖^2 + F) := by
  rw [truth_sq hz]
  have nn : 0 ≤ 1-δ^2 := by nlinarith only [pow_le_pow_left hd hu 2]
  linarith only [(p.combined hz).2.1,he,mul_nonneg nn (sub_nonneg.mpr hF)]

lemma pay_nonneg : 0 ≤ pay b P t h := by
  unfold pay
  split
  · exact le_rfl
  · exact p.ordinary.bounds.1

lemma short_bound (short : ¬ threshold P t ≤ h) : h ≤ weight h * threshold P t := by
  have lo : 1 ≤ threshold P t := by
    rw [threshold_eq p.positive]
    linarith only [div_nonneg p.pos.le (sq_nonneg t)]
  rcases le_total 1 (4*h) with full|partial'
  · rw [weight,min_eq_left full,one_mul]
    exact (lt_of_not_ge short).le
  · rw [weight,min_eq_right partial']
    exact le_trans (show h ≤ 4*h by linarith only [p.step])
      (le_mul_of_one_le_right (by linarith only [p.step]) lo)

/-- Pointwise charge in (U4). The weight is at most one even for an arbitrarily long step. -/
theorem charge : 2*b*h*pay b P t h ≤ factor b * weight h * price P t := by
  have fp := (factor_pos p.base).le
  by_cases long : threshold P t ≤ h
  · rw [pay,if_pos long,mul_zero]
    have wp := weight_nonneg p.step
    have pp := p.pos
    unfold price
    positivity
  have ha := mul_le_mul_of_nonneg_right (effective p.step) (sq_nonneg t)
  have hb := mul_le_mul_of_nonneg_left (p.short_bound long) p.pos.le
  rw [threshold_eq p.positive] at hb
  have cost : h*(1-a h)*t^2+P*h ≤ weight h * price P t := by
    calc
      _ ≤ weight h*(t^2/4)+P*(weight h*(4*(1+P/t^2))) := by linarith only [ha,hb]
      _ = _ := by unfold price; ring
  rw [pay,if_neg long,mul_assoc (factor b)]
  calc
    _ = factor b * (h*(1-a h)*t^2+P*h) := by unfold factor v; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cost fp

end Conditions

/-! The clock estimates on the increasing part of the norm transcript.
The variables v and w are the eighth roots of consecutive squared reports.
The case α = 0 is included. -/

def tick (α v w : ℝ) := 8 * Real.log (w/v) - 4*α*(w-v)
def potential (α v : ℝ) := v^8 - 4*α*v^9/9

variable {α v w l : ℝ}

/-- A second-order lower bound with nonnegative remainder. -/
lemma eighth (hv : 0 < v) (hvw : v ≤ w) :
    28*v^6*(w-v)^2 ≤ w^8 - v^8 - 8*v^7*(w-v) := by
  let d := w-v
  have hd : 0 ≤ d := sub_nonneg.mpr hvw
  have rest : 0 ≤ 56*v^5*d^3 + 70*v^4*d^4 + 56*v^3*d^5 +
      28*v^2*d^6 + 8*v*d^7 + d^8 := by positivity
  apply sub_nonneg.mp
  convert rest using 1
  dsimp [d]
  ring

lemma tangent (au : α ≤ 1) (hv : 0 < v) (hvw : v ≤ w) (wu : w ≤ 1) :
    (8*v^7-4*α*v^8)*(w-v) ≤ potential α w - potential α v := by
  have hw := hv.trans_le hvw
  have av := (mul_le_of_le_one_left hw.le au).trans wu
  have low : 5/9 ≤ 1-4*α*w/9 := by linarith only [av]
  have non : 0 ≤ 1-4*α*w/9 := by linarith only [low]
  have top : α*v^7 ≤ v^6 := by
    apply (mul_le_of_le_one_left (by positivity : 0 ≤ v^7) au).trans
    rw [show v^7 = v^6*v by ring]
    exact mul_le_of_le_one_right (by positivity) (hvw.trans wu)
  have nn : 0 ≤ v^6*(w-v)^2 := by positivity
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left (eighth hv hvw) non,
    mul_le_mul_of_nonneg_right low nn,mul_le_mul_of_nonneg_right top (sq_nonneg (w-v)),nn]

theorem increasing (au : α ≤ 1) (hv : 0 < v) (hvw : v ≤ w) (wu : w ≤ 1) :
    v^8 * tick α v w ≤ potential α w - potential α v := by
  have hw := hv.trans_le hvw
  have lg := Real.log_le_sub_one_of_pos (div_pos hw hv)
  have le : v * Real.log (w/v) ≤ w-v := by
    have aux := mul_le_mul_of_nonneg_left lg hv.le
    rw [mul_sub,mul_div_cancel₀ _ hv.ne',mul_one] at aux
    exact aux
  apply le_trans _ (tangent au hv hvw wu)
  unfold tick
  linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ v^7)]

theorem decreasing (ha : 0 ≤ α) (hv : 0 < v) (hvw : v ≤ w) (mesh : tick α v w ≤ l) :
    tick α v w / v^8 ≤ (1+l)*(1/v^8 - 1/w^8) := by
  have hw := hv.trans_le hvw
  have lg := Real.log_le_sub_one_of_pos (div_pos (pow_pos hw 8) (pow_pos hv 8))
  rw [← div_pow,Real.log_pow] at lg
  norm_num at lg
  have bd : tick α v w ≤ w^8/v^8 - 1 := by
    rw [tick]
    linarith only [lg,mul_nonneg ha (sub_nonneg.mpr hvw)]
  have diff := sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hv 8)
    (pow_le_pow_left hv.le hvw 8))
  have right : tick α v w / w^8 ≤ 1/v^8 - 1/w^8 := by
    rw [div_le_iff₀ (pow_pos hw 8)]
    rw [sub_mul,div_mul_cancel₀ _ (pow_pos hw 8).ne',one_div,inv_mul_eq_div]
    exact bd
  calc
    _ = tick α v w / w^8 + tick α v w * (1/v^8 - 1/w^8) := by ring
    _ ≤ _ := by linarith only [right,mul_le_mul_of_nonneg_right mesh diff]

theorem log_lower (au : α ≤ 1) (hv : 0 < v) (hvw : v ≤ w) (wu : w ≤ 1) :
    4 * Real.log (w/v) ≤ tick α v w := by
  have hw := hv.trans_le hvw
  have lg := Real.log_le_sub_one_of_pos (div_pos hv hw)
  have frac : v/w ≤ 1-(w-v) := by
    rw [div_le_iff₀ hw]
    linarith only [mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr wu)]
  rw [Real.log_div hv.ne' hw.ne'] at lg
  rw [tick,Real.log_div hw.ne' hv.ne']
  linarith only [lg,frac,mul_le_of_le_one_left (sub_nonneg.mpr hvw) au]

/-- The full prefix charge after the increasing, constant, and reciprocal
terms have been bounded. No hypothesis bounds the sum of the step lengths. -/
theorem prefix_charge {I : Type*} (S : Finset I) (T H : I → ℝ) {y : ℝ}
    (pp : ∀ i ∈ S, Conditions b P (T i) (H i))
    (hb : 2 ≤ b) (hl : 0 < l) (hy : 0 ≤ y) (by' : b*y = 2)
    (hinc : l * (∑ i ∈ S, weight (H i)*(T i)^2) ≤ 1 - 4*y/9)
    (hconst : 16*l*P * (∑ i ∈ S, weight (H i)) ≤ y/16)
    (hdec : 16*l*P^2 * (∑ i ∈ S, weight (H i)/(T i)^2) ≤ y/8) :
    2*b * (∑ i ∈ S, H i * pay b P (T i) (H i)) ≤ 1/(4*l) := by
  have fp := (factor_pos hb).le
  have den : 0 < 2*b-1 := by linarith only [hb]
  have cancel : factor b * (1-y/4) = 1 := by
    unfold factor
    rw [div_mul_eq_mul_div,div_eq_iff den.ne']
    linarith only [by']
  have eq : (∑ i ∈ S, weight (H i) * price P (T i)) =
      (1/4) * (∑ i ∈ S, weight (H i)*(T i)^2) +
      4*P * (∑ i ∈ S, weight (H i)) + 4*P^2 * (∑ i ∈ S, weight (H i)/(T i)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold price
    ring
  have cost : 4*l * (∑ i ∈ S, weight (H i) * price P (T i)) ≤ 1-y/4 := by
    rw [eq]
    linarith only [hinc,hconst,hdec,hy]
  have all : 2*b * (∑ i ∈ S, H i * pay b P (T i) (H i)) ≤
      factor b * (∑ i ∈ S, weight (H i) * price P (T i)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_assoc,← mul_assoc]
    exact (pp i hi).charge
  have positive : 0 < 4*l := by positivity
  apply (le_div_iff₀ positive).mpr
  linarith only [mul_le_mul_of_nonneg_right all positive.le,
    mul_le_mul_of_nonneg_left cost fp,cancel]

#print axioms FreePlane.radius
#print axioms FreePlane.feasible
#print axioms FreePlane.geometry
#print axioms FreePlane.Conditions.large_stays
#print axioms FreePlane.Conditions.large_norm
#print axioms FreePlane.Conditions.large_error
#print axioms FreePlane.Conditions.combined
#print axioms FreePlane.Conditions.relative_frozen
#print axioms FreePlane.Conditions.charge
#print axioms FreePlane.increasing
#print axioms FreePlane.decreasing
#print axioms FreePlane.log_lower
#print axioms FreePlane.prefix_charge
end FreePlane
