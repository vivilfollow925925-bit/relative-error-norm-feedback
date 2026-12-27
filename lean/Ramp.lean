import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebra for the increasing-gradient path. The reciprocal time is
z = 1/T. Expanding B(s) = s^2 A(s)/K as a polynomial gives one formula for
the divided difference of B and its diagonal value. The zero-step report
is specified by this diagonal formula, with value zero at the kink.
-/
noncomputable section
namespace Ramp
set_option maxHeartbeats 1000000

variable {K p W M s u z : ℝ}

def A (K p s : ℝ) := 1/16 + 3*s/K - 3*p*K/s

def B (K p s : ℝ) := s^2 * K⁻¹ * (1/16 + 3*(s*K⁻¹)) - 3*p*s

def slope (K p s u : ℝ) :=
  ((s+u)/16 + 3*(s^2+s*u+u^2)*K⁻¹)*K⁻¹ - 3*p

def X (K p s z : ℝ) := B K p s * max (1-s*z) 0

def g (K p s z : ℝ) := min 1 (X K p s z)

def Y (K p s u z : ℝ) :=
  if s = u then
    if s*z < 1 then slope K p s s * (1-s*z) - B K p s*z else 0
  else (X K p s z - X K p u z)/(s-u)

structure Window (K p s : ℝ) : Prop where
  pos : 0 < s
  start : 256*p*K ≤ s
  size : 65536*K ≤ s^2
  stop : s ≤ K/256

/-- The numerical window follows from the parameters in the mesh lemma. -/
theorem window (hW : 256 ≤ W) (hM : 1 ≤ M) (hp : 0 < p) (hk : K = M/p^2)
    (lo : W*p*K ≤ s) (hi : s ≤ K/256) : 0 < K ∧ Window K p s := by
  have hm : 0 < M := by linarith only [hM]
  have hK : 0 < K := by rw [hk]; exact div_pos hm (by positivity)
  have low := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW hp.le) hK.le).trans lo
  have hs : 0 < s := lt_of_lt_of_le (by positivity : 0 < 256*p*K) low
  have pk : p^2*K = M := by rw [hk]; field_simp
  have one : 1 ≤ p^2*K := by rw [pk]; exact hM
  have sq : (256*p*K)^2 ≤ s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr low)
      (by positivity : 0 ≤ s+256*p*K)]
  refine ⟨hK, hs, low, ?_, hi⟩
  linarith only [sq, mul_le_mul_of_nonneg_right one hK.le]

lemma baseFormula (hK : 0 < K) (hs : 0 < s) : B K p s = s^2/K * A K p s := by
  unfold A B
  field_simp
  ring

lemma slopeFormula (K p s u : ℝ) :
    B K p s - B K p u = (s-u)*slope K p s u := by
  unfold B slope
  ring

/-- The diagonal expression equals the displayed derivative on the active side. -/
lemma diagonalFormula (hK : 0 < K) (hs : 0 < s) (h : s*z < 1) :
    Y K p s s z =
      s/K * (A K p s * (2-3*s*z) + (3*s/K + 3*p*K/s)*(1-s*z)) := by
  rw [Y, if_pos rfl, if_pos h]
  unfold A B slope
  field_simp
  ring

lemma baseLower (hK : 0 < K) (hs : Window K p s) :
    13/256 * (s^2/K) ≤ B K p s := by
  have small : 3*p*K/s ≤ 3/256 := by
    rw [div_le_iff₀ hs.pos]
    linarith only [hs.start]
  have positive : 0 ≤ 3*s/K := div_nonneg
    (mul_nonneg (by norm_num) hs.pos.le) hK.le
  have coeff : 13/256 ≤ A K p s := by
    unfold A
    linarith only [small, positive]
  rw [baseFormula hK hs.pos, mul_comm (s^2/K)]
  exact mul_le_mul_of_nonneg_right coeff (by positivity)

lemma baseLarge (hK : 0 < K) (hs : Window K p s) : 3328 ≤ B K p s := by
  have high : 65536 ≤ s^2/K := (le_div_iff₀ hK).mpr hs.size
  linarith only [high, baseLower hK hs]

lemma slopeUpper (hK : 0 < K) (hp : 0 ≤ p) (hs : Window K p s)
    (hu : 0 < u) (hus : u ≤ s) : slope K p s u ≤ 44/256 * (s/K) := by
  have hi := (inv_pos.mpr hK).le
  have small : s*K⁻¹ ≤ 1/256 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hK]
    linarith only [hs.stop]
  have terms : s^2+s*u+u^2 ≤ 3*s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hus hs.pos.le,
      mul_le_mul_of_nonneg_left hus hu.le]
  have mid : (s+u)/16 + 3*(s^2+s*u+u^2)*K⁻¹ ≤ 44/256*s := by
    linarith only [mul_le_mul_of_nonneg_right terms hi,
      mul_le_mul_of_nonneg_left small hs.pos.le, hus, hs.pos]
  unfold slope
  rw [div_eq_mul_inv s K]
  linarith only [mul_le_mul_of_nonneg_right mid hi, hp]

lemma nonnegative (hK : 0 < K) (hs : Window K p s) (z : ℝ) : 0 ≤ X K p s z := by
  exact mul_nonneg (by linarith only [baseLarge hK hs]) (le_max_right _ _)

private lemma closeSign (hK : 0 < K) (hp : 0 ≤ p)
    (hs : Window K p s) (hu : Window K p u) (hus : u ≤ s) (half : s/2 ≤ u)
    (hz : 0 ≤ z) (active : s*z ≤ 1) (small : X K p s z < 1) :
    slope K p s u * (1-s*z) - B K p u*z ≤ 0 := by
  have eta := sub_nonneg.mpr active
  rw [X, max_eq_left eta] at small
  have thin : 1-s*z ≤ 1/3328 := by
    linarith only [small, mul_le_mul_of_nonneg_right (baseLarge hK hs) eta]
  have sq : s^2/4 ≤ u^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr half)
      (add_nonneg hu.pos.le (div_nonneg hs.pos.le (by norm_num : (0 : ℝ) ≤ 2)))]
  have low : 13/1024 * (s^2/K) ≤ B K p u := by
    have prev := baseLower hK hu
    rw [div_eq_mul_inv (u^2) K] at prev
    rw [div_eq_mul_inv (s^2) K]
    linarith only [prev, mul_le_mul_of_nonneg_right sq (inv_pos.mpr hK).le]
  have coeff : 44/256 * (1-s*z) ≤ 13/1024 * (s*z) := by linarith only [thin]
  have bound := mul_le_mul_of_nonneg_left coeff (div_pos hs.pos hK).le
  have upper := mul_le_mul_of_nonneg_right (slopeUpper hK hp hs hu.pos hus) eta
  have lower := mul_le_mul_of_nonneg_right low hz
  simp only [div_eq_mul_inv] at bound upper lower
  linarith only [bound, upper, lower]

/-- A positive-length secant cannot be positive when the initial cap is
unsaturated. The proof includes both activation boundaries. -/
theorem secantNonpos (hK : 0 < K) (hp : 0 ≤ p)
    (hs : Window K p s) (hu : Window K p u) (hus : u < s)
    (hz : 0 ≤ z) (small : X K p s z < 1) :
    (X K p s z - X K p u z)/(s-u) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hus.le)
  by_cases active : s*z ≤ 1
  · have old := (mul_le_mul_of_nonneg_right hus.le hz).trans active
    rcases le_total u (s/2) with far | near
    · have large : 1/2 ≤ 1-u*z := by
        linarith only [active, mul_le_mul_of_nonneg_right far hz]
      have big : 1 ≤ X K p u z := by
        rw [X, max_eq_left (sub_nonneg.mpr old)]
        have prod := mul_le_mul (baseLarge hK hu) large (by norm_num)
          (by linarith only [baseLarge hK hu] : 0 ≤ B K p u)
        linarith only [prod]
      linarith only [small, big]
    · have sign := closeSign hK hp hs hu hus.le near hz active small
      have product := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hus.le) sign
      rw [X, X, max_eq_left (sub_nonneg.mpr active), max_eq_left (sub_nonneg.mpr old)]
      have changeB := congrArg (fun v : ℝ => v * (1-s*z)) (slopeFormula K p s u)
      dsimp only at changeB
      linarith only [changeB, product]
  · have off : X K p s z = 0 := by
      rw [X, max_eq_right (by linarith only [active] : 1-s*z ≤ 0), mul_zero]
    linarith only [off, nonnegative hK hu z]

/-- The prescribed report also has the required sign for repeated mesh points. -/
theorem reportNonpos (hK : 0 < K) (hp : 0 ≤ p)
    (hs : Window K p s) (hu : Window K p u) (hus : u ≤ s)
    (hz : 0 ≤ z) (small : X K p s z < 1) : Y K p s u z ≤ 0 := by
  unfold Y
  by_cases same : s = u
  · rw [if_pos same]
    by_cases active : s*z < 1
    · rw [if_pos active]
      exact closeSign hK hp hs hs le_rfl (by linarith only [hs.pos]) hz active.le small
    · rw [if_neg active]
  · rw [if_neg same]
    exact secantNonpos hK hp hs hu (lt_of_le_of_ne hus (Ne.symm same)) hz small

theorem reportProduct (hK : 0 < K) (hp : 0 ≤ p)
    (hs : Window K p s) (hu : Window K p u) (hus : u ≤ s) (hz : 0 ≤ z) :
    Y K p s u z ≤ g K p s z * Y K p s u z := by
  unfold g
  rcases lt_or_ge (X K p s z) 1 with small | full
  · rw [min_eq_right small.le]
    have h := mul_le_mul_of_nonpos_right small.le (reportNonpos hK hp hs hu hus hz small)
    simpa only [one_mul] using h
  · rw [min_eq_left full, one_mul]

/-- The update is exact even when a mesh point is repeated. -/
theorem update (K p s u z c : ℝ) :
    c * X K p u z = c * X K p s z - (s-u)*(c * Y K p s u z) := by
  by_cases same : s = u
  · rw [same, sub_self, zero_mul, sub_zero]
  · have ne := sub_ne_zero.mpr same
    rw [Y, if_neg same]
    field_simp
    ring

/-- The terminal half-tail is saturated and has the required extra height. -/
theorem terminalHeight (hK : 0 < K) (hs : Window K p s) (hk : K = M/p^2)
    (hp : 0 < p) (last : s = W*p*K) (tail : s*z ≤ 1/2) :
    13*W^2*M/512 ≤ X K p s z ∧ 1 ≤ X K p s z := by
  have pk : p^2*K = M := by rw [hk]; field_simp
  have large := baseLarge hK hs
  have id : s^2/K = W^2*M := by
    rw [last, ← pk]
    field_simp
    ring
  have half : 1/2 ≤ max (1-s*z) 0 :=
    le_trans (by linarith only [tail]) (le_max_left _ _)
  have low := mul_le_mul_of_nonneg_left half (show 0 ≤ B K p s by linarith only [large])
  have prev := baseLower hK hs
  rw [id] at prev
  unfold X
  constructor <;> linarith only [low, large, prev]

variable {ι : Type*} [Fintype ι] {δ : ℝ}

/-- A finite weighted sum. The weights are c_j^2. Only the active mass,
the linear moment of the report, and its second moment are input bounds.
Neither an inner-product lower bound nor the error inequality is assumed. -/
theorem finiteStep (hK : 0 < K) (hp : 0 ≤ p) (pdef : p = 1-δ^2)
    (hs : Window K p s) (hu : Window K p u) (hus : u ≤ s)
    (c t : ι → ℝ) (ht : ∀ j, 0 ≤ t j)
    (tail : (∑ j, if s*t j < 1 then (c j)^2 else 0) ≤ K^2/s^2)
    (mean : (∑ j, (c j)^2 * Y K p s u (t j)) = 1+p*K^2/(s*u))
    (second : (∑ j, (c j * Y K p s u (t j))^2) ≤ (44/256)^2) :
    let G := fun j => c j * g K p s (t j)
    let D := fun j => c j * Y K p s u (t j)
    (∑ j, (G j)^2) ≤ K^2/s^2 ∧
      1+p*(∑ j, (G j)^2) ≤ (∑ j, G j * D j) ∧
      (∑ j, (D j - G j)^2) ≤ δ^2*(∑ j, (G j)^2) := by
  intro G D
  have upper : (∑ j, (G j)^2) ≤ K^2/s^2 := by
    apply le_trans _ tail
    apply Finset.sum_le_sum
    intro j _
    dsimp only [G]
    by_cases active : s*t j < 1
    · rw [if_pos active, mul_pow]
      have lo : 0 ≤ g K p s (t j) := le_min zero_le_one (nonnegative hK hs (t j))
      have hi : g K p s (t j) ≤ 1 := min_le_left _ _
      have sq : (g K p s (t j))^2 ≤ 1 := by nlinarith only [lo, hi]
      exact mul_le_of_le_one_right (sq_nonneg _) sq
    · have off : X K p s (t j) = 0 := by
        rw [X, max_eq_right (by linarith only [active] : 1-s*t j ≤ 0), mul_zero]
      rw [if_neg active, g, off, min_eq_right zero_le_one, mul_zero]
      norm_num
  have dot : 1+p*(∑ j, (G j)^2) ≤ (∑ j, G j * D j) := by
    have den : s*u ≤ s^2 := by
      linarith only [mul_le_mul_of_nonneg_left hus hs.pos.le]
    have ratio := div_le_div_of_nonneg_left (sq_nonneg K) (mul_pos hs.pos hu.pos) den
    calc
      _ ≤ 1 + p * (K^2/(s*u)) := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (upper.trans ratio) hp) 1
      _ = ∑ j, (c j)^2 * Y K p s u (t j) := by rw [mean, mul_div_assoc]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        dsimp only [G, D]
        have point := reportProduct hK hp hs hu hus (ht j)
        linarith only [mul_le_mul_of_nonneg_left point (sq_nonneg (c j))]
  refine ⟨upper, dot, ?_⟩
  have expand : (∑ j, (D j - G j)^2) =
      (∑ j, (D j)^2) + (∑ j, (G j)^2) - 2*(∑ j, G j * D j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have cost : (∑ j, (D j)^2) ≤ (44/256)^2 := second
  have pos := mul_nonneg hp (Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => sq_nonneg (G j)))
  rw [expand, show δ^2 = 1-p by linarith only [pdef]]
  linarith only [cost, dot, pos]

/-- A strictly interior two-point rule for a mean and a nondegenerate
variance strictly below the endpoint variance. -/
theorem twoInterior {l m r v : ℝ} (hl : l < m) (hr : m < r) (hv : 0 < v)
    (below : v < (m-l)*(r-m)) :
    ∃ x y α β : ℝ, l < x ∧ x < m ∧ m < y ∧ y < r ∧ 0 < α ∧ 0 < β ∧
      α+β = 1 ∧ α*x+β*y = m ∧ α*x^2+β*y^2 = m^2+v := by
  have room := (div_lt_iff (sub_pos.mpr hr)).mpr below
  obtain ⟨a, ha, ha'⟩ := exists_between room
  have ap := (div_pos hv (sub_pos.mpr hr)).trans ha
  let b := v/a
  have bp : 0 < b := div_pos hv ap
  have br : b < r-m := by
    apply (div_lt_iff ap).mpr
    rw [mul_comm]
    exact (div_lt_iff (sub_pos.mpr hr)).mp ha
  have ab : a*b = v := by
    dsimp only [b]
    field_simp
  have pos := add_pos ap bp
  refine ⟨m-a, m+b, b/(a+b), a/(a+b), ?_, ?_, ?_, ?_,
    div_pos bp pos, div_pos ap pos, ?_, ?_, ?_⟩
  · linarith only [hl, ha']
  · linarith only [ap]
  · linarith only [bp]
  · linarith only [br]
  · rw [← add_div, add_comm b a, div_self pos.ne']
  · field_simp
    ring
  · rw [← ab]
    field_simp
    ring

/-- On every positive-length piece of the reciprocal-time partition, the
three explicit moments of density 2 K^2 z have strictly interior nodes.
The result is algebraic and takes no integral or quadrature identities
as hypotheses. This also covers a piece with left endpoint zero. -/
theorem intervalQuadrature {l r : ℝ} (hK : 0 < K) (hl : 0 ≤ l) (hr : l < r) :
    ∃ x y a b : ℝ, l < x ∧ x < y ∧ y < r ∧ 0 < a ∧ 0 < b ∧
      a+b = K^2*(r^2-l^2) ∧
      a*x+b*y = 2*K^2*(r^3-l^3)/3 ∧
      a*x^2+b*y^2 = K^2*(r^4-l^4)/2 := by
  let m := 2*(r^2+r*l+l^2)/(3*(r+l))
  let v := (r^2+l^2)/2-m^2
  have rp := hl.trans_lt hr
  have sum := add_pos_of_pos_of_nonneg rp hl
  have diff := sub_pos.mpr hr
  have ml : l < m := by
    apply (lt_div_iff (by positivity : 0 < 3*(r+l))).mpr
    linarith only [mul_pos diff (show 0 < 2*r+l by positivity)]
  have mr : m < r := by
    apply (div_lt_iff (by positivity : 0 < 3*(r+l))).mpr
    linarith only [mul_pos diff (show 0 < r+2*l by positivity)]
  have var : v = (r-l)^2 * (r^2+4*r*l+l^2)/(18*(r+l)^2) := by
    dsimp only [v, m]
    field_simp
    ring
  have vp : 0 < v := by rw [var]; positivity
  have gap : (m-l)*(r-m)-v = (r-l)^2/6 := by
    dsimp only [v, m]
    field_simp
    ring
  have below : v < (m-l)*(r-m) := by
    apply sub_pos.mp
    rw [gap]
    positivity
  obtain ⟨x, y, α, β, lx, xm, my, yr, ap, bp, total, first, second⟩ :=
    twoInterior ml mr vp below
  let mass := K^2 * (r^2-l^2)
  have positive : 0 < mass := by
    apply mul_pos (sq_pos_of_pos hK)
    linarith only [mul_pos diff sum]
  refine ⟨x, y, mass*α, mass*β, lx, xm.trans my, yr,
    mul_pos positive ap, mul_pos positive bp, ?_, ?_, ?_⟩
  · rw [← mul_add, total, mul_one]
  · rw [mul_assoc mass α x, mul_assoc mass β y, ← mul_add, first]
    dsimp only [mass, m]
    field_simp
    ring
  · rw [mul_assoc mass α (x^2), mul_assoc mass β (y^2), ← mul_add, second]
    dsimp only [mass, v]
    ring

#print axioms Ramp.window
#print axioms Ramp.baseFormula
#print axioms Ramp.diagonalFormula
#print axioms Ramp.secantNonpos
#print axioms Ramp.reportNonpos
#print axioms Ramp.reportProduct
#print axioms Ramp.update
#print axioms Ramp.terminalHeight
#print axioms Ramp.finiteStep
#print axioms Ramp.twoInterior
#print axioms Ramp.intervalQuadrature
end Ramp
