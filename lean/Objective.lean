import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace LC
set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def Q (x : E) : ℝ := ⟪x,x⟫
lemma q0 (x : E) : 0 ≤ Q x := real_inner_self_nonneg
def A (x g : E) (f : ℝ) := ⟪x,g⟫ - f
def W (b h : ℝ) (x g : E) (f : ℝ) := Q x - 2*(1-b)*h*A x g f
def G (b h : ℝ) (g : E) (f : ℝ) := f + h*b/2*Q g
structure Point (x g : E) (f : ℝ) : Prop where
  lo : Q g ≤ 2*f
  hi : Q g ≤ 2*A x g f
structure Params (b h : ℝ) : Prop where
  bp : 0 < b
  bu : b ≤ 1
  hp : 0 < h
  hu : h ≤ 1/4
variable {x g d u : E} {b h f r t : ℝ}
lemma expand (x y : E) (a : ℝ) :
    Q (x - a • y) = Q x - 2*a*⟪x,y⟫ + a^2*Q y := by
  simp only [Q, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y x]
  ring
lemma bounds (p : Params b h) (s : Point x g f) :
    0 ≤ f ∧ f ≤ G b h g f ∧ G b h g f ≤ 5/4*f ∧
    3/4*Q x ≤ W b h x g f ∧ W b h x g f ≤ Q x ∧ G b h g f ≤ W b h x g f := by
  obtain ⟨bp,bu,hp,hu⟩ := p
  obtain ⟨lo,hi⟩ := s
  have e := q0 (x - (1:ℝ) • g)
  rw [expand] at e
  unfold A at hi
  have hg := q0 g
  have l : 0 ≤ (1-b)*h := mul_nonneg (by linarith) hp.le
  have m : (1-b)*h ≤ 1/4 := by nlinarith
  have n : h*b ≤ 1/4 := by nlinarith
  have fg : G b h g f ≤ 5/4*f := by
    unfold G
    nlinarith [mul_le_mul_of_nonneg_right n hg]
  have wx : 3/4*Q x ≤ W b h x g f := by
    unfold W A
    nlinarith [mul_le_mul_of_nonneg_right m (show 0 ≤ ⟪x,g⟫ - f by linarith)]
  refine ⟨by linarith, ?_, fg, wx, ?_, by linarith⟩
  · unfold G
    exact le_add_of_nonneg_right (by positivity)
  · unfold W A
    nlinarith [mul_nonneg l (show 0 ≤ ⟪x,g⟫ - f by linarith)]

lemma energy (p : Params b h)
    (ip : Q (g-u) ≤ 2*(f-r-h*⟪u,d⟫)) (t : ℝ) (ht : 0 ≤ t) :
    h*⟪g,d⟫ + 2*h*b*t*(A x g f - A (x-h • d) u r) -
      h^2*Q (d-b • g+(2*b*t) • x) ≤ G b h g f - G b h u r := by
  obtain ⟨bp,bu,hp,hu⟩ := p
  let w := d-b • g+(2*b*t) • x
  have y := q0 (g-u - (2*h) • w)
  rw [expand] at y
  have c : 0 ≤ 1/4-h*b/2 := by nlinarith
  have z := mul_nonneg c (q0 (g-u))
  have i := mul_le_mul_of_nonneg_left ip (show 0 ≤ 1/2+h*b*t by positivity)
  change _ - h^2*Q w ≤ _
  rw [show ⟪g-u,w⟫ = ⟪g,d⟫-⟪u,d⟫-b*(Q g-⟪g,u⟫)+2*b*t*(⟪x,g⟫-⟪x,u⟫) by
    simp only [w,Q,inner_sub_left,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_comm u g,real_inner_comm g x,real_inner_comm u x]; ring] at y
  have extra := mul_nonneg (show 0 ≤ h*b*t by positivity) (q0 (g-u))
  simp only [A,G,Q,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_comm u g,real_inner_comm d u] at y z i extra ⊢
  linarith only [i,y,z,extra]

lemma step (p : Params b h) (s : Point x g f)
    (ip : Q (g-u) ≤ 2*(f-r-h*⟪u,d⟫))
    (err : Q (d-g) ≤ (1-b^2)*Q g)
    (ht : 0 ≤ t) (tu : t ≤ 1) (eq : t*W b h x g f = G b h g f) :
    b*t*(W b h (x-h • d) u r - W b h x g f) ≤
      (1-b)*(G b h g f - G b h u r) := by
  have en := energy (x:=x) p ip t ht
  obtain ⟨bp,bu,hp,hu⟩ := p
  let J := ⟪x,g⟫-t*Q x
  have j : Q g/4 ≤ J := by
    have c : 0 ≤ 1-2*(1-b)*h*t := by
      have l : (1-b)*h ≤ 1/4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right l ht]
    have l : 0 ≤ 1/4-(1-b)*h*t-h*b/2 := by
      nlinarith [mul_le_mul_of_nonneg_left tu (show 0 ≤ (1-b)*h by nlinarith)]
    have a := mul_le_mul_of_nonneg_left s.hi c
    have m := mul_nonneg l (q0 g)
    unfold W G at eq
    unfold A at eq a
    dsimp only [J]
    linarith only [a,m,eq]
  let w := d-b • g+(2*b*t) • x
  have ww : Q w = Q d+b^2*Q g-2*b*⟪g,d⟫+4*b*t*⟪x,d⟫-4*b^2*t*J := by
    simp only [w,J,Q,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm d g,
      real_inner_comm d x,real_inner_comm g x]
    ring
  have dd : Q d ≤ 2*Q w+2*b^2*Q g := by
    have y := q0 (d-(2:ℝ) • w)
    rw [expand, show ⟪d,w⟫ = Q d-b*⟪g,d⟫+2*b*t*⟪x,d⟫ by
      simp only [w,Q,inner_add_right,inner_sub_right,real_inner_smul_right,
        real_inner_comm d g,real_inner_comm d x]] at y
    have jj : 0 ≤ J := le_trans (div_nonneg (q0 g) (by norm_num)) j
    linarith only [ww,y,show 0 ≤ b^2*t*J by positivity]
  have cw : 0 ≤ 1/2-(1-b)*h-2*b*t*h := by
    nlinarith [mul_le_mul_of_nonneg_left tu (show 0 ≤ b*h by positivity)]
  have cg : h*b*Q g ≤ J := by
    apply le_trans _ j
    linarith only [mul_le_mul_of_nonneg_right (show h*b ≤ 1/4 by nlinarith only [bu,hp,hu]) (q0 g)]
  have er : Q d+b^2*Q g ≤ 2*⟪g,d⟫ := by
    simp only [Q,inner_sub_left,inner_sub_right,real_inner_comm d g] at err ⊢
    linarith
  change _ - h^2*Q w ≤ _ at en
  unfold W
  rw [expand]
  have nb : 0 ≤ 1-b := by linarith
  linarith only [mul_le_mul_of_nonneg_left en nb, mul_le_mul_of_nonneg_left er hp.le,
    mul_le_mul_of_nonneg_left dd (show 0 ≤ b*t*h^2 by positivity),
    mul_nonneg (mul_nonneg hp.le cw) (q0 w),
    mul_le_mul_of_nonneg_left cg (show 0 ≤ h*b^2*t by positivity),
    congrArg (fun z : ℝ => h*z) ww]

lemma descent (p : Params b h)
    (ip : Q (g-u) ≤ 2*(f-r-h*⟪u,d⟫))
    (err : Q (d-g) ≤ (1-b^2)*Q g) :
    h*b^2/4*Q g ≤ G b h g f - G b h u r := by
  have en := energy (x:=g) p ip 0 le_rfl
  simp only [mul_zero, zero_mul, add_zero, zero_smul] at en
  rw [expand, real_inner_comm g d] at en
  obtain ⟨bp,bu,hp,hu⟩ := p
  have er : Q d+b^2*Q g ≤ 2*⟪d,g⟫ := by
    simp only [Q,inner_sub_left,inner_sub_right,real_inner_comm g d] at err ⊢
    linarith
  have gd : 0 ≤ ⟪d,g⟫ := by nlinarith [q0 d,mul_nonneg (sq_nonneg b) (q0 g)]
  have a : Q d-2*b*⟪d,g⟫+b^2*Q g ≤ 2*⟪d,g⟫ := by nlinarith
  have l : b^2*Q g/4 ≤ ⟪d,g⟫-h*(Q d-2*b*⟪d,g⟫+b^2*Q g) := by
    nlinarith [mul_le_mul_of_nonneg_left a hp.le,q0 d]
  rw [real_inner_comm d g] at en
  linarith only [en,mul_le_mul_of_nonneg_left l hp.le]

lemma tangent {a y k : ℝ} (ha : 0 < a) (hy : 0 < y) (hk : 0 ≤ k) :
    (a+k*(a-y))*y^k ≤ a*a^k := by
  have l := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy ha)) hk
  rw [log_div hy.ne' ha.ne'] at l
  have e := add_one_le_exp ((log a-log y)*k)
  rw [sub_mul, exp_sub, ← rpow_def_of_pos ha, ← rpow_def_of_pos hy] at e
  apply (le_div_iff₀ (rpow_pos_of_pos hy k)).mp
  rw [mul_div_assoc]
  have i := mul_le_mul_of_nonneg_left e ha.le
  have j := mul_le_mul_of_nonneg_left l ha.le
  rw [show a*((y/a-1)*k) = (y-a)*k by field_simp] at j
  linarith

lemma advance {a y M N c k : ℝ} (ha : 0 < a) (hy : 0 < y) (hk : 1 ≤ k)
    (hm : 0 ≤ M) (dy : y ≤ a)
    (ih : N*a^k ≤ M) (dec : c*a^k*a ≤ M*(a-y)) :
    (N+c)*y^k ≤ M := by
  have ap := rpow_pos_of_pos ha k
  have yp := rpow_pos_of_pos hy k
  have l : (a+(a-y))*y^k ≤ a*a^k :=
    (mul_le_mul_of_nonneg_right (by nlinarith : a+(a-y) ≤ a+k*(a-y)) yp.le).trans
      (tangent ha hy (by linarith))
  apply le_of_mul_le_mul_right _ (mul_pos ap ha)
  linarith only [mul_le_mul_of_nonneg_right ih (mul_pos yp ha).le,
    mul_le_mul_of_nonneg_right dec yp.le, mul_le_mul_of_nonneg_left l hm]

lemma bridge (s : Point x g f) (p : Params b h) :
    (G b h g f)^2 ≤ W b h x g f*Q g := by
  have hn := q0 g
  have sg : Q g ≤ ⟪x,g⟫ := by
    have l := s.lo
    have u := s.hi
    unfold A at u
    linarith
  have ap : 0 ≤ A x g f := by linarith [s.hi]
  have gp : 0 ≤ G b h g f := (bounds p s).1.trans (bounds p s).2.1
  have sub : 2*(1-b)*h*A x g f ≤ ⟪x,g⟫-G b h g f := by
    have hb : 0 ≤ h*b := mul_nonneg p.hp.le p.bp.le
    have c : 2*(1-b)*h + h*b ≤ 1 := by nlinarith [p.hu]
    have y := mul_le_mul_of_nonneg_right c ap
    have z := mul_le_mul_of_nonneg_left s.hi hb
    unfold G
    unfold A at y z ⊢
    linarith
  have sq : ⟪x,g⟫^2 ≤ Q x * Q g := by
    rw [Q,Q,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq, ← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm x g).trans (le_abs_self _))
  have lhs : 0 ≤ 2*(1-b)*h*A x g f :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.bu)) p.hp.le) ap
  have cost := mul_le_mul sub (show Q g ≤ ⟪x,g⟫+G b h g f by linarith)
    hn (lhs.trans sub)
  unfold W
  linarith only [sq,cost]

lemma propagate {a y V U k : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hv : 0 ≤ V) (hk : 0 ≤ k) (hp : 0 < b) (bk : b*k = 1-b)
    (eq : t*V = a) (st : b*t*(U-V) ≤ (1-b)*(a-y)) :
    U*y^k ≤ V*a^k := by
  have l : a*U ≤ V*(a+k*(a-y)) := by
    apply le_of_mul_le_mul_left _ hp
    have e := mul_le_mul_of_nonneg_left st hv
    rw [← bk] at e
    linarith only [e, congrArg (fun z : ℝ => b*z*(U-V)) eq]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right l (rpow_pos_of_pos hy k).le,
    mul_le_mul_of_nonneg_left (tangent ha hy hk) hv]

lemma rateStep {a y V M k q : ℝ} (ha : 0 < a) (hv : 0 ≤ V)
    (pot : V*a^k ≤ M) (cs : a^2 ≤ V*q)
    (dec : h*b^2/4*q ≤ a-y) (dy : y ≤ a) (hp : 0 < h) :
    h*b^2/4*a^(1+k)*a ≤ M*(a-y) := by
  rw [rpow_add ha,rpow_one]
  have ak := (rpow_pos_of_pos ha k).le
  linarith only [mul_le_mul_of_nonneg_right pot (sub_nonneg.mpr dy),
    mul_le_mul_of_nonneg_left cs (show 0 ≤ h*b^2*a^k by positivity),
    mul_le_mul_of_nonneg_left dec (mul_nonneg hv ak)]

theorem estimate (p : Params b h) (X R D : ℕ → E) (F : ℕ → ℝ)
    (n : ℕ) (pt : ∀ i, Point (X i) (R i) (F i))
    (move : ∀ i < n, X (i+1) = X i - h • D i)
    (ip : ∀ i < n, Q (R i-R (i+1)) ≤ 2*(F i-F (i+1)-h*⟪R (i+1),D i⟫))
    (err : ∀ i < n, Q (D i-R i) ≤ (1-b^2)*Q (R i)) :
    F n ≤ Q (X 0) / (1+n*(h*b^2/4))^b := by
  let k := (1-b)/b
  let a := fun i => G b h (R i) (F i)
  let V := fun i => W b h (X i) (R i) (F i)
  let M := Q (X 0)^(1+k)
  have bp := p.bp
  have hp := p.hp
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr p.bu) bp.le
  have bk : b*k = 1-b := by dsimp [k]; field_simp
  have m0 : 0 ≤ M := rpow_nonneg (q0 _) _
  have inv : ∀ i : ℕ, i ≤ n → 0 < a i → V i*(a i)^k ≤ M ∧
      (1+i*(h*b^2/4))*(a i)^(1+k) ≤ M := by
    intro i
    induction i with
    | zero =>
      intro _ ha
      obtain ⟨_,_,_,_,vw,av⟩ := bounds p (pt 0)
      have ad : a 0 ≤ Q (X 0) := av.trans vw
      constructor
      · dsimp only [M]
        rw [rpow_add (ha.trans_le ad),rpow_one]
        exact mul_le_mul vw (rpow_le_rpow ha.le ad hk) (rpow_pos_of_pos ha k).le (q0 _)
      · simp only [Nat.cast_zero,zero_mul,add_zero,one_mul]
        exact rpow_le_rpow ha.le ad (by positivity)
    | succ i ih =>
      intro hi hy
      have hin : i < n := hi
      have dec : h*b^2/4*Q (R i) ≤ a i-a (i+1) := descent p (ip i hin) (err i hin)
      have dy : a (i+1) ≤ a i := by
        have z := q0 (R i)
        exact sub_nonneg.mp (le_trans (by positivity) dec)
      have ha := hy.trans_le dy
      obtain ⟨pot,rate⟩ := ih (Nat.le_of_succ_le hi) ha
      have av : a i ≤ V i := (bounds p (pt i)).2.2.2.2.2
      have hv := ha.trans_le av
      constructor
      · have eq := div_mul_cancel₀ (a i) hv.ne'
        have st := step p (pt i) (ip i hin) (err i hin) (div_pos ha hv).le
          ((div_le_one₀ hv).mpr av) eq
        rw [← move i hin] at st
        exact (propagate ha hy hv.le hk bp bk eq st).trans pot
      · rw [Nat.cast_succ,add_mul (i:ℝ) 1,one_mul,← add_assoc]
        exact advance ha hy (by linarith : 1 ≤ 1+k) m0 dy rate
          (rateStep ha hv.le pot (bridge (pt i) p) dec dy hp)
  have dn : 0 < 1+(n:ℝ)*(h*b^2/4) := by positivity
  have fn : F n ≤ a n := (bounds p (pt n)).2.1
  have qx := q0 (X 0)
  by_cases ha : 0 < a n
  · have e := rpow_le_rpow (mul_pos dn (rpow_pos_of_pos ha (1+k))).le (inv n le_rfl ha).2 bp.le
    dsimp only [M] at e
    rw [mul_rpow dn.le (rpow_pos_of_pos ha _).le, ← rpow_mul ha.le, ← rpow_mul qx,
      show (1+k)*b = 1 by linarith, rpow_one,rpow_one] at e
    apply fn.trans
    rw [le_div_iff₀ (rpow_pos_of_pos dn b),mul_comm]
    exact e
  exact (fn.trans (le_of_not_gt ha)).trans (div_nonneg qx (rpow_pos_of_pos dn b).le)

#print axioms LC.step
#print axioms LC.estimate
end LC

namespace LC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Model (f : E → ℝ) (g : E → E) : Prop where
  lower : ∀ x y, f x + ⟪g x,y-x⟫ ≤ f y
  upper : ∀ x y, f y ≤ f x + ⟪g x,y-x⟫ + Q (y-x)/2

variable {f : E → ℝ} {g : E → E}
lemma interp (m : Model f g) (x y : E) :
    f y + ⟪g y,x-y⟫ + Q (g x-g y)/2 ≤ f x := by
  have l := m.lower y (x-(g x-g y))
  have u := m.upper x (x-(g x-g y))
  simp only [Q,inner_sub_left,inner_sub_right] at l u ⊢
  linarith
#print axioms LC.interp
end LC
