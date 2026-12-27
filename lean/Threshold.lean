import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Finite stopping for a sequence of nonnegative report norms. The only
assumption on the trajectory is the stated displacement inequality.
-/
noncomputable section
open Finset Real
namespace NormStop
set_option maxHeartbeats 1800000

def Q (q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, (q i)^2
def L (q : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, q i

variable {q : ℕ → ℝ} {a c t u v : ℝ} {m k : ℕ}

lemma Q0 (q : ℕ → ℝ) (n : ℕ) : 0 ≤ Q q n :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma L0 (pos : ∀ i, 0 ≤ q i) (n : ℕ) : 0 ≤ L q n := sum_nonneg fun i _ => pos i

lemma Qstep (q : ℕ → ℝ) (i : ℕ) : Q q (i+1) = Q q i + (q i)^2 := sum_range_succ _ _
lemma Lstep (q : ℕ → ℝ) (i : ℕ) : L q (i+1) = L q i + q i := sum_range_succ _ _

lemma pilot (pos : ∀ i, 0 ≤ q i) (hm : 0 < m) :
    ∃ j < m, q j * L q m ≤ Q q m ∧ (m:ℝ)*(q j)^2 ≤ Q q m := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (range m) q ⟨0,mem_range.mpr hm⟩
  refine ⟨j,mem_range.mp hj,?_,?_⟩
  · simp only [L,Q,Finset.mul_sum]
    exact sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmin i hi) (pos i)
  · have h : ∑ _i ∈ range m, (q j)^2 ≤ Q q m := by
      apply sum_le_sum
      intro i hi
      nlinarith only [pos j, hmin i hi]
    simpa using h

lemma charge (ha : 0 < a) (hc : 0 < c) (ec : c^2 = 1+a)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (miss : a*u < t^2) :
    √a*t ≤ (c+1)*(√(u+t^2)-√u) := by
  have tp : 0 < t := by nlinarith [mul_nonneg ha.le hu]
  have v0 : 0 < u+t^2 := by positivity
  have x : √a*√u ≤ t := by
    have h : (√a*√u)^2 < t^2 := by rw [mul_pow, sq_sqrt ha.le, sq_sqrt hu]; exact miss
    nlinarith only [h, ht, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg u)]
  have y : √a*√(u+t^2) ≤ c*t := by
    have h : (√a*√(u+t^2))^2 < (c*t)^2 := by
      rw [mul_pow, sq_sqrt ha.le, sq_sqrt v0.le, mul_pow, ec]
      linarith
    nlinarith only [h, mul_pos hc tp, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg (u+t^2))]
  have s : 0 < √(u+t^2)+√u := by positivity
  apply le_of_mul_le_mul_right _ s
  calc
    _ = (√a*√(u+t^2) + √a*√u)*t := by ring
    _ ≤ (c*t+t)*t := mul_le_mul_of_nonneg_right (add_le_add y x) ht
    _ = (c+1)*(√(u+t^2)-√u)*(√(u+t^2)+√u) := by
      rw [mul_assoc, mul_comm (√(u+t^2)-√u), ← sq_sub_sq, sq_sqrt v0.le, sq_sqrt hu]
      ring

lemma growth (pos : ∀ i, 0 ≤ q i) (ha : 0 < a) (hc : 0 < c) (ec : c^2 = 1+a)
    (miss : ∀ i, m ≤ i → i < m+k → a*Q q i < (q i)^2) :
    √a*(L q (m+k)-L q m) ≤ (c+1)*(√(Q q (m+k))-√(Q q m)) ∧
    (c^k)^2 * Q q m ≤ Q q (m+k) ∧ (0 < k → (c^k)^2 * Q q m < Q q (m+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨s,g,_⟩ := ih (fun i hi hj => miss i hi (by omega))
    have hk := miss (m+k) (by omega) (by omega)
    have cost := charge ha hc ec (pos (m+k)) (Q0 q (m+k)) hk
    have gain : (c^(k+1))^2 * Q q m < Q q (m+k+1) := by
      rw [Qstep, pow_succ c k, mul_pow, ec]
      linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 1+a by positivity),hk]
    refine ⟨?_,gain.le,fun _ => gain⟩
    rw [← Nat.add_assoc, Qstep, Lstep]
    linarith only [s,cost]

lemma end_test {p : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hm : 0 ≤ v) (hu : 0 ≤ u)
    (limit : 2*(c+1) ≤ p*(c^k-1))
    (gain : (c^k)^2*v^2 < u^2)
    (length : p*(u^2-v^2) ≤ 2*(v^2+(c+1)*v*u)) : False := by
  have l : c^k*v < u := by
    rw [← mul_pow] at gain
    nlinarith only [gain, hu, show 0 ≤ c^k*v by positivity]
  have f : 2*(c+1)*v < p*(u-v) := by
    linarith only [mul_lt_mul_of_pos_left l hp,mul_le_mul_of_nonneg_right limit hm]
  have vp : 0 < u+v := by
    have w : 0 ≤ c^k*v := by positivity
    linarith
  linarith only [length, mul_lt_mul_of_pos_right f vp, mul_nonneg hc.le (sq_nonneg v)]

theorem hit {p : ℝ} (hp : 0 < p) (pos : ∀ i, 0 ≤ q i)
    (hm : 0 < m) (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) (ec : c^2 = 1+a)
    (warm : 1 ≤ (m:ℝ)*a) (limit : 2*(c+1) ≤ p*(c^k-1))
    (length : ∀ j < m, p*(Q q (m+k)-Q q j) ≤ 2*q j*(L q (m+k)-L q j)) :
    ∃ i, m ≤ i ∧ i < m+k ∧ (q i)^2 ≤ a * Q q i := by
  by_contra bad
  push_neg at bad
  obtain ⟨j,hj,pre,atj⟩ := pilot pos hm
  obtain ⟨cost,_,gain⟩ := growth pos ha hc ec bad
  have g := gain hk
  have qjm : Q q j ≤ Q q m := sum_le_sum_of_subset_of_nonneg
    (range_mono hj.le) (by intros; exact sq_nonneg _)
  have qa : q j ≤ √a*√(Q q m) := by
    have l : (q j)^2 ≤ (√a*√(Q q m))^2 := by
      rw [mul_pow,sq_sqrt ha.le,sq_sqrt (Q0 q m)]
      linarith only [mul_le_mul_of_nonneg_right warm (sq_nonneg (q j)),
        mul_le_mul_of_nonneg_left atj ha.le]
    nlinarith only [l,pos j,mul_nonneg (sqrt_nonneg a) (sqrt_nonneg (Q q m))]
  have ln : 0 ≤ L q (m+k)-L q m := sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_right m k)) (fun i _ _ => pos i))
  apply end_test hp hc (sqrt_nonneg (Q q m)) (sqrt_nonneg (Q q (m+k))) limit
  · rw [sq_sqrt (Q0 q m),sq_sqrt (Q0 q (m+k))]
    exact g
  · rw [sq_sqrt (Q0 q m),sq_sqrt (Q0 q (m+k))]
    have cm := mul_le_mul_of_nonneg_left cost (sqrt_nonneg (Q q m))
    have sc : 0 ≤ (c+1) * (√(Q q m))^2 := by positivity
    linarith only [length j hj, mul_le_mul_of_nonneg_left qjm hp.le, pre,cm,sc,
      mul_le_mul_of_nonneg_right qa ln,mul_nonneg (pos j) (L0 pos j)]

#print axioms NormStop.charge
#print axioms NormStop.growth
#print axioms NormStop.hit
end NormStop
