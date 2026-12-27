import Window

/-!
Scalar reductions in the finite window rule. Means and comparisons
from the trajectory are supplied explicitly. The proof uses a finite sum.
-/
noncomputable section
namespace EdgeStop.Window
set_option maxHeartbeats 1200000
variable {K : ℕ} {R C D W N ξ κ v q Q T d₀ ρ b : ℝ}

def geom (R : ℝ) (K : ℕ) := ∑ i ∈ Finset.range K, (R⁻¹)^i

lemma geom_eq (R : ℝ) (K : ℕ) :
    (1-R⁻¹)*geom R K = 1-(R⁻¹)^K := by
  induction K with
  | zero => simp [geom]
  | succ n ih =>
    unfold geom at ih ⊢
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih]

lemma backward {u : ℕ → ℝ} (hr : 1 < R)
    (step : ∀ i, i+1 < K → R*u (i+1) ≤ u i) :
    (∑ i ∈ Finset.range K, u i) ≤ geom R K*u 0 := by
  have pos : 0 < R := by linarith
  have bound (i : ℕ) (hi : i < K) : u i ≤ (R⁻¹)^i * u 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (le_inv_mul_iff₀ pos).mpr ((step i hi).trans (ih (by omega)))
  rw [geom,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => bound i (Finset.mem_range.mp hi))

/-- u is the list of block means, last block first. -/
theorem block_hit {u : ℕ → ℝ} (hr : 1 < R) (hK : 2 ≤ K)
    (nonneg : ∀ i < K, 0 ≤ u i) (hc : 0 ≤ C)
    (ratio : (K:ℝ)*u 0 ≤ C*(∑ i ∈ Finset.range K, u i))
    (cut : C * geom R K < (K:ℝ)) :
    ∃ i, i+1 < K ∧ u i ≤ R*u (i+1) := by
  by_contra h
  push_neg at h
  have r : 0 < u 0 := lt_of_le_of_lt
    (mul_nonneg (by linarith : 0 ≤ R) (nonneg (0+1) (by omega))) (h 0 (by omega))
  have b := backward (u:=u) (K:=K) hr (fun i hi => (h i hi).le)
  linarith only [ratio,mul_le_mul_of_nonneg_left b hc,mul_lt_mul_of_pos_right cut r]

theorem advice_bound (hr : 0 < R) (hn : 0 < N) (hk : 0 < ξ) (hp : 0 < ρ)
    (ht : 0 ≤ T) (defT : T = R*W/N / (ξ+R/ρ))
    (advice : D ≤ ρ*d₀) (sumBound : N*T*d₀+ξ*N*q ≤ W*D)
    (hit : Q ≤ R*q) : Q ≤ T*D := by
  have iden : (ξ+R/ρ)*N*T = R*W := by
    rw [defT]
    field_simp
    ring
  have scale : R/ρ * N*T*D ≤ R*N*T*d₀ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left advice (by positivity : 0 ≤ R*N*T)]
  apply le_trans hit
  apply le_of_mul_le_mul_left _ (mul_pos hk hn)
  linarith only [scale,congrArg (fun z => z*D) iden,
    mul_le_mul_of_nonneg_left sumBound hr.le]

theorem blind_bound (hr : 0 < R) (hn : 0 < N) (hv : 0 < v) (hk : 0 < b+κ)
    (defT : T = R*W/N * (v/(b+κ))) (sumBound : (b+κ)*(N*q/v) ≤ W*D)
    (hit : Q ≤ R*q) : Q ≤ T*D := by
  apply le_trans hit
  rw [defT]
  have eq : R*W/N * (v/(b+κ))*D = R*(v/(b+κ)/N*(W*D)) := by ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have h := mul_le_mul_of_nonneg_left sumBound (by positivity : 0 ≤ v/(b+κ)/N)
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

#print axioms EdgeStop.Window.geom_eq
#print axioms EdgeStop.Window.backward
#print axioms EdgeStop.Window.block_hit
#print axioms EdgeStop.Window.advice_bound
#print axioms EdgeStop.Window.blind_bound
end EdgeStop.Window
