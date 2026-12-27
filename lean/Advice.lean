import StopGuarantee

/-!
Finite stopping with a multiplicative interval for the initial gap.

The scalar lemma uses only the sum of squared reports. The Hilbert-space
theorem applies it to the uninterrupted constant-step path, and bounds every
hit. A stopping rule may therefore keep the first such point by taking zero
steps from that query on.
-/
noncomputable section
open Real Set
open scoped Gradient RealInnerProductSpace
namespace NormStop.Advice

variable {a z y B ρ : ℝ} {q : ℕ → ℝ} {n : ℕ}

def potential (z : ℝ) := if z ≤ 1 then z else 1 + log z

/-- The transition may cross one. The log bound is applied at the actual
next value y, retaining the strict inequality needed at the final step. -/
lemma increment (ha : 0 < a) (miss : z + a * max 1 z < y) :
    potential z + log (1+a) < potential y := by
  have pa : 0 < 1+a := by positivity
  by_cases hz : z ≤ 1
  · rw [max_eq_left hz, mul_one] at miss
    rw [potential, if_pos hz]
    by_cases hy : y ≤ 1
    · rw [potential, if_pos hy]
      linarith only [miss, log_le_sub_one_of_pos pa]
    · rw [potential, if_neg hy]
      have yp : 0 < y := by linarith only [hy]
      have ratio : (1+a)/y < 2-z := by
        apply (div_lt_iff yp).mpr
        linarith only [miss, mul_nonneg (sub_nonneg.mpr hz)
          (sub_nonneg.mpr (lt_of_not_ge hy).le)]
      have compare := log_le_sub_one_of_pos (div_pos pa yp)
      rw [log_div pa.ne' yp.ne'] at compare
      linarith only [compare, ratio]
  · have above := lt_of_not_ge hz
    have zp : 0 < z := by linarith only [above]
    rw [max_eq_right above.le] at miss
    have growth : (1+a)*z < y := by linarith only [miss]
    have hy : ¬ y ≤ 1 := by linarith only [above, miss, mul_pos ha zp]
    rw [potential, if_neg hz, potential, if_neg hy]
    have compare := log_lt_log (mul_pos pa zp) growth
    rw [log_mul pa.ne' zp.ne'] at compare
    linarith only [compare]

lemma ceiling (hr : 1 ≤ ρ) (bound : z ≤ ρ) :
    potential z ≤ 1+log ρ := by
  unfold potential
  split
  · next hz => linarith only [hz, log_nonneg hr]
  · next hz =>
      have zp : 0 < z := by linarith only [hz]
      exact add_le_add_left ((log_le_log_iff zp (zp.trans_le bound)).mpr bound) 1

/-- Here q is the sequence of report norms, and Q q i is the sum of the
squares strictly before i. No sign or regularity assumption on q is needed. -/
theorem hit (hb : 0 < B) (hr : 1 ≤ ρ) (ha : 0 < a)
    (cost : Q q n ≤ ρ*B) (threshold : 1+log ρ ≤ (n:ℝ)*log (1+a)) :
    ∃ i < n, (q i)^2 ≤ a * max B (Q q i) := by
  by_contra no
  push_neg at no
  have each (i : ℕ) (hi : i < n) :
      potential (Q q i / B) + log (1+a) < potential (Q q (i+1) / B) := by
    have scale : max 1 (Q q i / B) * B = max B (Q q i) := by
      rcases le_total (Q q i) B with h | h
      · rw [max_eq_left ((div_le_one hb).mpr h), max_eq_left h, one_mul]
      · rw [max_eq_right ((one_le_div hb).mpr h), max_eq_right h, div_mul_cancel₀ _ hb.ne']
    apply increment ha
    rw [Qstep]
    apply (lt_div_iff hb).mpr
    rw [add_mul, div_mul_cancel₀ _ hb.ne', mul_assoc a, scale]
    exact add_lt_add_left (no i hi) _
  have chain (k : ℕ) (hk : k ≤ n) :
      (k:ℝ)*log (1+a) ≤ potential (Q q k / B) := by
    induction k with
    | zero => simp [Q, potential]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_right (ih (Nat.le_of_succ_le hk)) _).trans (each k hk).le
  have hn : n ≠ 0 := by
    intro zero
    rw [zero, Nat.cast_zero, zero_mul] at threshold
    linarith only [threshold, log_nonneg hr]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have final := ceiling hr ((div_le_iff₀ hb).mpr cost)
  rw [Nat.cast_succ] at threshold
  linarith only [threshold, final, each k (Nat.lt_succ_self k), chain k (Nat.le_succ k)]

/-- A concrete threshold that attains the logarithmic condition with equality. -/
def coefficient (ρ : ℝ) (n : ℕ) := exp ((1+log ρ)/(n:ℝ)) - 1

lemma coefficient_spec (hr : 1 ≤ ρ) (hn : 0 < n) :
    0 < coefficient ρ n ∧ (n:ℝ)*log (1+coefficient ρ n) = 1+log ρ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have top : 0 < 1+log ρ := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hr)
  unfold coefficient
  constructor
  · exact sub_pos.mpr (one_lt_exp_iff.mpr (div_pos top hp))
  · rw [add_sub_cancel, log_exp, mul_div_cancel₀ _ hp.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {δ h D₀ : ℝ} {X Y : ℕ → E}

/-- Multiplicative advice for D = 2(f(X 0)-low). The stopping test uses only
the lower endpoint D₀, the error radius, and past and current report norms.
The parameter h satisfies (1+δ)h = 1. Only the first n updates are constrained. -/
theorem guarantee (diff : Differentiable ℝ f) (conv : ConvexOn ℝ univ f)
    (smooth : LipschitzWith 1 (∇ f)) {low : ℝ} (lb : ∀ x, low ≤ f x)
    (hd : 0 ≤ δ) (hu : δ < 1) (hp : 0 < h) (step : (1+δ)*h = 1)
    (positive : 0 < D₀) (lower : D₀ ≤ 2*(f (X 0)-low))
    (upper : 2*(f (X 0)-low) ≤ ρ*D₀)
    (ha : 0 < a) (threshold : 1+log ρ ≤ (n:ℝ)*log (1+a))
    (move : ∀ i < n, X (i+1) = X i - h • Y i)
    (err : ∀ i < n, ‖Y i - ∇ f (X i)‖ ≤ δ * ‖∇ f (X i)‖) :
    let base := (1+δ)^2*D₀
    (∃ i < n, ‖Y i‖^2 ≤ a * max base (Q (norms Y) i)) ∧
    (∀ i < n, ‖Y i‖^2 ≤ a * max base (Q (norms Y) i) →
      (h*(1-δ))^2*‖∇ f (X i)‖^2 ≤ a * (2*(f (X 0)-low))) := by
  intro base
  have model := ObjectiveBridge.model diff conv smooth
  have hr : 1 ≤ ρ := by
    apply le_of_mul_le_mul_right _ positive
    rw [one_mul]
    exact lower.trans upper
  have hb : 0 < base := by dsimp only [base]; positivity
  have scale : h^2*base = D₀ := by
    dsimp only [base]
    rw [← mul_assoc, ← mul_pow, mul_comm h, step, one_pow, one_mul]
  have energy (i : ℕ) (hi : i ≤ n) :
      h^2 * Q (norms Y) i ≤ 2*(f (X 0)-low) := by
    have drop := (segment model hd hu hp step move err 0 i (Nat.zero_le _) hi).1
    have empty : Q (norms Y) 0 = 0 := by simp [Q]
    rw [empty, sub_zero] at drop
    linarith only [drop, lb (X i)]
  have cost : Q (norms Y) n ≤ ρ*base := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_left_comm (h^2) ρ, scale]
    exact (energy n le_rfl).trans upper
  refine ⟨hit hb hr ha cost threshold, ?_⟩
  intro i hi quiet
  have paid : h^2 * max base (Q (norms Y) i) ≤ 2*(f (X 0)-low) := by
    rcases le_total base (Q (norms Y) i) with fi | fi
    · rw [max_eq_right fi]
      exact energy i hi.le
    · rw [max_eq_left fi, scale]
      exact lower
  have compare := (report (err i hi)).1
  have trueNorm : ((1-δ)*‖∇ f (X i)‖)^2 ≤ ‖Y i‖^2 := by
    nlinarith only [compare, mul_nonneg (sub_nonneg.mpr hu.le) (norm_nonneg (∇ f (X i)))]
  linarith only [mul_le_mul_of_nonneg_left (trueNorm.trans quiet) (sq_nonneg h),
    mul_le_mul_of_nonneg_left paid ha.le]

#print axioms NormStop.Advice.increment
#print axioms NormStop.Advice.hit
#print axioms NormStop.Advice.coefficient_spec
#print axioms NormStop.Advice.guarantee
end NormStop.Advice
