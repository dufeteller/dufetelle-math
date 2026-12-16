import Foundations.Analysis.LpOperatorFamily
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-! Factorial response bounds and inversion for square-causal kernels. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ}

local notation "ν" => Measure.restrict (volume : Measure ℝ) (Ioc (0 : ℝ) T)
local notation "H∞" => Lp E ∞ ν

omit [NormedSpace ℝ E] in
private theorem ae_norm_le_lpTop (u : H∞) : ∀ᵐ t ∂ν, ‖u t‖ ≤ ‖u‖ := by
  have h := enorm_ae_le_eLpNormEssSup u ν
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u), ← Lp.enorm_def] at h
  exact h.mono fun _ hx => enorm_le_iff_norm_le.mp hx

/-- A squared causal integral bound iterates with a factorial in the
denominator on the original essential-supremum space. -/
theorem ae_square_causalOperator_pow_le
    (K : H∞ →L[ℝ] H∞) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ u : H∞, ∀ᵐ t ∂ν, ‖K u t‖^2 ≤ C * ∫ s in Ioc (0 : ℝ) t, ‖u s‖^2)
    (u : H∞) (n : ℕ) :
    ∀ᵐ t ∂ν, ‖(K^n) u t‖^2 ≤ C^n * t^n / (n.factorial : ℝ) * ‖u‖^2 := by
  induction n with
  | zero =>
    simpa [ContinuousLinearMap.one_def] using (ae_norm_le_lpTop u).mono
      (fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
  | succ n ih =>
    let v := (K^n) u
    filter_upwards [hK v, ae_restrict_mem measurableSet_Ioc] with t ht hTt
    have hμ : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) t) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right hTt.2) le_rfl
    have hMeas : AEStronglyMeasurable (fun s => ‖v s‖^2)
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) t)) :=
      ((Lp.aestronglyMeasurable v).mono_measure hμ).norm.pow 2
    have hIv : IntegrableOn (fun s => ‖v s‖^2) (Ioc (0 : ℝ) t) volume := by
      apply Integrable.of_bound hMeas (‖v‖^2)
      filter_upwards [(ae_mono hμ) (ae_norm_le_lpTop v)] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hs 2
    let A := C^n/(n.factorial : ℝ)*‖u‖^2
    have hIp : IntegrableOn (fun s : ℝ => A*s^n) (Ioc (0 : ℝ) t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hTt.1.le).mp
        ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _))
    have hInt := integral_mono_ae hIv hIp (show ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) t),
      ‖v s‖^2 ≤ A*s^n from by
        filter_upwards [(ae_mono hμ) ih] with s hs
        exact hs.trans_eq (by dsimp only [v,A]; ring))
    have hp :
        (∫ s in Ioc (0 : ℝ) t, A*s^n) = A*(t^(n+1)/(n+1)) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hTt.1.le, integral_pow]
      simp
    rw [hp] at hInt
    change ‖(K^(n+1)) u t‖^2 ≤ _
    rw [pow_succ' K n, mul_apply_eq_comp]
    refine (ht.trans (mul_le_mul_of_nonneg_left hInt hC)).trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    dsimp only [A]
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    have hnF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hn,hnF]
    ring

theorem norm_square_causalOperator_pow_le
    (K : H∞ →L[ℝ] H∞) {C : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hK : ∀ u : H∞, ∀ᵐ t ∂ν, ‖K u t‖^2 ≤ C * ∫ s in Ioc (0 : ℝ) t, ‖u s‖^2)
    (n : ℕ) :
    ‖K^n‖ ≤ Real.sqrt ((C*T)^n/(n.factorial : ℝ)) := by
  let B := (C*T)^n/(n.factorial : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B)
  intro u
  have hPt : ∀ᵐ t ∂ν, ‖(K^n) u t‖ ≤ Real.sqrt B * ‖u‖ := by
    filter_upwards [ae_square_causalOperator_pow_le K hC hK u n, ae_restrict_mem measurableSet_Ioc]
      with t ht htT
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have h' : ‖(K^n) u t‖^2 ≤ (Real.sqrt B * ‖u‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hB]
      refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [show B = C^n*T^n/(n.factorial : ℝ) by simp [B,mul_pow]]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htT.1.le htT.2 n) (pow_nonneg hC _))
        (by positivity)
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using h')
  simpa using Lp.norm_le_of_ae_bound (by positivity : 0 ≤ Real.sqrt B * ‖u‖) hPt

/-- The causal response is invertible after adding the identity,
even if the full-interval response has norm greater than one. -/
theorem isInvertible_one_add_of_square_causalOperator [CompleteSpace E]
    (K : H∞ →L[ℝ] H∞) {C : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hK : ∀ u : H∞, ∀ᵐ t ∂ν, ‖K u t‖^2 ≤ C * ∫ s in Ioc (0 : ℝ) t, ‖u s‖^2) :
    (1+K).IsInvertible := by
  let Q := -K
  have hQ (u : H∞) : ∀ᵐ t ∂ν, ‖Q u t‖^2 ≤ C * ∫ s in Ioc (0 : ℝ) t, ‖u s‖^2 := by
    filter_upwards [hK u,Lp.coeFn_neg (K u)] with t ht hNeg
    change ‖(-K u) t‖^2 ≤ _
    rwa [hNeg, Pi.neg_apply, norm_neg]
  have hLim := (Real.summable_pow_div_factorial (C*T)).tendsto_atTop_zero
  obtain ⟨n,hn⟩ := (hLim.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  have hSmall : ‖Q^n‖ < 1 := (norm_square_causalOperator_pow_le Q hC hT hQ n).trans_lt
    ((Real.sqrt_lt' zero_lt_one).mpr (by simpa using hn))
  let G := ∑ i ∈ Finset.range n, Q^i
  have he : (1-Q)*G = 1-Q^n := mul_neg_geom_sum Q n
  have hcomm : Commute (1-Q) G := he.trans (geom_sum_mul_neg Q n).symm
  have hUnit : IsUnit ((1-Q)*G) := he.symm ▸ (Units.oneSub (Q^n) hSmall).isUnit
  have hj := ((hcomm.isUnit_mul_iff.mp hUnit).1 : IsUnit (1-Q))
  have hBij := ContinuousLinearMap.isUnit_iff_bijective.mp hj
  have hInv : (1-Q).IsInvertible := ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2),rfl⟩
  simpa only [Q,sub_neg_eq_add] using hInv

/-- The square-root estimate for a causal perturbation gives a bounded
inverse on every finite horizon, in the original essential-supremum
norm. -/
theorem isInvertible_one_add_of_sqrt_causalOperator [CompleteSpace E]
    (K : H∞ →L[ℝ] H∞) {C : ℝ} (hT : 0 ≤ T)
    (hK : ∀ u : H∞, ∀ᵐ t ∂ν, ‖K u t‖ ≤ C * Real.sqrt (∫ s in Ioc (0 : ℝ) t, ‖u s‖^2)) :
    (1+K).IsInvertible := by
  refine isInvertible_one_add_of_square_causalOperator K (sq_nonneg C) hT fun u => ?_
  filter_upwards [hK u] with t ht
  have he := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at he

end DufetelleMath.Analysis
