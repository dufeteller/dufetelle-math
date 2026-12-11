import Foundations.Analysis.TimePrimitiveLp
import Foundations.Analysis.LpOperatorFamily
import Foundations.Analysis.LinearContinuation
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Time-dependent linear forms acting on a common zero-trace Bochner graph. -/

open MeasureTheory
open scoped NNReal

namespace DufetelleMath.Analysis

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The fixed-form operator on the zero-trace graph is the sum of the time
derivative and the pointwise Bochner lift of the spatial form. -/
noncomputable def timeEnergyOperator (J : H →L[ℝ] V) (a : ℝ) (A : H →L[ℝ] V) :
    zeroTraceTimeGraph (μ := μ) J a →L[ℝ] Lp V 2 μ :=
  ((A.compLpL 2 μ).comp (ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp V 2 μ)) +
    ContinuousLinearMap.snd ℝ _ _).comp (zeroTraceTimeGraph (μ := μ) J a).subtypeL

/-- A bounded continuous path of spatial forms acts by pointwise evaluation
on the value field and adds the derivative coordinate. -/
noncomputable def timeEnergyOperatorPath (J : H →L[ℝ] V) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V)) :
    zeroTraceTimeGraph (μ := μ) J a →L[ℝ] Lp V 2 μ :=
  let M : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  (M.comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.snd ℝ _ _).comp
    (zeroTraceTimeGraph (μ := μ) J a).subtypeL

/-- The uniform norm of a difference of spatial form paths bounds the
operator norm difference of the corresponding time-energy operators. -/
theorem norm_timeEnergyOperatorPath_sub_le (J : H →L[ℝ] V) (a : ℝ)
    (A B : BoundedContinuousFunction ℝ (H →L[ℝ] V)) :
    ‖timeEnergyOperatorPath (μ := μ) J a A - timeEnergyOperatorPath (μ := μ) J a B‖ ≤ ‖A - B‖ := by
  let I := (zeroTraceTimeGraph (μ := μ) J a).subtypeL
  let P := ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp V 2 μ)
  let MA : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  let MB : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily B B.continuous.aestronglyMeasurable ‖B‖₊
    (ae_of_all _ B.norm_coe_le_norm)
  have normP : ‖P.comp I‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    change ‖g.val.1‖ ≤ 1 * ‖g‖
    rw [one_mul]
    exact le_max_left ‖g.val.1‖ ‖g.val.2‖
  have normDiff : ‖MA - MB‖ ≤ ‖A - B‖ :=
    norm_lpOperatorFamily_sub_le A B A.continuous.aestronglyMeasurable
      B.continuous.aestronglyMeasurable ‖A‖₊ ‖B‖₊ ‖A - B‖₊
      (ae_of_all _ A.norm_coe_le_norm) (ae_of_all _ B.norm_coe_le_norm)
      (ae_of_all _ (fun t => (A - B).norm_coe_le_norm t))
  have eq : timeEnergyOperatorPath (μ := μ) J a A - timeEnergyOperatorPath (μ := μ) J a B =
      (MA - MB).comp (P.comp I) := by
    ext1 g
    change (MA (P (I g)) + (I g).2) - (MB (P (I g)) + (I g).2) = MA (P (I g)) - MB (P (I g))
    abel
  rw [eq]
  calc
    _ ≤ ‖MA - MB‖ * ‖P.comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖MA - MB‖ * 1 := mul_le_mul_of_nonneg_left normP (norm_nonneg _)
    _ ≤ _ := by rwa [mul_one]

/-- Dependence of the spatial paths in the uniform norm transfers to the
common time-energy operators via a nonexpansive map. -/
theorem lipschitz_timeEnergyOperatorPath (J : H →L[ℝ] V) (a : ℝ) :
    LipschitzWith 1 (timeEnergyOperatorPath (μ := μ) J a) :=
  LipschitzWith.of_dist_le_mul (fun A B => by
    have bound : ‖A - B‖ ≤ dist A B := (BoundedContinuousFunction.norm_le dist_nonneg).2 (fun t => by
      change ‖A t - B t‖ ≤ dist A B
      exact (dist_eq_norm _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist t))
    rw [NNReal.coe_one, one_mul, dist_eq_norm (timeEnergyOperatorPath (μ := μ) J a A)]
    exact (norm_timeEnergyOperatorPath_sub_le (μ := μ) J a A B).trans bound)

/-- The time-dependent construction specializes to the fixed-form operator
for a constant spatial form. -/
theorem timeEnergyOperatorPath_const (J : H →L[ℝ] V) (a : ℝ) (A : H →L[ℝ] V) :
    timeEnergyOperatorPath (μ := μ) J a (BoundedContinuousFunction.const ℝ A) = timeEnergyOperator J a A := by
  let G := Lp H 2 μ
  let W := Lp V 2 μ
  let B := BoundedContinuousFunction.const ℝ A
  have hB : ‖A‖ ≤ ‖B‖₊ := B.norm_coe_le_norm 0
  let Q := ContinuousLinearMap.snd ℝ G W
  let P := ContinuousLinearMap.fst ℝ G W
  let I := (zeroTraceTimeGraph (μ := μ) J a).subtypeL
  change ((lpOperatorFamily (p := 2) (μ := μ) (fun _ => A) aestronglyMeasurable_const ‖B‖₊
      (ae_of_all _ fun _ => hB)).comp P + Q).comp I = ((A.compLpL 2 μ).comp P + Q).comp I
  rw [lpOperatorFamily_const A ‖B‖₊ hB]

/-- The method of continuity on a preconnected parameter space, with the
constant form as the initial point of the path. -/
theorem timeEnergyOperatorPath_isInvertible_of_uniform_bound {P : Type*}
    [TopologicalSpace P] [PreconnectedSpace P] [CompleteSpace H] [CompleteSpace V]
    (J : H →L[ℝ] V) (a : ℝ) (A : P → BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (hA : Continuous A) (C : ℝ≥0)
    (hbound : ∀ p u, ‖u‖ ≤ (C : ℝ) * ‖timeEnergyOperatorPath (μ := μ) J a (A p) u‖)
    {p₀ : P} (A₀ : H →L[ℝ] V) (hstart : A p₀ = BoundedContinuousFunction.const ℝ A₀)
    (h₀ : (timeEnergyOperator (μ := μ) J a A₀).IsInvertible) (p : P) :
    (timeEnergyOperatorPath (μ := μ) J a (A p)).IsInvertible := by
  let _ : CompleteSpace (zeroTraceTimeGraph (μ := μ) J a) := completeSpace_zeroTraceTimeGraph J a
  let B := timeEnergyOperatorPath (μ := μ) J a ∘ A
  have cB : Continuous B := (lipschitz_timeEnergyOperatorPath (μ := μ) J a).continuous.comp hA
  have hB : (B p₀).IsInvertible := by
    change (timeEnergyOperatorPath (μ := μ) J a (A p₀)).IsInvertible
    rw [hstart, timeEnergyOperatorPath_const]
    exact h₀
  exact isInvertible_of_uniform_bound B cB C hbound hB p

end DufetelleMath.Analysis
