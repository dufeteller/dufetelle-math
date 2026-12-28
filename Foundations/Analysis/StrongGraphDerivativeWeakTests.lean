/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceSpatialDerivative
import Foundations.Analysis.BochnerOperatorComposition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Distributional identification of a strong zero-trace graph derivative. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The strong derivative of the complete time graph has the stated
weak price derivative on every tested value coordinate. -/
theorem strong_zeroTraceGraphDerivative_weakTests (J : X →L[ℝ] Y) (a : ℝ)
    (P : ℝ → X →L[ℝ] X) (Q : ℝ → Y →L[ℝ] Y) (hJ : ∀ d, J.comp (P d) = (Q d).comp J)
    (g gₓ : zeroTraceTimeGraph (μ := μ) J a)
    (h₀ : zeroTraceTimeGraphMap J J a (P 0) (Q 0) (hJ 0) g = g)
    (h : HasDerivAt (fun d => zeroTraceTimeGraphMap J J a (P d) (Q d) (hJ d) g) gₓ 0)
    (f f' : ι → X →L[ℝ] ℝ)
    (hTest : ∀ i x, Tendsto (fun d : ℝ => f i (d⁻¹ • (P d x-x))) (𝓝[>] 0) (𝓝 (f' i x))) :
    ∀ i, (f i).compLpL 2 μ gₓ.val.1 = (f' i).compLpL 2 μ g.val.1 := by
  intro i
  let d (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hpos (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hd : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hpos⟩
  let W (s : ℝ) := zeroTraceTimeGraphMap J J a (P s) (Q s) (hJ s) g
  let D (s : ℝ) : X →L[ℝ] X := s⁻¹ • (P s-ContinuousLinearMap.id ℝ X)
  let K := ((f i).compLpL 2 μ).comp ((ContinuousLinearMap.fst ℝ (Lp X 2 μ) (Lp Y 2 μ)).comp
    (zeroTraceTimeGraph (μ := μ) J a).subtypeL)
  have hStrong : Tendsto (fun n => (d n)⁻¹ • (W (d n)-g)) atTop (𝓝 gₓ) := by
    have he := h.tendsto_slope_zero_right.comp hd
    simpa only [zero_add,h₀,W,Function.comp_def] using he
  have hStrongTest := K.continuous.continuousAt.tendsto.comp hStrong
  have hTestLimit := tendsto_compLpL_of_pointwise_scalar (fun n => (f i).comp (D (d n))) (f' i) g.val.1
    (fun x => (hTest i x).comp hd)
  have hValue (s : ℝ) : (W s).val.1 = (P s).compLpL 2 μ g.val.1 := rfl
  have hEq (n : ℕ) : K ((d n)⁻¹ • (W (d n)-g)) =
      (((f i).comp (D (d n))).compLpL 2 μ) g.val.1 := by
    let s := d n
    change (f i).compLpL 2 μ (s⁻¹ • ((W s).val.1-g.val.1)) =
      ((f i).comp (D s)).compLpL 2 μ g.val.1
    rw [hValue,compLpL_comp]
    apply congrArg ((f i).compLpL 2 μ)
    let A := (P s).compLpL 2 μ g.val.1
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul s⁻¹ (A-g.val.1),Lp.coeFn_sub A g.val.1,
      (P s).coeFn_compLpL g.val.1,(D s).coeFn_compLpL g.val.1] with t hs ht ha hd
    change A t = _ at ha
    change (s⁻¹ • (A-g.val.1) : Lp X 2 μ) t = ((D s).compLpL 2 μ g.val.1 : Lp X 2 μ) t
    rw [hs,Pi.smul_apply,ht,Pi.sub_apply,ha,hd]
    rfl
  exact tendsto_nhds_unique (hStrongTest.congr hEq) hTestLimit

end DufetelleMath.Analysis
