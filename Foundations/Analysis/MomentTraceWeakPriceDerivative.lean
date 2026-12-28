/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedPriceTestDifference
import Foundations.Analysis.ContinuousInitialTraceEquality
import Foundations.Analysis.StrongGraphDerivativeWeakTests

/-! Compact price tests of continuously observed graph traces. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A scalar observation with the ordinary price translation law has its
distributional price derivative at every time when both graph traces are continuous. -/
theorem continuousMomentTrace_weakPriceDerivative
    {T : ℝ} (hT : 0 < T) {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (J : X →L[ℝ] Y) (P : ℝ → X →L[ℝ] X) (Q : ℝ → Y →L[ℝ] Y)
    (hJ : ∀ d, J.comp (P d) = (Q d).comp J)
    (M : X →L[ℝ] Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)))
    (hs : ∀ d v, M (P d v) =ᵐ[volume.withDensity (ENNReal.ofReal ∘ w)] fun x => M v (x+d))
    (u v : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0)
    (h₀ : zeroTraceTimeGraphMap J J 0 (P 0) (Q 0) (hJ 0) u = u)
    (hD : HasDerivAt (fun d => zeroTraceTimeGraphMap J J 0 (P d) (Q d) (hJ d) u) v 0)
    (c c' : C(Icc (0 : ℝ) T,Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w))))
    (hc : (fun t => c (projIcc 0 T hT.le t)) =ᵐ[volume.restrict (Ioc 0 T)] fun t => M (u.val.1 t))
    (hc' : (fun t => c' (projIcc 0 T hT.le t)) =ᵐ[volume.restrict (Ioc 0 T)] fun t => M (v.val.1 t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) (t : Icc (0 : ℝ) T) :
    (∫ x, c' t x*φ x) = -(∫ x, c t x*deriv φ x) := by
  let μ := volume.restrict (Ioc 0 T)
  obtain ⟨L,hL⟩ := exists_weightedPriceTestPairing hw hp hφ.continuous hC
  have hφ' : Continuous (fun x => -deriv φ x) := ((contDiff_infty_iff_deriv.mp hφ).2.continuous).neg
  obtain ⟨D,hP⟩ := exists_weightedPriceTestPairing hw hp hφ' hC.deriv.neg
  let A := L.comp M
  let B := D.comp M
  have htest (x : X) : Tendsto (fun d : ℝ => A (d⁻¹ • (P d x-x))) (𝓝[>] 0) (𝓝 (B x)) := by
    change Tendsto (fun d : ℝ => L (M (d⁻¹ • (P d x-x)))) _ (𝓝 (D (M x)))
    rw [hP]
    simpa only [M.map_smul,M.map_sub] using
      tendsto_weightedPricePairing_forwardDifference hw hp (fun d => M (P d x)) (M x)
        (fun d => hs d x) hφ hC L hL
  have he := strong_zeroTraceGraphDerivative_weakTests J 0 P Q hJ u v h₀ hD
    (fun _ : Unit => A) (fun _ : Unit => B) (fun _ => htest) ()
  let f : C(Icc (0 : ℝ) T,ℝ) := ⟨fun s => L (c' s), L.continuous.comp c'.continuous⟩
  let g : C(Icc (0 : ℝ) T,ℝ) := ⟨fun s => D (c s), D.continuous.comp c.continuous⟩
  have ha : (fun s => f (projIcc 0 T hT.le s)) =ᵐ[μ] fun s => g (projIcc 0 T hT.le s) := by
    filter_upwards [hc,hc',A.coeFn_compLpL v.val.1,B.coeFn_compLpL u.val.1] with s hcs hc's hA hB
    change L (c' (projIcc 0 T hT.le s)) = D (c (projIcc 0 T hT.le s))
    rw [hc's,hcs]
    exact hA.symm.trans ((congrArg (fun q : Lp ℝ 2 μ => q s) he).trans hB)
  have ht := congrArg (fun q : C(Icc (0 : ℝ) T,ℝ) => q t) (continuousMap_eq_of_ae_initialTrace hT ha)
  change L (c' t) = D (c t) at ht
  rw [hL,hP] at ht
  rw [← integral_neg]
  simpa only [mul_neg] using ht

end DufetelleMath.Analysis
