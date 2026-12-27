/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesDrivers
import LSV.StrongExistence.BrownianProductMartingale
import LSV.LocalizedUnitClockIntegralUniqueness

/-!
# Combining the two driver integrals of the autonomous CIR equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh



open OriginalLSVCoefficientValues
variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W k u : Icc (0:ℝ) d.T → Ω → ℝ}
  {X M N : Ω → C(Icc (0:ℝ) d.T,ℝ)} {L : Ω → Icc (0:ℝ) d.T}


variable {U : Icc (0:ℝ) d.T → Ω → ℝ} {a : ℝ}

def blend (a : ℝ) (W U : Icc (0:ℝ) d.T → Ω → ℝ) (t : Icc (0:ℝ) d.T) (w : Ω) :=
  a*W t w + √(1-a^2)*U t w

theorem blend_brownian [Fact (0 ≤ d.T)]
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hWc : ∀ w, Continuous (W · w)) (hUc : ∀ w, Continuous (U · w))
    (hWU : Martingale (fun t w => W t w * U t w) ℱ μ) (ha : |a| < 1) :
    FiniteHorizonBrownian d.T hT.le μ ℱ (blend a W U) ∧
    Martingale (fun t w => blend a W U t w*W t w - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun _ _ => a)) t w) ℱ μ ∧
    Martingale (fun t w => blend a W U t w*U t w - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun _ _ => √(1-a^2))) t w) ℱ μ := by
  let c := √(1-a^2)
  have hc : c^2 = 1-a^2 := sq_sqrt (by nlinarith [abs_nonneg a,sq_abs a])
  have he (r : ℝ) (t : Icc (0:ℝ) d.T) (w : Ω) :
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le
        (fun _ (_ : Ω) => r)) t w = t.val*r := by
    simp [bracketDensityPrimitive,progressiveRealExtension,t.2.1]
  refine ⟨d.finiteHorizonBrownian_of_continuous_unit_clock hT μ ℱ _
    ((hW.martingale.smul a).add (hU.martingale.smul c))
    (fun w => (continuous_const.mul (hWc w)).add (continuous_const.mul (hUc w))) ?_ ?_,?_,?_⟩
  · filter_upwards [hW.zero_ae,hU.zero_ae] with w hw hu
    change a*W ⟨0,le_rfl,hT.le⟩ w+c*U ⟨0,le_rfl,hT.le⟩ w = 0
    simp [hw,hu]
  · convert ((hW.square_martingale.smul (a^2)).add
      (hU.square_martingale.smul (c^2))).add (hWU.smul (2*a*c)) using 1
    funext t w
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend]
    change (a*W t w+c*U t w)^2-t.val = _
    linear_combination t.val * hc
  · convert (hW.square_martingale.smul a).add (hWU.smul c) using 1
    funext t w
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend,he,c]
    ring
  convert (hWU.smul a).add (hU.square_martingale.smul c) using 1
  funext t w
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend,he,c]
  ring

theorem combined [Fact (0 ≤ d.T)] (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hWc : ∀ w, Continuous (W · w)) (hUc : ∀ w, Continuous (U · w))
    (hWU : Martingale (fun t w => W t w * U t w) ℱ μ) (ha : |a| < 1)
    (hk : IsStronglyProgressive ℱ k) (hkc : ∀ w, Continuous (k · w))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t w => k t w*a)) M)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
      (d.progressiveRealExtension hT.le (fun t w => k t w*√(1-a^2))) N) :
    FiniteHorizonBrownian d.T hT.le μ ℱ (blend a W U) ∧
    ∃ I : Ω → C(Icc (0:ℝ) d.T,ℝ), d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ
      (blend a W U) (d.progressiveRealExtension hT.le k) I ∧
      ∀ᵐ w ∂μ, ∀ t, I w t = M w t+N w t := by
  obtain ⟨hB,hBW,hBU⟩ := blend_brownian (d := d) (hT := hT) hW hU hWc hUc hWU ha
  have hBc (w) : Continuous (blend a W U · w) :=
    (continuous_const.mul (hWc w)).add (continuous_const.mul (hUc w))
  obtain ⟨I,hI⟩ := brownian_exists_continuous_local_unitClockIntegral_of_ae
    (d := d) (hT := hT) μ ℱ _ k hB hBc hk (ae_of_all _ (fun w =>
      ((((hkc w).comp (scalarTimeClamp d.T hT.le).continuous).pow 2).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self))
  rw [hc] at hI
  obtain ⟨J,K,hj,hk',he⟩ := d.exists_factor_first_price_integrals hT μ ℱ hc _ W U k
    (fun _ _ => a) hB hW hU hBc hWc hUc hk (fun _ => stronglyMeasurable_const)
    (fun _ _ => ha.le) hBW hBU hWU I hI
  have h₁ := hj.unique (hT := hT) hJ hW.martingale hW.square_martingale hW.memLp_two
    hWc (fun t => (hk t).mul stronglyMeasurable_const)
  have h₂ := hk'.unique (hT := hT) hK hU.martingale hU.square_martingale hU.memLp_two
    hUc (fun t => (hk t).mul stronglyMeasurable_const)
  refine ⟨hB,I,hI,?_⟩
  filter_upwards [he,h₁,h₂] with w hw hv hu t
  rw [hw,hv,hu]

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
