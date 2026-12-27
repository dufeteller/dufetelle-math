/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyRectangleEntropyBalance
import LSV.StrongExistence.EnergyDensityTrace
import Mathlib.MeasureTheory.Function.LpOrder

/-! The regularized entropy balance with the physical currents and the
original endpoint density. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal InnerProductSpace ContDiff Topology

noncomputable section

namespace LSV

/-- The periodic weak divergence equation itself permits the
regularized logarithmic test, with the original trace at zero. -/
theorem periodic_energy_logarithmic_test {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (p Gx Gy Jx Jy : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ)
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (h₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (hX : MemLp Gx 2 (activeRectMeasure T Lx Ly)) (hY : MemLp Gy 2 (activeRectMeasure T Lx Ly))
    (hJx : MemLp Jx 2 (activeRectMeasure T Lx Ly)) (hJy : MemLp Jy 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gx (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gy (0,1))
    (hw : TestsRealDivergenceFrom T Lx Ly p Jx Jy p₀) :
    ∃ U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)),
      ContinuousOn U (Icc 0 T) ∧ (∀ᵐ z ∂rectangleMeasure Lx Ly, U 0 z=p₀ z) ∧
      (∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p (t,z)) ∧
      ∀ ε : ℝ, 0<ε → ∀ t ∈ Icc 0 T,
        (∫ z, energyEntropyBeta ε (U t z) ∂rectangleMeasure Lx Ly)-
          (∫ z, energyEntropyBeta ε (p₀ z) ∂rectangleMeasure Lx Ly) =
            -(∫ w, energyEntropyCurvature ε (p w)*(Gx w*Jx w+Gy w*Jy w)/2 ∂activeRectMeasure t Lx Ly) := by
  obtain ⟨P,iP,hP⟩ := exists_rectangle_representative hx hy p hp
  obtain ⟨X,iX,rX⟩ := exists_rectangle_representative hx hy Gx hX
  obtain ⟨Y,iY,rY⟩ := exists_rectangle_representative hx hy Gy hY
  obtain ⟨J,iJ,rJ⟩ := exists_rectangle_representative hx hy Jx hJx
  obtain ⟨K,iK,rK⟩ := exists_rectangle_representative hx hy Jy hJy
  obtain ⟨P₀,r₀⟩ := rectangle_initial_representative hx hy p₀ h₀
  have hgrad := real_gradients_to_rectangle hx hy P X Y p Gx Gy hP rX rY hwx hwy
  have heq := real_divergence_to_rectangle_from hx hy P J K p Jx Jy P₀ p₀ r₀ hP rJ rK hw
    (hJx.integrable (by norm_num)) (hJy.integrable (by norm_num))
  obtain ⟨W,hW,hW₀,he⟩ := rectangle_continuous_representative hT hx hy P X Y J K P₀
    iX iY iJ iK hgrad heq
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let A := Complex.reCLM.compLpL 2 ν
  let c := ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcf : c ≠ (∞ : ℝ≥0∞) := by dsimp [c]; finiteness
  have hν : ν = c • rectangleMeasure Lx Ly := normalized_rectangle_measure Lx Ly
  have hrep (Q : RectangleState Lx Ly) :
      ∀ᵐ z ∂rectangleMeasure Lx Ly, A Q z=(Q z).re := by
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← hν]
    exact Complex.reCLM.coeFn_compLpL Q
  have htr : (A (W 0) : ℝ × ℝ → ℝ)=ᵐ[rectangleMeasure Lx Ly] p₀ := by
    filter_upwards [hrep P₀,r₀] with z hA hz
    rw [hW₀,hA,hz,Complex.ofReal_re]
  refine ⟨A ∘ W,A.continuous.comp_continuousOn hW,htr,?_,?_⟩
  · filter_upwards [he,hP] with t ht ht'
    filter_upwards [hrep (P t),ht'] with z hA hz
    change A (W t) z=p (t,z)
    rw [ht,hA,hz,Complex.ofReal_re]
  intro ε hε t ht
  have H := rectangle_entropy_balance_divergence hT hx hy hε P W X Y J K P₀ hW he iP iX iY iJ iK
    hgrad heq p Gx Gy Jx Jy hp hX hY hJx hJy hP rX rY rJ rK t ht
  change (∫ z, energyEntropyBeta ε (A (W t) z) ∂ν)-
    (∫ z, energyEntropyBeta ε (A (W 0) z) ∂ν) =
    -(∫ w, energyEntropyCurvature ε (p w)*(Gx w*Jx w+Gy w*Jy w)/2
      ∂(activeTimeMeasure t).prod ν) at H
  have scale (f : ℝ × ℝ → ℝ) : (∫ z, f z ∂ν)=c.toReal*(∫ z, f z ∂rectangleMeasure Lx Ly) := by
    rw [hν,integral_smul_measure,smul_eq_mul]
  have scale' (f : ℝ × (ℝ × ℝ) → ℝ) :
      (∫ z, f z ∂(activeTimeMeasure t).prod ν)=c.toReal*(∫ z, f z ∂activeRectMeasure t Lx Ly) := by
    rw [hν,Measure.prod_smul_right,integral_smul_measure,smul_eq_mul]
    rfl
  have E := integral_congr_ae (htr.mono (fun _ hz => congrArg (energyEntropyBeta ε) hz))
  rw [scale,scale,scale',E,← mul_sub,← mul_neg] at H
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc,hcf⟩) H

end LSV
