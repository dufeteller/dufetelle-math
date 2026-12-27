/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianUniformGardingBudgets
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianLiftedPriceEnvelope
import DufetelleMath.MathematicalFinance.CIRFullLightPricePathUniformInverse
import DufetelleMath.MathematicalFinance.CIRStationaryMatchedPairedBudget
import DufetelleMath.MathematicalFinance.CIRStationaryLocalPricePathEquiv
import DufetelleMath.MathematicalFinance.CIRStationaryLightLocalInjective

/-! Uniform order-zero paired resolution at the compensated physical reference. -/

open Set MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance compensatedUniformGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance compensatedUniformGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

private noncomputable def compensatedFullLightInverseBound (ν rate ξ a κ β M T₀ : ℝ) : ℝ :=
  let m := a/2
  let A₀ := M/2
  let lower := M+M*A₀
  let Q₀ := M+M*M
  let k := m+lower^2/m+2*Q₀
  let Bs := max (Real.exp (k*T₀)/(m/2)) (1+(A₀+lower+Q₀)*Real.exp (k*T₀)/(m/2))
  let C := cirHardyMultiplierBudget ν rate false
  let Kloc := cirLocalFluxCoefficientBudget ν rate
  let Kctr := Kloc+cirRankOneFluxCoefficientBudget ν rate
  let Dloc := Kloc*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
  let Dctr := Kctr*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M
  let Bc := max (Real.exp ((2*β)*T₀)/κ) (1+Dctr*Real.exp ((2*β)*T₀)/κ)
  let d := Real.sqrt (1+ν/(ν-1))
  let C₀ := 2+2*d
  let C₁ := 1+((1+d)*Dctr+d*Dloc)
  C₀*max Bs (Bc*(1+C₁*C₀*Bs))

private noncomputable def compensatedLocalInverseBound (ν rate ξ κ β M T₀ : ℝ) : ℝ :=
  let H := cirHardyMultiplierBudget ν rate false
  let D₀ := cirLocalFluxCoefficientBudget ν rate*M*(1+Real.sqrt (rate/ν)*H*M)+(ξ^2/2)*(1+H*M)+M
  max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)

/-- The order-zero compensated paired solve is compatible and has one bound for all price centers
and all subintervals of a fixed maximum horizon. -/
theorem exists_cirCompensatedGaussianUniformPairedBudget {b ν rate ξ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a T₀ : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∃ U B₀ B₁ : ℝ, 0 ≤ U ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_hT₀ : T ≤ T₀)
        [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
        [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)],
        let A := ContinuousMap.const (Icc (0 : ℝ) T)
          (cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a))
        let D := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedDriftPath (T := T) ha.le hb)
        let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
        let C := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
        let L := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j)
        let Q := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedReactionPath (T := T) ha.le hb)
        let τ := volume.restrict (Ioc 0 T)
        let μ (heavy : Bool) := cirEnergyMeasure ν rate j heavy
        let V (heavy : Bool) := (cirClosedEnergyGraph ν rate (μ heavy) : Type)
        let J (heavy : Bool) := hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ heavy) 0)
        let p₀ := cirLightBochnerPriceCoefficient hν hr j hT
        let p₁ := cirBochnerPriceCoefficientWeight hν hr j true hT
        let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
        let hμ : μ false ≤ (1 : ℝ≥0∞) • μ true := by
          change cirEnergyMeasure ν rate j false ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j true
          rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
        let R := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
        ∃ (E₀ : zeroTraceTimeGraph (μ := τ) (J false) 0 ≃L[ℝ] Lp (V false →L[ℝ] ℝ) 2 τ)
          (E₁ : zeroTraceTimeGraph (μ := τ) (J true) 0 ≃L[ℝ] Lp (V true →L[ℝ] ℝ) 2 τ),
          E₀.toContinuousLinearMap = cirFullLightEvolution hν hr ξ j (p₀ A) (p₀ D) (p₀ C) (p₀ L) (p₀ Q) ∧
          E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass (J true) (cirBochnerTranslatedSpatialForm hν hr ξ j
            true false (p₁ A) (p₁ D) (p₁ C) (p₁ L) σ (p₁ Q) 0) ∧
          ‖E₀.symm.toContinuousLinearMap‖ ≤ B₀ ∧ ‖E₁.symm.toContinuousLinearMap‖ ≤ B₁ ∧
          let S := cirPhysicalPairedSolveMap hν hr j (p₀ L) (p₁ A) (p₁ D) (p₁ C) (p₁ L) σ E₀ E₁
          ‖S‖ ≤ U ∧ ∀ f : Lp (Lp ℝ 2 (μ true) × Lp ℝ 2 (μ true)) 2 τ,
            R.compLpL 2 τ (S f).2.val.1 = (S f).1.val.1 := by
  let hG := exists_cirCompensatedGaussianUniformGardingBudgets hb hν hr hξ
  let hEnv := exists_cirCompensatedGaussianLiftedPriceEnvelope hb hν hξ hr
  let aG := hG.choose
  let aE := hEnv.choose
  let M := hEnv.choose_spec.choose
  have hM : 1 ≤ M := hEnv.choose_spec.choose_spec.2.1
  let N : ℝ≥0 := ⟨M,zero_le_one.trans hM⟩
  have hN : 1 ≤ N := hM
  refine ⟨min aG aE,lt_min hG.choose_spec.1 hEnv.choose_spec.choose_spec.1,?_⟩
  intro a T₀ ha ha₀
  have haG : a ≤ aG := ha₀.trans (min_le_left _ _)
  have haE : a ≤ aE := ha₀.trans (min_le_right _ _)
  have hG' := @hG.choose_spec.2 a ha haG
  let κ := hG'.choose
  let β := hG'.choose_spec.choose
  have hK := hG'.choose_spec.choose_spec
  let B₀ := compensatedFullLightInverseBound ν rate ξ a (κ true) (β true false) M T₀
  let B₁ := compensatedLocalInverseBound ν rate ξ (κ false) (β false true) M T₀
  let P := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
  let R₀ := P*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
  let U := max 0 (max (B₀*P) (B₁*(P+R₀*B₀*P)))
  refine ⟨U,max 0 B₀,max 0 B₁,le_max_left _ _,le_max_left _ _,le_max_left _ _,?_⟩
  intro T j hT hT₀ hLight hWeights A D ρ C L Q τ μ V J p₀ p₁ σ hμ R
  have hForm := @hK.2.2 T j hT hLight hWeights
  have hB := @hEnv.choose_spec.choose_spec.2.2 a T ha haE j
  have hN₀ (t : Icc (0 : ℝ) T) : ‖(A t,D t,C t)‖ ≤ M :=
    max_le ((ContinuousMap.norm_coe_le_norm A t).trans hB.1)
      (max_le ((ContinuousMap.norm_coe_le_norm D t).trans hB.2.1)
        ((ContinuousMap.norm_coe_le_norm C t).trans hB.2.2.1))
  have hL (t : Icc (0 : ℝ) T) : ‖L t‖ ≤ M := (ContinuousMap.norm_coe_le_norm L t).trans hB.2.2.2.1
  have hQ (t : Icc (0 : ℝ) T) : ‖Q t‖ ≤ M := (ContinuousMap.norm_coe_le_norm Q t).trans hB.2.2.2.2.1
  have hA (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂(volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)),
      a ≤ A t x := hB.2.2.2.2.2
  have hl := exists_cirFullLightPricePathInverse_uniform_bound hν hr ξ j hT hT₀ A D C L Q ha
    (hK.1 true) (hK.2.1 true false) (zero_le_one.trans hM)
    (norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr j false)
    (norm_cirLinearizedHorizontalFluxCoefficientMap_uniform_le hν hr j false) hA hN₀ hL hQ hForm.1
  have hh := exists_cirStationaryLocalPricePathEquiv hν hr ξ j true hT hT₀ A D C L Q
    (hK.1 false) (hK.2.1 false true) hM hN₀ hL hQ (hForm.2 true)
  have hi := injective_cirStationaryLightLocalPath hν hr ξ j hT hT₀ A D C L Q
    (hK.1 false) (hK.2.1 false false) hM hN₀ hL hQ (hForm.2 false)
  let E₀ := hl.choose
  let E₁ := hh.choose
  have hE₀ := hl.choose_spec.1
  have hE₁ := hh.choose_spec.1
  have hE₀B : ‖E₀.symm.toContinuousLinearMap‖ ≤ B₀ := hl.choose_spec.2
  have hE₁B : ‖E₁.symm.toContinuousLinearMap‖ ≤ B₁ := hh.choose_spec.2
  have hSolve := cirStationaryPhysicalPairedSolve_compatible_and_bounded hν hr ξ j hT
    A D C L Q N hN hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 E₀ E₁ hE₀B hE₁B hE₀ hE₁ hi
  exact ⟨E₀,E₁,hE₀,hE₁,hE₀B.trans (le_max_right 0 _),hE₁B.trans (le_max_right 0 _),
    hSolve.1.trans (le_max_right 0 _),hSolve.2⟩

end DufetelleMath.MathematicalFinance
