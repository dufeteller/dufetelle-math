/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceUniformGardingBudgets
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceEnvelope
import DufetelleMath.MathematicalFinance.CIRFullLightPricePathUniformInverse
import DufetelleMath.MathematicalFinance.CIRStationaryMatchedPairedBudget
import DufetelleMath.MathematicalFinance.CIRStationaryLocalPricePathEquiv
import DufetelleMath.MathematicalFinance.CIRStationaryLightLocalInjective

/-! Uniform order-zero paired resolution at the stationary initial-price reference. -/

open Set MeasureTheory
open scoped ENNReal NNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance stationaryInitialUniformGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance stationaryInitialUniformGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

private noncomputable def stationaryInitialFullLightInverseBound (ν rate ξ a κ β M T₀ : ℝ) : ℝ :=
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

private noncomputable def stationaryInitialLocalInverseBound (ν rate ξ κ β M T₀ : ℝ) : ℝ :=
  let H := cirHardyMultiplierBudget ν rate false
  let D₀ := cirLocalFluxCoefficientBudget ν rate*M*(1+Real.sqrt (rate/ν)*H*M)+(ξ^2/2)*(1+H*M)+M
  max (Real.exp ((2*β)*T₀)/κ) (1+D₀*Real.exp ((2*β)*T₀)/κ)

/-- The order-zero stationary initial-price paired solve is compatible and has one bound for all price centers
and all subintervals of a fixed maximum horizon. -/
theorem exists_cirStationaryInitialPriceUniformPairedBudget {b ν rate ξ r R₀ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a T₀ : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∃ U B₀ B₁ : ℝ, 0 ≤ U ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_hT₀ : T ≤ T₀)
        [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
        [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
        (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
        (_hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (_hρb : ∀ t x, |ρ t x| ≤ r)
        (_hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀),
        let A := ContinuousMap.const (Icc (0 : ℝ) T)
          (cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a))
        let D := cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb))
        let C := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
        let L := cirBoundedPriceCoefficientPath j (cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j)
        let Q := cirBoundedPriceCoefficientPath j (0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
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
  let hG := exists_cirStationaryInitialPriceUniformGardingBudgets hb hν hr hξ hr₀ hr₁ hR₀
  let a₀ := hG.choose
  refine ⟨a₀,hG.choose_spec.1,?_⟩
  intro a T₀ ha ha₀
  let M := 1+a+((1/2+b)*a)+(b+1)+r*(Real.sqrt a*ξ*Real.sqrt (rate/ν))
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hM : 1 ≤ M := by
    dsimp only [M]
    have h₀ : 0 ≤ (1/2+b)*a := by positivity
    have h₁ : 0 ≤ r*(Real.sqrt a*ξ*Real.sqrt (rate/ν)) := by positivity
    linarith [ha.le,hb₀]
  let N : ℝ≥0 := ⟨M,zero_le_one.trans hM⟩
  have hN : 1 ≤ N := hM
  let hG' := @hG.choose_spec.2 a ha ha₀
  let κ := hG'.choose
  let β := hG'.choose_spec.choose
  have hK := hG'.choose_spec.choose_spec
  let B₀ := stationaryInitialFullLightInverseBound ν rate ξ a (κ true) (β true false) M T₀
  let B₁ := stationaryInitialLocalInverseBound ν rate ξ (κ false) (β false true) M T₀
  let P := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
  let R₀ := P*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
  let U := max 0 (max (B₀*P) (B₁*(P+R₀*B₀*P)))
  refine ⟨U,max 0 B₀,max 0 B₁,le_max_left _ _,le_max_left _ _,le_max_left _ _,?_⟩
  intro T j hT hT₀ hLight hWeights ρ hρ hρb hρd A D C L Q τ μ V J p₀ p₁ σ hμ R
  have hForm := @hK.2.2 T j hT hLight hWeights ρ hρ hρb hρd
  have hB := (cirStationaryInitialPriceEnvelope (ν := ν) (rate := rate) j ha.le hb₀ hξ.le hr₀ ρ hρb).2
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hQsource : ‖(0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM₀).mpr
    intro t
    apply (BoundedContinuousFunction.norm_le hM₀).mpr
    intro x
    change ‖(0 : ℝ)‖ ≤ M
    simpa only [Real.norm_eq_abs,abs_zero] using hM₀
  have hQB : ‖Q‖ ≤ M :=
    (norm_cirBoundedPriceCoefficientPath_le j (0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))).trans hQsource
  have hN₀ (t : Icc (0 : ℝ) T) : ‖(A t,D t,C t)‖ ≤ M :=
    max_le ((ContinuousMap.norm_coe_le_norm A t).trans hB.1)
      (max_le ((ContinuousMap.norm_coe_le_norm D t).trans hB.2.1)
        ((ContinuousMap.norm_coe_le_norm C t).trans hB.2.2.1))
  have hL (t : Icc (0 : ℝ) T) : ‖L t‖ ≤ M := (ContinuousMap.norm_coe_le_norm L t).trans hB.2.2.2.1
  have hQ (t : Icc (0 : ℝ) T) : ‖Q t‖ ≤ M := (ContinuousMap.norm_coe_le_norm Q t).trans hQB
  have hA (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂(volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)),
      a ≤ A t x := hB.2.2.2.2 t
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
