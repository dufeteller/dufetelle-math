/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AlmostEveryClosedTests
import DufetelleMath.MathematicalFinance.CIRBochnerGammaMomentWeakTests
import DufetelleMath.MathematicalFinance.CIRPivotFactorMomentTrace
import Foundations.Analysis.ContinuousInitialTraceEquality
import Foundations.Analysis.WeightedScalarPriceJet
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Simultaneous weak price tests of the Bochner and continuous gamma-moment traces. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirTimeMomentWeakGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeMomentWeakSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "w" => cirPriceBandWeight j
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 ω : Type)

private theorem continuous_weight : Continuous w := by unfold cirPriceBandWeight; fun_prop

private noncomputable def pricePairing (φ : ScalarPriceTest) : H →L[ℝ] ℝ :=
  (exists_weightedPriceTestPairing (continuous_weight j) (fun _ => Real.exp_pos _) φ.prop.1.continuous φ.prop.2).choose

private theorem pricePairing_eval (φ : ScalarPriceTest) (f : H) :
    pricePairing j φ f = ∫ x, f x*φ.val x :=
  (exists_weightedPriceTestPairing (continuous_weight j) (fun _ => Real.exp_pos _) φ.prop.1.continuous φ.prop.2).choose_spec f

private noncomputable def pricePairingDerivative (φ : ScalarPriceTest) : H →L[ℝ] ℝ :=
  -pricePairing j ⟨deriv φ.val,(contDiff_infty_iff_deriv.mp φ.prop.1).2,φ.prop.2.deriv⟩

private theorem pricePairingDerivative_eval (φ : ScalarPriceTest) (f : H) :
    pricePairingDerivative j φ f = -(∫ x, f x*deriv φ.val x) :=
  congrArg Neg.neg (pricePairing_eval j ⟨deriv φ.val,(contDiff_infty_iff_deriv.mp φ.prop.1).2,φ.prop.2.deriv⟩ f)

/-- A single full-measure set suffices for all scalar price tests of the projected
Bochner weak derivative. -/
theorem cirBochnerFactorMoment_weakTests_ae {ψ : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ)
    (u v : Lp V 2 τ)
    (hWeak : ∀ test : cirInteriorTests,
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ v =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ u) :
    let M := (cirClosedEnergyFactorMoment hν hr j heavy hψ 0).compLpL 2 τ
    ∀ᵐ t ∂τ, ∀ φ : ScalarPriceTest,
      (∫ x, M v t x*φ.val x) = -(∫ x, M u t x*deriv φ.val x) := by
  intro M
  let : IsLocallyFiniteMeasure ω := IsLocallyFiniteMeasure.withDensity_ofReal (continuous_weight j)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let C (φ : ScalarPriceTest) : Set (H × H) :=
    {p | pricePairing j φ p.2 = pricePairingDerivative j φ p.1}
  have hC (φ : ScalarPriceTest) : IsClosed (C φ) :=
    isClosed_eq ((pricePairing j φ).continuous.comp continuous_snd)
      ((pricePairingDerivative j φ).continuous.comp continuous_fst)
  have he (φ : ScalarPriceTest) : ∀ᵐ t ∂τ, (M u t,M v t) ∈ C φ := by
    let L := pricePairing j φ
    let D := pricePairingDerivative j φ
    have h := cirBochnerFactorMoment_weakTest hν hr j heavy hψS hψ u v hWeak
      φ.val φ.prop.1 φ.prop.2 L D (pricePairing_eval j φ) (pricePairingDerivative_eval j φ)
    filter_upwards [L.coeFn_compLpL (M v), D.coeFn_compLpL (M u)] with t hL hD
    exact hL.symm.trans ((congrArg (fun z : Lp ℝ 2 τ => z t) h).trans hD)
  exact (ae_forall_mem_of_isClosed (fun t => (M u t,M v t)) C hC he).mono fun t ht φ =>
    (pricePairing_eval j φ (M v t)).symm.trans ((ht φ).trans (pricePairingDerivative_eval j φ (M u t)))

/-- The factor-pairing trace and its Bochner moment have the same representative. -/
theorem cirTimeEnergyFactorMoment_trace_ae (hT : 0 ≤ T) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (u : timeContinuousImageGraph hT S) :
    (fun t => cirPivotFactorPairing hν hr j heavy hψ (u.val.1 (clampTimeInterval hT t))) =ᵐ[τ]
      (cirClosedEnergyFactorMoment hν hr j heavy hψ 0).compLpL 2 τ u.val.2 := by
  let P := cirPivotFactorPairing hν hr j heavy hψ
  let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
  have he := (mem_timeContinuousImageGraph_iff hT S u.val.1 u.val.2).mp u.prop
  filter_upwards [he,M.coeFn_compLpL u.val.2] with t ht hM
  exact (congrArg P ht).trans ((cirPivotFactorPairing_component hν hr j heavy hψ 0 (u.val.2 t)).trans hM.symm)

/-- The compact weak price tests descend to each date of the continuous physical moment traces. -/
theorem cirTimeEnergyFactorMoment_weakTest (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (u v : timeContinuousImageGraph hT.le S)
    (hWeak : ∀ test : cirInteriorTests,
      (cirPriceValueTest ν₀ hr j heavy test).compLpL 2 τ v.val.2 =
        (cirPriceWeakDerivativeTest ν₀ hr j heavy test).compLpL 2 τ u.val.2)
    (t : Θ) (φ : ScalarPriceTest) :
    let P := cirPivotFactorPairing hν hr j heavy hψ
    (∫ x, P (v.val.1 t) x*φ.val x) = -(∫ x, P (u.val.1 t) x*deriv φ.val x) := by
  intro P
  let L := pricePairing j φ
  let D := pricePairingDerivative j φ
  let f : C(Θ,ℝ) := ⟨fun a => L (P (v.val.1 a)), L.continuous.comp (P.continuous.comp v.val.1.continuous)⟩
  let g : C(Θ,ℝ) := ⟨fun a => D (P (u.val.1 a)), D.continuous.comp (P.continuous.comp u.val.1.continuous)⟩
  have he : (fun a => f (projIcc 0 T hT.le a)) =ᵐ[τ] fun a => g (projIcc 0 T hT.le a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      cirTimeEnergyFactorMoment_trace_ae hν hr j heavy hT.le hψ u,
      cirTimeEnergyFactorMoment_trace_ae hν hr j heavy hT.le hψ v,
      cirBochnerFactorMoment_weakTests_ae hν hr j heavy hψS hψ u.val.2 v.val.2 hWeak]
      with a ha hu hv hTests
    have ha' : a ∈ Icc 0 T := Ioc_subset_Icc_self ha
    have eTime := (projIcc_of_mem hT.le ha').trans (clampTimeInterval_apply_of_mem hT.le ha').symm
    change L (P (v.val.1 (projIcc 0 T hT.le a))) = D (P (u.val.1 (projIcc 0 T hT.le a)))
    rw [eTime]
    exact (congrArg L hv).trans ((pricePairing_eval j φ _).trans ((hTests φ).trans
      ((pricePairingDerivative_eval j φ _).symm.trans (congrArg D hu).symm)))
  have ht := congrArg (fun F : C(Θ,ℝ) => F t) (continuousMap_eq_of_ae_initialTrace hT he)
  exact (pricePairing_eval j φ _).symm.trans (ht.trans (pricePairingDerivative_eval j φ _))

end DufetelleMath.MathematicalFinance
