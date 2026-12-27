/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformGammaMomentTraceAssembly
import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation

/-! Compatibility and physical representatives of gamma moments marked in both variables. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool) (s : ℕ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)
local notation "J[" j "]" => weightedScalarPriceTimeJet (continuous_cirScalarPriceWeight j)
  (cirScalarPriceWeight_pos j) hT s
local notation "M[" j "]" =>
  cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- A common bounded Borel mark commutes with the change of price center. -/
theorem cirEnergyPivot_changeCenter_boundedRealLpMultiplier (j k : ℤ)
    (b : ℝ × ℝ → ℝ) (hm : Measurable b) {C : ℝ} (hb : ∀ z, ‖b z‖ ≤ C)
    (u : H[j]) :
    cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k
      (boundedRealLpMultiplier hm.aestronglyMeasurable (ae_of_all _ hb) u) =
    boundedRealLpMultiplier hm.aestronglyMeasurable (ae_of_all _ hb)
      (cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k u) := by
  let A := cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k
  have hc := cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (j : ℝ) (k : ℝ) heavy
  have ha (v : H[j]) : A v =ᵐ[μ[k]] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hc v
  apply Lp.ext
  have hmj := (Measure.absolutelyContinuous_of_le_smul hc).ae_eq
    (boundedRealLpMultiplier_ae hm.aestronglyMeasurable (ae_of_all _ hb) u)
  have hk := boundedRealLpMultiplier_ae hm.aestronglyMeasurable (ae_of_all _ hb) (A u)
  refine (ha _).trans (hmj.trans (EventuallyEq.trans ?_ hk.symm))
  exact (ha u).mono fun z hz => congrArg (b z * ·) hz.symm

/-- The order-zero physical pivots suffice for compatibility of the marked
moment jets. The mark may depend on the date, the price and the factor. -/
theorem exists_cirUniformMarkedFactorMomentTraceAssembly (b : Θ → ℝ × ℝ → ℝ)
    (hm : ∀ t, Measurable (b t)) {C : ℝ} (hb : ∀ t z, ‖b t z‖ ≤ C)
    (v₀ : ∀ j : ℤ, Θ → H[j])
    (hPivot : ∀ (j k : ℤ) (t : Θ),
      cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k (v₀ j t) = v₀ k t)
    (m : ∀ j : ℤ, J[j]) {K : ℝ} (hK : 0 ≤ K) (hNorm : ∀ j, ‖m j‖ ≤ K)
    (hValue : ∀ j t, ((m j).val.1 t).val 0 = M[j]
      (boundedRealLpMultiplier (hm t).aestronglyMeasurable (ae_of_all _ (hb t)) (v₀ j t))) :
    ∃ U : cirUniformScalarPriceTimeSpace hT s, ‖U‖ ≤ K ∧ ∀ j : ℤ, U.val j = m j := by
  let v (j : ℤ) (t : Θ) : H[j] :=
    boundedRealLpMultiplier (hm t).aestronglyMeasurable (ae_of_all _ (hb t)) (v₀ j t)
  have he (j k : ℤ) (t : Θ) :
      cirEnergyPivot_changeCenter (zero_lt_one.trans hν) hr heavy j k (v j t) = v k t := by
    unfold v
    rw [cirEnergyPivot_changeCenter_boundedRealLpMultiplier hν hr heavy j k (b t) (hm t) (hb t),
      hPivot j k t]
  exact exists_cirUniformGammaMomentTraceAssembly hν hr hT heavy s
    (cirGammaFactorMoment_memLp hν hr).1 v he m hK hNorm hValue

/-- The gamma integral uses the original pivot representative at almost
every price, including when that pivot has the heavy factor weight. -/
theorem cirPivotFactorPairing_marked_ae (j : ℤ) (b : ℝ × ℝ → ℝ)
    (hm : Measurable b) {C : ℝ} (hb : ∀ z, ‖b z‖ ≤ C) (v : H[j]) :
    M[j] (boundedRealLpMultiplier hm.aestronglyMeasurable (ae_of_all _ hb) v) =ᵐ[volume]
      fun x => ∫ y, (rate*y/ν)*b (x,y)*v (x,y) ∂gammaMeasure ν rate := by
  let _ : IsProbabilityMeasure (gammaMeasure ν rate) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hac : volume ≪ volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j) :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j z)).ne')
  have ha := Measure.ae_ae_of_ae_prod
    ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j : ℝ) heavy)).ae_eq
      (boundedRealLpMultiplier_ae hm.aestronglyMeasurable (ae_of_all _ hb) v))
  refine hac.ae_eq ((cirPivotFactorPairing_ae hν hr heavy j
    (cirGammaFactorMoment_memLp hν hr).1 _).trans ?_)
  filter_upwards [ha] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy,mul_assoc]

/-- At every date, the scalar price representative of the assembled jet
is the physical marked factor integral for almost every price. -/
theorem scalarPriceRepresentative_ae_of_cirMarkedFactorMoment (hs : 2 ≤ s)
    (b : Θ → ℝ × ℝ → ℝ) (hm : ∀ t, Measurable (b t)) {C : ℝ} (hb : ∀ t z, ‖b t z‖ ≤ C)
    (u : cirUniformScalarPriceTimeSpace hT s) (j : ℤ) (t : Θ) (v : H[j])
    (he : ((u.val j).val.1 t).val 0 = M[j]
      (boundedRealLpMultiplier (hm t).aestronglyMeasurable (ae_of_all _ (hb t)) v)) :
    ∀ᵐ x : ℝ ∂volume, scalarPriceRepresentative hT hs u t x =
      ∫ y, (rate*y/ν)*b t (x,y)*v (x,y) ∂gammaMeasure ν rate := by
  have hu := scalarPriceRepresentative_ae hT hs u j t
  rw [he] at hu
  exact hu.trans (cirPivotFactorPairing_marked_ae hν hr heavy j (b t) (hm t) (hb t) v)

end DufetelleMath.MathematicalFinance
