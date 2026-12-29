/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingBandForward

/-! Stationary mass and compact generator probes in the central light band. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate b : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "f" => cirStationaryMassPriceProfile b
local notation "Gen[" ξ "," A "," C "]" => IsCIRMovingBandGenerator hν hr j ξ A C f

/-- A common spatial probe reads mass for every set of frozen coefficients. -/
theorem exists_cirMovingMassProbe (hj : j = 0) (hb : 1 ≤ b) :
    ∃ w : V, (∀ᵐ z ∂μe, S w z = f z.1) ∧
      ∀ (ξ : ℝ) (A C : ℝ → ℝ) (u : V) (du : Y), Gen[ξ,A,C] u du → du w = 0 := by
  subst j
  obtain ⟨B,_,hB⟩ := exists_cirStationaryMassPriceProfile_bound hb
  obtain ⟨w,_,hw⟩ := exists_cirMassTestCurve hν hr (le_refl (0:ℝ)) (fun _ => f)
    (fun _ _ => contDiff_cirStationaryMassPriceProfile b) (fun _ _ => hB)
    (fun _ => continuousOn_const) (fun _ => continuousOn_const)
  have he := hw 0 ⟨le_rfl,le_rfl⟩
  refine ⟨w 0,he.1,?_⟩
  intro ξ A C u du hu
  have hh := cirMovingBandGenerator_zero hν hr ξ A C f u du hu
  obtain ⟨v,hv,hm⟩ := IsCIRGeneratorEquationAt.mass hν hr hh (w 0) he.1 he.2.1 he.2.2
  have hz : v = 0 := by
    refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (cirEnergyMeasure ν rate 0 false)).symm)
    filter_upwards [hv] with z h
    simpa using h
  rw [hz,inner_zero_right] at hm
  exact neg_eq_zero.mp hm.symm

/-- A common price-factor probe reads the generator for any physical
state satisfying the spatial identity. -/
theorem exists_cirMovingGeneratorProbe (hj : j = 0) (hb : 1 ≤ b)
    (φ : ℝ × ℝ → ℝ) (hφ : IsCIRGeneratorTest φ) :
    ∃ v : V, (∀ᵐ z ∂μe, S v z = f z.1 * φ z) ∧
      ∀ (ξ : ℝ) (A C : ℝ → ℝ) (u : V) (du : Y), Gen[ξ,A,C] u du →
        du v = ∫ z, S u z * (f z.1 * cirPhysicalSpatialGenerator ν rate ξ A C φ z) ∂μe := by
  subst j
  obtain ⟨B,_,hB⟩ := exists_cirStationaryMassPriceProfile_bound hb
  obtain ⟨w,v,_,_,hw⟩ := exists_cirJointGeneratorTestCurve hν hr (le_refl (0:ℝ)) (fun _ => f)
    (fun _ _ => contDiff_cirStationaryMassPriceProfile b) (fun _ _ => hB)
    (fun _ => continuousOn_const) (fun _ => continuousOn_const) φ hφ
  have he := hw 0 ⟨le_rfl,le_rfl⟩
  refine ⟨v 0,he.2.mono fun _ h => h.1,?_⟩
  intro ξ A C u du hu
  have hh := cirMovingBandGenerator_zero hν hr ξ A C f u du hu
  obtain ⟨_,W,_,hW,hm⟩ := IsCIRGeneratorEquationAt.pair hν hr (w 0) (v 0) hφ
    (contDiff_cirStationaryMassPriceProfile b) he.1 he.2 hh
  have hz : W = 0 := by
    refine Lp.ext (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (cirEnergyMeasure ν rate 0 false)).symm)
    filter_upwards [hW] with z h
    simpa using h
  rw [hz,inner_zero_right] at hm
  exact (sub_eq_zero.mp hm.symm).symm

end DufetelleMath.MathematicalFinance
