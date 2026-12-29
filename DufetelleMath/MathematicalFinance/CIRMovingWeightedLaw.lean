/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRealizedPath
import DufetelleMath.MathematicalFinance.CIRMovingHorizontalGradient
import DufetelleMath.MathematicalFinance.CIRRegularReference

/-! Finite reference measures for the conjugated evolution and the physical density. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "μ₀" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "P[" b "]" => cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)
local notation "D[" α "," ha "]" => cirPivotInverseTilt hν (rate:=rate) 0 false α ha

/-- Reference for a conjugated density. Its total mass need not be one. -/
noncomputable def cirMovingWeightedLaw (ν rate b α : ℝ) : Measure State :=
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (Real.exp ((-α/2)*z.2)))

local notation "Q[" b "," α "]" => cirMovingWeightedLaw ν rate b α
variable {b α : ℝ}

include hν hr in
theorem cirMovingWeightedLaw_pivot (hb : 1 ≤ b) (ha : 0 ≤ α) :
    Q[b,α] ≪ μ₀ ∧ IsFiniteMeasure Q[b,α] ∧ ∃ L : H →L[ℝ] ℝ, ∀ v : H,
      Integrable (fun z => v z) Q[b,α] ∧ L v = ∫ z, v z ∂Q[b,α] := by
  let t : Icc (0:ℝ) 0 := ⟨0,le_rfl,le_rfl⟩
  have hp := isCIRRegularReference_stationary hν hr 0 hb
  obtain ⟨hac,e,he,hL⟩ := hp.pivotData hν hr
  obtain ⟨L,hℓ⟩ := hL t
  have h₀ : P[b] ≪ μ₀ := hac t
  let f (z : State) := Real.exp ((-α/2)*z.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hi (v : H) : Integrable (fun z => f z * v z) P[b] :=
    (hℓ (D[α,ha] v)).1.congr (h₀.ae_eq (cirPivotInverseTilt_ae hν 0 false α ha v))
  have hm : Integrable f P[b] := by
    refine (hi e).congr ?_
    filter_upwards [h₀.ae_eq he] with z hz
    rw [hz,mul_one]
  refine ⟨(withDensity_absolutelyContinuous _ _).trans h₀,
    isFiniteMeasure_withDensity_ofReal hm.2,L.comp D[α,ha],?_⟩
  intro v
  have ht := ae_of_all P[b] fun z => ENNReal.ofReal_lt_top (r:=f z)
  have heq : (fun z => (ENNReal.ofReal (f z)).toReal • v z) =ᵐ[P[b]] D[α,ha] v := by
    filter_upwards [h₀.ae_eq (cirPivotInverseTilt_ae hν 0 false α ha v)] with z hz
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    exact hz.symm
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal ht).mpr
      ((hℓ (D[α,ha] v)).1.congr heq.symm)
  · unfold cirMovingWeightedLaw
    rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal ht]
    exact (hℓ (D[α,ha] v)).2.trans (integral_congr_ae heq.symm)

include hν hr in
/-- Moving a nonnegative exponential between density and reference
preserves the whole measure, even for signed representatives under ofReal. -/
theorem cirMovingWeightedLaw_density (hb : 1 ≤ b) (ha : 0 ≤ α) (v : H) :
    (Q[b,α]).withDensity (fun z => ENNReal.ofReal (v z)) =
      (P[b]).withDensity (fun z => ENNReal.ofReal (D[α,ha] v z)) := by
  have hp := isCIRRegularReference_stationary hν hr 0 hb
  have h₀ : P[b] ≪ μ₀ := (hp.pivotData hν hr).1 ⟨0,le_rfl,le_rfl⟩
  have hf : Measurable (fun z : State => ENNReal.ofReal (Real.exp ((-α/2)*z.2))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  unfold cirMovingWeightedLaw
  rw [← withDensity_mul _ hf (Lp.stronglyMeasurable v).measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [h₀.ae_eq (cirPivotInverseTilt_ae hν 0 false α ha v)] with z hz
  rw [hz,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

end DufetelleMath.MathematicalFinance
