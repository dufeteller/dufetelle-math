/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankProfile
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms

/-! The conjugated section and its operator-norm dependence on the tilt
in the fixed price-factor pivots. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "σ" => (fun y : ℝ => if heavy then 1+y else 1)
local notation "τ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (σ y))
local notation "F" => cirMovingRankProfile ν rate
local notation "q" => zero_lt_one.trans hν
local notation "M[" b "," h "]" => memLp_cirMovingRankProfile q hr heavy b h

private theorem finite_section_weight : IsLocallyFiniteMeasure W :=
  IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)

include hν hr in
private theorem finite_section_factor : IsLocallyFiniteMeasure τ := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure q hr
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (show Continuous σ by cases heavy <;> simp <;> fun_prop)

/-- Lift a price profile with the half-tilted normalized square root.
The output always belongs to the fixed, unmodified energy pivot. -/
noncomputable def cirMovingRankSection (b : ℝ) (hb : b < rate) : Z →L[ℝ] H := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  exact productL2TensorRight W (M[b,hb])

local notation "L[" b "," h "]" => cirMovingRankSection hν hr j heavy b h

theorem cirMovingRankSection_ae (b : ℝ) (hb : b < rate) (f : Z) :
    L[b,hb] f =ᵐ[μ] fun z => f z.1 * F b z.2 := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  exact productL2TensorRight_ae W (M[b,hb]) f

theorem cirMovingRankSection_zero :
    L[0,hr] = cirRankOneFactorLift hν hr j heavy false := by
  ext1 f
  apply Lp.ext
  filter_upwards [cirMovingRankSection_ae hν hr j heavy 0 hr f,
    cirRankOneFactorLift_ae hν hr j heavy false f] with z h h'
  rw [h,h']
  simp [cirMovingRankProfile]

/-- The factor norm controls the gap between tensor sections on either
of the physical factor measures, independently of the price center. -/
theorem norm_cirFactorSection_sub_le [SFinite (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))]
    [SFinite ((gammaMeasure ν rate).withDensity
      (fun y => ENNReal.ofReal (if heavy then 1+y else 1)))]
    {a b : ℝ → ℝ} (ha : MemLp a 2 τ) (hb : MemLp b 2 τ) :
    ‖productL2TensorRight W ha - productL2TensorRight W hb‖ ≤ ‖(ha.sub hb).toLp (a-b)‖ := by
  let A := productL2TensorRight W ha
  let B := productL2TensorRight W hb
  have he : A - B = productL2TensorRight W (ha.sub hb) := by
    ext1 f
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (A f) (B f),productL2TensorRight_ae W ha f,
      productL2TensorRight_ae W hb f,productL2TensorRight_ae W (ha.sub hb) f] with z hs h₁ h₂ hd
    change (A f - B f) z = _
    change A f z = _ at h₁
    change B f z = _ at h₂
    refine Eq.trans ?_ hd.symm
    rw [hs,Pi.sub_apply,h₁,h₂,Pi.sub_apply,mul_sub]
  change ‖A-B‖ ≤ _
  rw [he]
  exact norm_productL2TensorRight_le W (ha.sub hb)

/-- A common Lipschitz bound over all price bands for a fixed choice
of the light or heavy pivot. -/
theorem norm_cirMovingRankSection_sub_le {b c : ℝ} (hb : b ≤ rate/4) (hc : c ≤ rate/4) :
    ‖L[b,by linarith] - L[c,by linarith]‖ ≤
      |b-c| * cirRankProfileCost (memLp_cirRankProfileEnvelope q hr heavy) := by
  let _ := finite_section_weight j
  let _ := finite_section_factor hν hr heavy
  have hb' : b < rate := by linarith
  have hc' : c < rate := by linarith
  let hb₁ := M[b,hb']
  let hc₁ := M[c,hc']
  have hn : ∀ᵐ y ∂τ, 0 ≤ y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_nonneg_gammaMeasure ν rate)
  exact (norm_cirFactorSection_sub_le j heavy hb₁ hc₁).trans
    (norm_cirMovingRankProfile_sub_le hn (memLp_cirRankProfileEnvelope q hr heavy) hb hc hb₁ hc₁)

end DufetelleMath.MathematicalFinance
