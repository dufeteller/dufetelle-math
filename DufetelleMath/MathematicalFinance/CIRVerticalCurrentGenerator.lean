/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREulerFactorAdjoint
import DufetelleMath.MathematicalFinance.CIRFrozenSpatialIntegrand
import DufetelleMath.MathematicalFinance.CIRPerturbedDirectionRead
import DufetelleMath.MathematicalFinance.CIRFactorSquare
import DufetelleMath.MathematicalFinance.CIRVerticalJet

/-! The vertical current tested against the physical generator. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "X" => (Z → ℝ)
local notation "dy" => cirFactorPartial
local notation "D" => cirFactorDirections T
local notation "E" => cirFactorDirectionE
local notation "G" => cirFactorDirectionD
local notation "Q[" ξ "," p "," s "]" => cirFactorDiffusionIncrement ξ (E p) s

/-- The factor-square direction supplies both bounded multipliers on the whole
line, with the Euler derivative interpreted at the origin as well. -/
theorem cirFactorDiffusionIncrement_euler (ξ : ℝ) (p : D) (s : Θ) :
    IsCIRBoundedMultiplier Q[ξ,p,s] ∧ ContDiffOn ℝ ∞ Q[ξ,p,s] (Ioi 0) ∧
    IsCIRBoundedMultiplier (fun y => y * deriv Q[ξ,p,s] y) := by
  let a := cirFactorSquare ξ p
  have he : Q[ξ,p,s] = fun y => 2 * E a s y := by
    funext y
    unfold a cirFactorDiffusionIncrement
    rw [cirFactorSquare_E]
    ring
  have hD : (fun y => y * deriv Q[ξ,p,s] y) = fun y => 2 * G a s y := by
    funext y
    rw [he,deriv_const_mul_field,cirFactorDirectionD_eq,mul_left_comm]
  have hs : Measurable (fun y : ℝ => (s,y)) := measurable_const.prodMk measurable_id
  have hE : IsCIRBoundedMultiplier (E a s) :=
    ⟨(cirFactorDirectionE_jointlyMeasurable a).comp hs,‖a‖,norm_nonneg _,cirFactorDirectionE_bound a s⟩
  have hG : IsCIRBoundedMultiplier (G a s) :=
    ⟨(cirFactorDirectionD_jointlyMeasurable a).comp hs,‖a‖,norm_nonneg _,cirFactorDirectionD_bound a s⟩
  rw [hD,he]
  exact ⟨(IsCIRBoundedMultiplier.const 2).mul hE,
    contDiffOn_const.mul ((cirFactorDirections_spec a).1.smooth s),
    (IsCIRBoundedMultiplier.const 2).mul hG⟩

private theorem verticalCurrent_algebra (y A p dp b u v F d e : ℝ) (hy : 0 < y) :
    (p/2*v + (A*p/2+y*dp/2-(1+y)*b)/Real.sqrt y*u) * (Real.sqrt y*(F*d)) +
      u * (F*((1+y)*b*d + y*p/2*e)) =
    u * (A*(p*(F/2*d)) + (y*dp)*(F/2*d) + y*(p*(F/2*e))) +
      v * (Real.sqrt y*(p*(F/2*d))) := by
  rw [add_mul, mul_mul_mul_comm (_ / Real.sqrt y) u (Real.sqrt y),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hy).ne']
  ring

/-- Subtracting the integrable tested flux from a zero-integral adjoint
recovers both integrability and the sign of the physical increment. -/
theorem cirGeneratorIncrement_integral {α : Type} [MeasurableSpace α] {m : Measure α}
    {a b d : α → ℝ} (ha : Integrable a m)
    (hd : Integrable d m ∧ (∫ z, d z ∂m) = 0)
    (he : ∀ᵐ z ∂m, a z + b z = d z) :
    Integrable b m ∧ (∫ z, a z ∂m) = -(∫ z, b z ∂m) := by
  have hb : Integrable b m := (hd.1.sub ha).congr (he.mono fun z hz => by
    change d z - a z = b z
    rw [← hz,add_sub_cancel_left])
  refine ⟨hb,eq_neg_iff_add_eq_zero.mpr ?_⟩
  rw [← integral_add ha hb]
  exact (integral_congr_ae he).trans hd.2

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] (hT : 0 ≤ T)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "r[" t "]" => projIcc 0 T hT t

/-- The additional physical factor drift and half the variance increment
applied to the first and second factor derivatives of the test. -/
noncomputable def cirVerticalGeneratorIncrement (ξ : ℝ) (p : D) (t : ℝ) (φ : X) (z : Z) :=
  (1+z.2) * cirFactorDirectionB p r[t] z.2 * dy φ z +
    z.2 * Q[ξ,p,r[t]] z.2 / 2 * dy (dy φ) z

include hν hr in
private theorem verticalCurrent_adjoint (ξ : ℝ) (p : D) (s : Θ) (u : V)
    {F : ℝ → ℝ} {φ : X} (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ) :
    let A := cirFactorEulerAdjointSum j u (fun z => F z.1/2 * dy φ z)
      (fun z => F z.1/2 * dy (dy φ) z) Q[ξ,p,s]
    Integrable A μ ∧ (∫ z, A z ∂μ) = 0 := by
  intro A
  obtain ⟨hp,hsm,hD⟩ := cirFactorDiffusionIncrement_euler ξ p s
  have h := hF.div_const 2
  have hf := hφ.factor.weight h
  have hg := hφ.factor.factor.weight h
  refine cirFactorAdjointSum_euler hν hr j u _ _ hf.1.continuous hg.1.continuous hf.2 hg.2
    (fun x => ?_) (fun x y => ?_) Q[ξ,p,s] hp hsm hD
  · exact hf.1.comp (contDiff_const.prodMk contDiff_id)
  · exact (hφ.factor.factor_slice x y).const_mul (F x / 2)

/-- The normalized vertical load acts as the negative generator increment
on the very same state. The identity includes tests meeting the factor boundary. -/
theorem cirVerticalCurrent_generator (ξ : ℝ) (p : D) (t : ℝ) (u v : V) (L : B) (f : H × H)
    {F : ℝ → ℝ} {φ : X} (hF : ContDiff ℝ ∞ F) (hφ : IsCIRGeneratorTest φ)
    (hv : IsCIRGeneratorProbe j F φ v)
    (hf : f.1 = 0 ∧ f.2 =ᵐ[μ] fun z =>
      cirVerticalCurrentValue ν rate hT ξ (E p) (cirFactorDirectionB p) t z (S[0] u z) (S[2] u z)) :
    Integrable (fun z => S[0] u z * (F z.1 * cirVerticalGeneratorIncrement hT ξ p t φ z)) μ ∧
      cirPhysicalFluxPairSource hν hr j false L 0 f v =
        -(∫ z, S[0] u z * (F z.1 * cirVerticalGeneratorIncrement hT ξ p t φ z) ∂μ) := by
  let a (z : Z) := f.2 z * S[2] v z
  have he : cirPhysicalFluxPairSource hν hr j false L 0 f v = ∫ z, a z ∂μ := by
    refine (cirPhysicalFluxPairSource_light_integral hν hr j L f v).trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with z hz
    rw [hf.1,hz,Pi.zero_apply,zero_mul,zero_add]
  rw [he]
  have ha : Integrable a μ := (Lp.memLp f.2).integrable_mul (Lp.memLp (S[2] v))
  refine cirGeneratorIncrement_integral ha (verticalCurrent_adjoint hν hr j ξ p r[t] u hF hφ) ?_
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j false,hv,hf.2]
    with z hz hV hF₂
  unfold a
  rw [hF₂,hV.2.2]
  exact verticalCurrent_algebra z.2 (ν-rate*z.2) (Q[ξ,p,r[t]] z.2) (deriv Q[ξ,p,r[t]] z.2)
    (cirFactorDirectionB p r[t] z.2) (S[0] u z) (S[2] u z) (F z.1) (dy φ z) (dy (dy φ) z) hz

end DufetelleMath.MathematicalFinance
