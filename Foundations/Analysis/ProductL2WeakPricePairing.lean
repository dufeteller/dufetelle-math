/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2SectionIsometry
import Foundations.Analysis.LocallyIntegrableWeightedPrice

/-! Untwisted price tests of weighted joint fields through their Hilbert-valued sections. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

variable {β : Type*} [MeasurableSpace β] (γ : Measure β) [SFinite γ]
  [SecondCountableTopology (Lp ℝ 2 γ)]
variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)

local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "S" => productL2SectionLinearIsometry μ γ

include hw hp in
/-- The factor inner product of a joint field can be computed by testing its
actual representatives. A positive price weight preserves the ordinary price null sets. -/
theorem productL2Section_inner_ae (u : Lp ℝ 2 (Measure.prod μ γ)) (F : ℝ × β → ℝ)
    (hu : u =ᵐ[Measure.prod μ γ] F) (a : H) :
    (fun x => ⟪a,S u x⟫_ℝ) =ᵐ[volume] fun x => ∫ y, a y*F (x,y) ∂γ := by
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have he : ∀ᵐ x ∂μ, (fun y => u (x,y)) =ᵐ[γ] fun y => F (x,y) := Measure.ae_ae_of_ae_prod hu
  apply hAC.ae_le
  filter_upwards [productL2SectionLinearIsometry_apply_ae μ γ u,he] with x hx hF
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.trans hF] with y hy
  rw [Real.inner_apply,hy,mul_comm]

include hw hp in
/-- Fubini moves an ordinary compact price test of the section field to
one-dimensional price sections of the original joint field. -/
theorem integral_productL2Section_inner_mul (u : Lp ℝ 2 (Measure.prod μ γ)) (F : ℝ × β → ℝ)
    (hu : u =ᵐ[Measure.prod μ γ] F) (a : H) (φ : ℝ → ℝ)
    (hi : Integrable (fun z : ℝ × β => φ z.1*(a z.2*F z)) (volume.prod γ)) :
    (∫ x, ⟪a,S u x⟫_ℝ*φ x) = ∫ y, a y*(∫ x, F (x,y)*φ x) ∂γ := by
  let G (z : ℝ × β) := φ z.1*(a z.2*F z)
  calc
    _ = ∫ x, ∫ y, G (x,y) ∂γ := by
      apply integral_congr_ae
      filter_upwards [productL2Section_inner_ae γ hw hp u F hu a] with x hx
      change ⟪a,S u x⟫_ℝ*φ x = ∫ y, φ x*(a y*F (x,y)) ∂γ
      rw [hx,integral_const_mul,mul_comm]
    _ = ∫ z, G z ∂volume.prod γ := (integral_prod G hi).symm
    _ = ∫ y, ∫ x, G (x,y) ∂volume ∂γ := integral_prod_symm G hi
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      change φ x*(a y*F (x,y)) = a y*(F (x,y)*φ x)
      ring

end DufetelleMath.Analysis
