/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProductL2WeakPricePairing
import Foundations.Analysis.WeightedHilbertPriceSobolevBand

/-! Smooth compact joint price jets give genuine Sobolev jets of the factor sections. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
  (γ : Measure β) [IsFiniteMeasure γ] [SecondCountableTopology (Lp ℝ 2 γ)]
variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)

local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 γ : Type _)
local notation "S" => productL2SectionLinearIsometry μ γ

omit [SecondCountableTopology (Lp ℝ 2 γ)] in
private theorem integrable_product_price_test_mul (F : ℝ × β → ℝ) (hF : Continuous F)
    (hFC : HasCompactSupport F) (a : H) (φ : ℝ → ℝ) (hφ : Continuous φ) (hφC : HasCompactSupport φ) :
    Integrable (fun z : ℝ × β => φ z.1*(a z.2*F z)) (volume.prod γ) := by
  obtain ⟨C,hC⟩ := hFC.isCompact.exists_bound_of_continuousOn hF.continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hB (z : ℝ × β) : ‖F z‖ ≤ M := by
    by_cases hz : z ∈ tsupport F
    · exact (hC z hz).trans (le_max_left _ _)
    · have hZero : F z = 0 := Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))
      simpa only [hZero,norm_zero] using hM
  have hA := (Lp.memLp a).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hφI : Integrable φ volume := hφ.integrable_of_hasCompactSupport hφC
  have hI := (hφI.norm.mul_prod hA.norm).const_mul M
  have hQ : Measure.QuasiMeasurePreserving Prod.snd ((volume : Measure ℝ).prod γ) γ :=
    Measure.quasiMeasurePreserving_snd
  have ha := (Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving hQ
  refine hI.mono' (((hφ.measurable.comp measurable_fst).aestronglyMeasurable).mul
    (ha.mul hF.measurable.aestronglyMeasurable)) (ae_of_all _ fun z => ?_)
  calc
    ‖φ z.1*(a z.2*F z)‖ = ‖F z‖*(‖φ z.1‖*‖a z.2‖) := by simp only [norm_mul]; ring
    _ ≤ M*(‖φ z.1‖*‖a z.2‖) := mul_le_mul_of_nonneg_right (hB z) (by positivity)

omit [MeasurableSpace β] [BorelSpace β] in
private theorem smooth_price_section_weak_test (F G : ℝ × β → ℝ) (hG : Continuous G)
    (hDeriv : ∀ x y, HasDerivAt (fun s => F (s,y)) (G (x,y)) x)
    (y : β) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, G (x,y)*φ x) = -(∫ x, F (x,y)*deriv φ x) := by
  have hCont : ContDiff ℝ 1 (fun x => F (x,y)) := by
    apply contDiff_one_iff_deriv.2
    refine ⟨fun x => (hDeriv x y).differentiableAt,?_⟩
    exact (hG.comp (continuous_id.prodMk continuous_const)).congr (fun x => (hDeriv x y).deriv.symm)
  have hEq : ∀ᵐ x ∂volume, deriv (fun s => F (s,y)) x = G (x,y) :=
    ae_of_all _ fun x => (hDeriv x y).deriv
  exact LSV.ac_weak_derivative_test (fun _ _ => hCont.contDiffOn.absolutelyContinuousOnInterval) hEq φ hφ hφC

include hw hp in
/-- Sectioning a smooth compact joint field and its price derivative produces
an element of the weighted Hilbert-valued price Sobolev graph. -/
theorem productL2Section_mem_weightedHilbertPriceSobolevGraph
    (u v : Lp ℝ 2 (Measure.prod μ γ)) (F G : ℝ × β → ℝ)
    (hu : u =ᵐ[Measure.prod μ γ] F) (hv : v =ᵐ[Measure.prod μ γ] G)
    (hF : Continuous F) (hG : Continuous G) (hFC : HasCompactSupport F) (hGC : HasCompactSupport G)
    (hDeriv : ∀ x y, HasDerivAt (fun s => F (s,y)) (G (x,y)) x) :
    (S u,S v) ∈ weightedHilbertPriceSobolevGraph hw hp := by
  apply mem_weightedHilbertPriceSobolevGraph_of_weakTests hw hp
  intro a φ hφ hφC
  have hφd := hφ.continuous_deriv (by norm_num)
  rw [integral_productL2Section_inner_mul γ hw hp v G hv a φ
    (integrable_product_price_test_mul γ G hG hGC a φ hφ.continuous hφC),
    integral_productL2Section_inner_mul γ hw hp u F hu a (deriv φ)
      (integrable_product_price_test_mul γ F hF hFC a (deriv φ) hφd hφC.deriv),← integral_neg]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [smooth_price_section_weak_test F G hG hDeriv y φ hφ hφC,mul_neg]

end DufetelleMath.Analysis
