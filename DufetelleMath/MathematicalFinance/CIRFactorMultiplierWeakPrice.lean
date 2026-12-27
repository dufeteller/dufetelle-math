/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Factor multipliers and addition for weak price derivatives in either CIR pivot. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem exists_cirInteriorTest_factorMul_price (a : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioi 0)) (φ : cirInteriorTests) :
    ∃ ψ : cirInteriorTests, (∀ z, ψ.val z = a z.2 * φ.val z) ∧
      ∀ z, fderiv ℝ ψ.val z (1,0) = a z.2 * fderiv ℝ φ.val z (1,0) := by
  have hs : ContDiff ℝ ∞ (fun z => a z.2 * φ.val z) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport φ.val
    · have hp : z.2 ∈ Ioi (0 : ℝ) := φ.prop.2.2 hz
      have h := (ha z.2 hp).contDiffAt (isOpen_Ioi.mem_nhds hp)
      exact (h.comp z contDiffAt_snd).mul φ.prop.1.contDiffAt
    · have he : (fun r => a r.2 * φ.val r) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ.val).isOpen_compl.mem_nhds hz] with r hr
        rw [image_eq_zero_of_notMem_tsupport hr, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq he
  let ψ : cirInteriorTests := ⟨fun z => a z.2 * φ.val z, hs, φ.prop.2.1.mul_left,
    tsupport_mul_subset_right.trans φ.prop.2.2⟩
  refine ⟨ψ, fun _ => rfl, ?_⟩
  intro z
  have hx (v : cirInteriorTests) : HasDerivAt (fun r => v.val (r,z.2))
      (fderiv ℝ v.val z (1,0)) z.1 :=
    (v.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact (hx ψ).unique ((hx φ).const_mul (a z.2))

variable {ν rate : ℝ}

/-- A factor multiplier smooth on the open half-line preserves the weak price derivative
whenever the two multiplied fields belong to the pivot. No bound at zero is needed. -/
theorem cirFluxHasWeakPriceDerivative_factorMul (_hν : 1 < ν) (_hr : 0 < rate)
    (j : ℝ) (heavy : Bool) {u v f g : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)}
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a (Ioi 0))
    (h : cirFluxHasWeakPriceDerivative j heavy u v)
    (hf : f =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => a z.2 * u z)
    (hg : g =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => a z.2 * v z) :
    cirFluxHasWeakPriceDerivative j heavy f g := by
  intro φ
  obtain ⟨ψ, he, hd⟩ := exists_cirInteriorTest_factorMul_price a ha φ
  refine Eq.trans ?_ ((h ψ).trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [hg] with z hz
    rw [hz, he, mul_div_assoc, mul_comm (a z.2) (v z), mul_assoc]
  · apply integral_congr_ae
    filter_upwards [hf] with z hz
    rw [hz, hd, mul_div_assoc, mul_comm (a z.2) (u z), mul_assoc]

/-- The weak price derivative is additive in either CIR pivot. -/
theorem cirFluxHasWeakPriceDerivative_add (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) {u₁ v₁ u₂ v₂ : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)}
    (h₁ : cirFluxHasWeakPriceDerivative j heavy u₁ v₁)
    (h₂ : cirFluxHasWeakPriceDerivative j heavy u₂ v₂) :
    cirFluxHasWeakPriceDerivative j heavy (u₁ + u₂) (v₁ + v₂) := by
  let _ : IsFiniteMeasure (cirEnergyMeasure ν rate j heavy) :=
    cirEnergyMeasure_finite (zero_lt_one.trans hν) hr j heavy
  intro φ
  rw [← cirFluxWeakTest_apply hν hr j heavy _ φ,
    ← cirFluxNegativePriceTest_apply hν hr j heavy _ φ, map_add, map_add,
    cirFluxWeakTest_apply, cirFluxWeakTest_apply, cirFluxNegativePriceTest_apply,
    cirFluxNegativePriceTest_apply, h₁ φ, h₂ φ]

end DufetelleMath.MathematicalFinance
