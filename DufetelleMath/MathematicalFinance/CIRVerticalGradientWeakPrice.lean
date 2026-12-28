/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative
import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The vertical CIR energy component commutes with weak price differentiation. -/

open Filter MeasureTheory
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

private noncomputable def verticalRootTest (φ : cirInteriorTests) : cirInteriorTests := by
  let f (z : ℝ × ℝ) := Real.sqrt z.2 * φ.val z
  have hs : tsupport f ⊆ tsupport φ.val := tsupport_mul_subset_right
  refine ⟨f,contDiff_iff_contDiffAt.mpr fun z => ?_,φ.prop.2.1.mul_left,hs.trans φ.prop.2.2⟩
  by_cases hz : z ∈ tsupport f
  · have hp : 0 < z.2 := φ.prop.2.2 (hs hz)
    exact (contDiff_snd.contDiffAt.sqrt hp.ne').mul φ.prop.1.contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

private noncomputable def verticalPartialTest (φ : cirInteriorTests) (a : ℝ × ℝ) :
    cirInteriorTests :=
  ⟨fun z => fderiv ℝ φ.val z a,
    (φ.prop.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const,
    φ.prop.2.1.fderiv_apply ℝ a,(tsupport_fderiv_apply_subset ℝ a).trans φ.prop.2.2⟩

private theorem verticalRootTest_price (φ : cirInteriorTests) (z : ℝ × ℝ) :
    fderiv ℝ (verticalRootTest φ).val z (1,0) = Real.sqrt z.2 * fderiv ℝ φ.val z (1,0) := by
  have hx (ψ : cirInteriorTests) :
      HasDerivAt (fun x => ψ.val (x,z.2)) (fderiv ℝ ψ.val z (1,0)) z.1 :=
    (ψ.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact (hx (verticalRootTest φ)).unique ((hx φ).const_mul (Real.sqrt z.2))

private theorem verticalPartialTest_swap (φ : cirInteriorTests) (a b z : ℝ × ℝ) :
    fderiv ℝ (verticalPartialTest φ a).val z b =
      fderiv ℝ (verticalPartialTest φ b).val z a := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ.val) := φ.prop.1.fderiv_right (by simp)
  have he (v w : ℝ × ℝ) : fderiv ℝ (verticalPartialTest φ v).val z w =
      fderiv ℝ (fderiv ℝ φ.val) z w v := by
    let P := ContinuousLinearMap.apply ℝ ℝ v
    have H := P.hasFDerivAt.comp z (hD.differentiable (by simp) z).hasFDerivAt
    exact DFunLike.congr_fun H.fderiv w
  rw [he,he]
  exact φ.prop.1.contDiffAt.isSymmSndFDerivAt (by simp) b a

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "ρ" => cirEnergyDensity ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "U" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "ν₀" => zero_lt_one.trans hν

include hν hr in
private theorem verticalGradient_pairing (u : V) (q : (ℝ × ℝ) → ℝ)
    (ψ : cirInteriorTests) (hψ : ∀ z, ψ.val z = Real.sqrt z.2 * q z) :
    (∫ z, Y u z * (q z / ρ z) ∂μ) =
      -(∫ z, U u z * (fderiv ℝ ψ.val z (0,1) / ρ z) ∂μ) := by
  refine Eq.trans ?_ (cirClosedEnergyGraph_price_factor_weak_pairings ν₀ hr j heavy ψ u).2
  apply integral_congr_ae
  filter_upwards [cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hz
  rw [hψ,mul_comm (Real.sqrt z.2),mul_div_mul_right _ _ (Real.sqrt_pos.mpr hz).ne']

/-- The factor in the vertical gradient is independent of price. In the
distributional identity transfer the factor to the compact test, then commute
the two smooth derivatives before integrating by parts in the factor again. -/
theorem cirVerticalGradient_hasWeakPriceDerivative (u v : V)
    (h : ∀ φ : cirInteriorTests, cirPriceValueTest ν₀ hr j heavy φ v =
      cirPriceWeakDerivativeTest ν₀ hr j heavy φ u) :
    cirFluxHasWeakPriceDerivative j heavy (Y u) (Y v) := by
  intro φ
  let ψ := verticalRootTest φ
  let χ := verticalPartialTest ψ (0,1)
  let η := verticalPartialTest ψ (1,0)
  have he := h χ
  change cirFluxWeakTest hν hr j heavy χ (U v) =
    cirFluxNegativePriceTest hν hr j heavy χ (U u) at he
  rw [cirFluxWeakTest_apply,cirFluxNegativePriceTest_apply] at he
  rw [verticalGradient_pairing hν hr j heavy v φ.val ψ (fun _ => rfl),
    verticalGradient_pairing hν hr j heavy u (fun z => fderiv ℝ φ.val z (1,0)) η
      (verticalRootTest_price φ),neg_inj]
  refine he.trans (congrArg Neg.neg ?_)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  exact congrArg (fun w : ℝ => U u z * (w / ρ z)) (verticalPartialTest_swap ψ (0,1) (1,0) z)

end DufetelleMath.MathematicalFinance
