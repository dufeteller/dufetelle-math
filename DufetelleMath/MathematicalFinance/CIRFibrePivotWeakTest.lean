/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointBochnerFluxWeakTests
import DufetelleMath.MathematicalFinance.CIRProductPivotSectionPriceShift
import Foundations.Analysis.WeightedScalarPriceJet

/-! Compact tests of the full physical CIR pivot from the factor-valued price derivative. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "w" => cirPriceBandWeight j
local notation "μx" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "U" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp ℝ 2 μx : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "ν₀" => zero_lt_one.trans hν
local notation "P" => fun d : ℝ => cirPriceShiftLp (E := ℝ) ν₀ hr j d heavy

private theorem fibrePriceWeight_continuous : Continuous w := by unfold cirPriceBandWeight; fun_prop

private theorem fibrePriceWeight_pos (x : ℝ) : 0 < w x := Real.exp_pos _

private theorem fibrePriceWeight_ac : volume ≪ μx :=
  withDensity_absolutelyContinuous' (fibrePriceWeight_continuous j).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (fibrePriceWeight_pos j x)).ne')

private noncomputable def fibreSectionScalar (a : H) : U →L[ℝ] W :=
  ((innerSL ℝ a).compLpL 2 μx).comp (S).toContinuousLinearMap

private noncomputable def fibrePricePairing (φ : ScalarPriceTest) : W →L[ℝ] ℝ :=
  (exists_weightedPriceTestPairing (fibrePriceWeight_continuous j) (fibrePriceWeight_pos j)
    φ.prop.1.continuous φ.prop.2).choose

local notation "M" => fibreSectionScalar hν hr j heavy
local notation "L" => fibrePricePairing j

private theorem fibrePricePairing_apply (φ : ScalarPriceTest) (f : W) :
    L φ f = ∫ x, f x*φ.val x :=
  (exists_weightedPriceTestPairing (fibrePriceWeight_continuous j) (fibrePriceWeight_pos j)
    φ.prop.1.continuous φ.prop.2).choose_spec f

private theorem fibreSectionScalar_ae (a : H) (u : U) :
    M a u =ᵐ[volume] fun x => ⟪a,S u x⟫_ℝ :=
  (fibrePriceWeight_ac j).ae_eq ((innerSL ℝ a).coeFn_compLpL (S u))

private theorem fibreSectionScalar_priceShift (a : H) (u : U) (t : ℝ) :
    M a (P t u) =ᵐ[volume] fun x => ⟪a,S u (x+t)⟫_ℝ :=
  (fibreSectionScalar_ae hν hr j heavy a (P t u)).trans
    (((fibrePriceWeight_ac j).ae_eq (cirProductPivotSections_priceShift_ae hν hr j heavy t u)).mono
      fun _ e => congrArg (fun z : H => ⟪a,z⟫_ℝ) e)

private theorem fibreSectionScalar_priceShift_ae (a : H) (u : U) (t : ℝ) :
    M a (P t u) =ᵐ[μx] fun x => M a u (x+t) := by
  have hac : μx ≪ volume := withDensity_absolutelyContinuous _ _
  have he : ∀ᵐ x ∂volume, M a u (x+t) = ⟪a,S u (x+t)⟫_ℝ :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae (fibreSectionScalar_ae hν hr j heavy a u)
  exact hac.ae_eq ((fibreSectionScalar_priceShift hν hr j heavy a u t).trans (EventuallyEq.symm he))

private theorem fibreSectionScalar_shift_pairing (a : H) (u : U) (t : ℝ) (φ : ℝ → ℝ) :
    (∫ x, M a (P t u) x*φ x) = ∫ x, ⟪a,S u x⟫_ℝ*φ (x-t) := by
  have h := fibreSectionScalar_priceShift hν hr j heavy a u t
  refine (integral_congr_ae (h.mono fun x hx => congrArg (·*φ x) hx)).trans ?_
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun x : ℝ => ⟪a,S u x⟫_ℝ*φ (x-t)) t)

/-- Scalar price tests in all fibre directions separate the physical pivot. -/
private theorem fibreSectionScalar_separates (u : U)
    (h : ∀ a : H, ∀ φ : ScalarPriceTest, L φ (M a u) = 0) : u = 0 := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  have hscalar (a : H) : ∀ᵐ x ∂volume, M a u x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrable_of_memLp_priceDensity (fibrePriceWeight_continuous j)
        (fibrePriceWeight_pos j) (Lp.memLp (M a u))) ?_
    intro φ hφ hφC
    have e := (fibrePricePairing_apply j ⟨φ,hφ,hφC⟩ (M a u)).symm.trans (h a ⟨φ,hφ,hφC⟩)
    simpa only [smul_eq_mul,mul_comm (φ _)] using e
  let C (a : H) := {y : H | ⟪a,y⟫_ℝ = 0}
  have hc (a : H) : IsClosed (C a) :=
    isClosed_eq ((innerSL ℝ a).continuous) continuous_const
  have ht (a : H) : ∀ᵐ x ∂volume, S u x ∈ C a :=
    ((fibreSectionScalar_ae hν hr j heavy a u).symm.trans (show M a u =ᵐ[volume] fun _ => 0 from hscalar a))
  have hz : S u =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ae_forall_mem_of_isClosed (S u) C hc ht] with x hx
    exact inner_self_eq_zero.mp (hx (S u x))
  have hac : μx ≪ volume := withDensity_absolutelyContinuous _ _
  apply (S).injective
  rw [map_zero]
  exact Lp.ext ((hac.ae_eq hz).trans (Lp.coeFn_zero H 2 μx).symm)

private theorem fibreSectionScalar_shift_derivative (u v : U)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,S v x⟫_ℝ*φ x) = -(∫ x, ⟪a,S u x⟫_ℝ*deriv φ x))
    (a : H) (φ : ScalarPriceTest) (t : ℝ) :
    L φ (M a (P t v)) = (∫ x, M a (P t u) x*(-deriv φ.val x)) := by
  let ψ := fun x : ℝ => φ.val (x-t)
  have hψ : ContDiff ℝ ∞ ψ := φ.prop.1.comp (contDiff_id.sub contDiff_const)
  have hC : HasCompactSupport ψ := φ.prop.2.comp_homeomorph (Homeomorph.addRight (-t))
  rw [fibrePricePairing_apply,fibreSectionScalar_shift_pairing,h a ψ hψ hC,
    fibreSectionScalar_shift_pairing,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only [ψ]
    rw [deriv_comp_sub_const,mul_neg])

private theorem fibreSectionScalar_derivWithin (u v : U)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,S v x⟫_ℝ*φ x) = -(∫ x, ⟪a,S u x⟫_ℝ*deriv φ x))
    (a : H) (φ : ScalarPriceTest) (t : ℝ) :
    HasDerivWithinAt (fun s => L φ (M a (P s u))) (L φ (M a (P t v))) (Ioi t) t := by
  have hδ : Tendsto (fun s : ℝ => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun s : ℝ => s-t) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show t < s from hs)
  have hd := tendsto_weightedPricePairing_forwardDifference (fibrePriceWeight_continuous j)
    (fibrePriceWeight_pos j) (fun d => M a (P d (P t u))) (M a (P t u))
    (fibreSectionScalar_priceShift_ae hν hr j heavy a (P t u)) φ.prop.1 φ.prop.2
    (L φ) (fibrePricePairing_apply j φ)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t),
    fibreSectionScalar_shift_derivative hν hr j heavy u v h a φ t]
  refine (hd.comp hδ).congr fun s => ?_
  have hAdd : P (s-t) (P t u) = P s u := by
    have he : cirPriceShiftLp ν₀ hr j ((s-t)+t) heavy =
        (P (s-t)).comp (P t) := cirPriceShiftLp_add ν₀ hr j heavy (s-t) t
    rw [sub_add_cancel] at he
    exact (DFunLike.congr_fun he u).symm
  change L φ ((s-t)⁻¹ • (M a (P (s-t) (P t u))-M a (P t u))) = _
  rw [hAdd,slope_def_module,map_smul,map_sub]

/-- The factor-valued weak derivative is the strong derivative of horizontal
translations in the physical pivot, at either weight. -/
theorem hasDerivAt_cirFluxPriceOrbit_of_fibreWeakTests (u v : U)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,S v x⟫_ℝ*φ x) = -(∫ x, ⟪a,S u x⟫_ℝ*deriv φ x)) :
    HasDerivAt (fun t : ℝ => P t u) v 0 := by
  let f (t : ℝ) := P t u
  let g (t : ℝ) := P t v
  let A (p : H × ScalarPriceTest) := (L p.2).comp (M p.1)
  have hf : Continuous f := continuous_cirFluxPriceOrbit hν hr j heavy u
  have hg : Continuous g := continuous_cirFluxPriceOrbit hν hr j heavy v
  have hSep (z : U) (hz : ∀ p, A p z = 0) : z = 0 :=
    fibreSectionScalar_separates hν hr j heavy z (fun a φ => hz (a,φ))
  have hInt (a b : ℝ) (hab : a ≤ b) : f b - f a = ∫ t in a..b, g t :=
    eq_integral_of_scalar_right_derivatives f g A hSep hab hf.continuousOn hg.continuousOn
      (fun p t _ => fibreSectionScalar_derivWithin hν hr j heavy u v h p.1 p.2 t)
  have he : (fun t => (∫ s in 0..t, g s)+f 0) = f := by
    funext t
    apply eq_sub_iff_add_eq.mp
    rcases le_total 0 t with ht | ht
    · exact (hInt 0 t ht).symm
    · rw [intervalIntegral.integral_symm,← hInt t 0 ht,neg_sub]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).add_const (f 0)
  have hg₀ : g 0 = v := DFunLike.congr_fun (cirPriceShiftLp_zero ν₀ hr j heavy) v
  rw [hg₀,he] at hd
  exact hd

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

/-- Scalar price tests in the fibre imply all compact interior weak derivative
tests of the two-variable physical flux, with the original normalization. -/
theorem cirFluxWeakTest_of_fibreWeakTests (u v : U)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,S v x⟫_ℝ*φ x) = -(∫ x, ⟪a,S u x⟫_ℝ*deriv φ x))
    (ψ : cirInteriorTests) :
    cirFluxWeakTest hν hr j heavy ψ v = cirFluxNegativePriceTest hν hr j heavy ψ u := by
  let A := cirFluxWeakTest hν hr j heavy ψ
  let D := cirFluxNegativePriceTest hν hr j heavy ψ
  have hd := hasDerivAt_cirFluxPriceOrbit_of_fibreWeakTests hν hr j heavy u v h
  have h₀ : P 0 u = u := DFunLike.congr_fun (cirPriceShiftLp_zero ν₀ hr j heavy) u
  have hs : Tendsto (fun d : ℝ => d⁻¹ • (P d u - u)) (𝓝[>] 0) (𝓝 v) := by
    simpa only [zero_add,h₀] using hd.tendsto_slope_zero_right
  have ht : Tendsto (fun d : ℝ => A (d⁻¹ • (P d u - u))) (𝓝[>] 0) (𝓝 (D u)) := by
    have e : D u = ∫ z, u z*((-fderiv ℝ ψ.val z (1,0))/cirEnergyDensity ν rate j heavy z) ∂μ := by
      rw [cirFluxNegativePriceTest_apply,← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [neg_div,mul_neg])
    rw [e]
    exact (tendsto_cirPriceShift_difference_pairing ν₀ hr j heavy u ψ).congr
      fun d => (cirFluxWeakTest_apply hν hr j heavy _ ψ).symm
  exact tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hs) ht

/-- Weak differentiability of the fibre sections suffices for the distributional
price derivative used by the physical flux space. -/
theorem cirFluxHasWeakPriceDerivative_of_fibreWeakTests (u v : U)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,S v x⟫_ℝ*φ x) = -(∫ x, ⟪a,S u x⟫_ℝ*deriv φ x)) :
    cirFluxHasWeakPriceDerivative j heavy u v := by
  intro ψ
  exact (cirFluxWeakTest_apply hν hr j heavy v ψ).symm.trans
    ((cirFluxWeakTest_of_fibreWeakTests hν hr j heavy u v h ψ).trans
      (cirFluxNegativePriceTest_apply hν hr j heavy u ψ))

end DufetelleMath.MathematicalFinance
