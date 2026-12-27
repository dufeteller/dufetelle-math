/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters
import DufetelleMath.MathematicalFinance.CIRSquareRootFibreHorizontal
import Foundations.Analysis.WeightedPriceTestDifference

/-! Weak price Leibniz rule for a normalized gamma moment with a joint price-factor mark. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

local notation "State" => (ℝ × ℝ)
local notation "Pos" => {z : State | 0 < z.2}

private noncomputable def cirMarkedInteriorProduct (b : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos) (v : cirInteriorTests) : cirInteriorTests := by
  refine ⟨fun z => b z*v.val z,?_,v.prop.2.1.mul_left,tsupport_mul_subset_right.trans v.prop.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport v.val
  · have ho : IsOpen Pos := isOpen_lt continuous_const continuous_snd
    exact ((hb z (v.prop.2.2 hz)).contDiffAt (ho.mem_nhds (v.prop.2.2 hz))).mul v.prop.1.contDiffAt
  · have he : (fun r => b r*v.val r) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport v.val).isOpen_compl.mem_nhds hz] with r hr
      rw [image_eq_zero_of_notMem_tsupport hr,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem cirMarkedInteriorProduct_price (b bx : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos)
    (hd : ∀ x y, 0 < y → HasDerivAt (fun r => b (r,y)) (bx (x,y)) x)
    (v : cirInteriorTests) (z : State) (hz : 0 < z.2) :
    fderiv ℝ (cirMarkedInteriorProduct b hb v).val z (1,0) =
      bx z * v.val z + b z * fderiv ℝ v.val z (1,0) := by
  have hx (u : cirInteriorTests) : HasDerivAt (fun r => u.val (r,z.2))
      (fderiv ℝ u.val z (1,0)) z.1 :=
    (u.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact (hx (cirMarkedInteriorProduct b hb v)).unique ((hd z.1 z.2 hz).mul (hx v))

/-- Weak Leibniz rule in either physical pivot. The product and its candidate
derivative need only represent the indicated fields almost everywhere on the
positive half-plane. No boundary values for the multiplier are used. -/
theorem cirFluxHasWeakPriceDerivative_jointMul {ν rate : ℝ} (hν : 1 < ν)
    (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    {u v f g : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)} (b bx : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos)
    (hd : ∀ x y, 0 < y → HasDerivAt (fun r => b (r,y)) (bx (x,y)) x)
    (h : cirFluxHasWeakPriceDerivative j heavy u v)
    (hf : f =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => b z * u z)
    (hg : g =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => bx z * u z + b z * v z) :
    cirFluxHasWeakPriceDerivative j heavy f g := by
  let _ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr j heavy
  let μ := cirEnergyMeasure ν rate j heavy
  let d := cirEnergyDensity ν rate j heavy
  have iv (a : Lp ℝ 2 μ) (φ : cirInteriorTests) :
      Integrable (fun z => a z * (φ.val z / d z)) μ :=
    (Lp.memLp a).integrable_mul
      (memLp_cirInteriorTest_div_density (zero_lt_one.trans hν) hr j heavy φ)
  have ix (a : Lp ℝ 2 μ) (φ : cirInteriorTests) :
      Integrable (fun z => a z * (fderiv ℝ φ.val z (1,0) / d z)) μ := by
    have h' := (memLp_cirInteriorTest_neg_priceDerivative_div_density
      (zero_lt_one.trans hν) hr j heavy φ).neg
    have hx : MemLp (fun z => fderiv ℝ φ.val z (1,0) / d z) 2 μ := by
      simpa only [Pi.neg_def,neg_div,neg_neg] using h'
    exact (Lp.memLp a).integrable_mul hx
  intro φ
  let ψ := cirMarkedInteriorProduct b hb φ
  apply add_eq_zero_iff_eq_neg.mp
  refine Eq.trans ?_ (add_eq_zero_iff_eq_neg.mpr (h ψ))
  rw [← integral_add (iv g φ) (ix f φ),← integral_add (iv v ψ) (ix u ψ)]
  apply integral_congr_ae
  filter_upwards [hf,hg,cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z h₁ h₂ hz
  have he : ψ.val z = b z * φ.val z := rfl
  have hx : fderiv ℝ ψ.val z (1,0) = bx z * φ.val z + b z * fderiv ℝ φ.val z (1,0) :=
    cirMarkedInteriorProduct_price b bx hb hd φ z hz
  rw [h₁,h₂,he,hx]
  ring

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => gammaMeasure ν rate
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "M" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1
local notation "N" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).2

/-- An almost-everywhere square-root relation of pivot fields gives an
identity of the corresponding normalized gamma moments at either weight. -/
theorem cirPivotFactorPairing_sqrt_of_ae (u v : H)
    (h : ∀ᵐ z ∂μ, u z = Real.sqrt (rate*z.2/ν)*v z) : N u = M v := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have ha := Measure.ae_ae_of_ae_prod
    ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j : ℝ) heavy)).ae_le h)
  apply Lp.ext
  refine (cirPivotFactorPairing_ae hν hr heavy j (cirGammaFactorMoment_memLp hν hr).2 u).trans
    (EventuallyEq.trans ?_ (cirPivotFactorPairing_ae hν hr heavy j
      (cirGammaFactorMoment_memLp hν hr).1 v).symm)
  filter_upwards [ha] with x hx
  apply integral_congr_ae
  filter_upwards [hx,ae_nonneg_gammaMeasure ν rate] with y hy hy₀
  rw [hy,← mul_assoc,← pow_two,Real.sq_sqrt (div_nonneg (mul_nonneg hr.le hy₀)
    (zero_lt_one.trans hν).le)]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirInteriorTestOnGraph ν rate μ
local notation "Mul[" hm "," hB "]" => boundedRealLpMultiplier (p := 2) hm hB

private theorem cirMarkedInteriorProduct_components (b bx : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos)
    (hd : ∀ x y, 0 < y → HasDerivAt (fun r => b (r,y)) (bx (x,y)) x)
    (hm : AEStronglyMeasurable b μ) (hm' : AEStronglyMeasurable bx μ)
    {B B' : ℝ} (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (hB' : ∀ᵐ z ∂μ, ‖bx z‖ ≤ B')
    (v : cirInteriorTests) :
    let U := J v
    let W := J (cirMarkedInteriorProduct b hb v)
    S[0] W = Mul[hm,hB] (S[0] U) ∧
    N (S[1] W) = N (Mul[hm,hB] (S[1] U)) + M (Mul[hm',hB'] (S[0] U)) := by
  intro U W
  let w := cirMarkedInteriorProduct b hb v
  have hv₀ : S[0] U =ᵐ[μ] v.val := cirClosedEnergyGraph_component_on_test ν rate μ 0 v
  constructor
  · apply Lp.ext
    have hw₀ : S[0] W =ᵐ[μ] w.val := cirClosedEnergyGraph_component_on_test ν rate μ 0 w
    filter_upwards [hw₀,hv₀,boundedRealLpMultiplier_ae hm hB (S[0] U)] with z hz hv hmz
    exact hz.trans ((congrArg (b z * ·) hv.symm).trans hmz.symm)
  · rw [add_comm,← sub_eq_iff_eq_add,← map_sub]
    apply cirPivotFactorPairing_sqrt_of_ae hν hr j heavy
    have hx (p : cirInteriorTests) : S[1] (J p) =ᵐ[μ] fun z =>
        Real.sqrt (rate*z.2/ν)*fderiv ℝ p.val z (1,0) :=
      cirClosedEnergyGraph_component_on_test ν rate μ 1 p
    filter_upwards [Lp.coeFn_sub (S[1] W) (Mul[hm,hB] (S[1] U)),
      boundedRealLpMultiplier_ae hm hB (S[1] U),boundedRealLpMultiplier_ae hm' hB' (S[0] U),
      hx w,hx v,hv₀,cirEnergyMeasure_ae_factor_pos (rate := rate) hν (j : ℝ) heavy]
      with z hs he he' hw hv hv' hz
    change S[1] W z = Real.sqrt (rate*z.2/ν)*fderiv ℝ w.val z (1,0) at hw
    change S[1] U z = Real.sqrt (rate*z.2/ν)*fderiv ℝ v.val z (1,0) at hv
    have hd' : fderiv ℝ w.val z (1,0) = _ := cirMarkedInteriorProduct_price b bx hb hd v z hz
    rw [hs,Pi.sub_apply,he,he',hw,hv,hv',hd']
    ring

/-- The weak price derivative of the gamma moment of a joint mark times
the state. Only the value and the ordinary price derivative of the mark
need essential bounds. The state may be the highest energy coordinate. -/
theorem cirMarkedFactorMoment_price_weak (b bx : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos)
    (hd : ∀ x y, 0 < y → HasDerivAt (fun r => b (r,y)) (bx (x,y)) x)
    (hm : AEStronglyMeasurable b μ) (hm' : AEStronglyMeasurable bx μ)
    {B B' : ℝ} (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (hB' : ∀ᵐ z ∂μ, ‖bx z‖ ≤ B')
    (u : V) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, (N (Mul[hm,hB] (S[1] u)) + M (Mul[hm',hB'] (S[0] u))) x * φ x) =
      -(∫ x, M (Mul[hm,hB] (S[0] u)) x * deriv φ x) := by
  have hw : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  have hp : ∀ x, 0 < cirPriceBandWeight (j : ℝ) x := fun _ => Real.exp_pos _
  obtain ⟨L,hL⟩ := exists_weightedPriceTestPairing hw hp hφ.continuous hφC
  obtain ⟨R,hR⟩ := exists_weightedPriceTestPairing hw hp
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hφC.deriv
  let F : V →L[ℝ] Lp ℝ 2 ω := (N).comp ((Mul[hm,hB]).comp S[1]) +
    (M).comp ((Mul[hm',hB']).comp S[0])
  let G : V →L[ℝ] Lp ℝ 2 ω := (M).comp ((Mul[hm,hB]).comp S[0])
  have he : L (F u) = -R (G u) := by
    refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u
      (isClosed_eq (L.continuous.comp F.continuous) (R.continuous.comp G.continuous).neg) ?_
    intro v
    let W := J (cirMarkedInteriorProduct b hb v)
    have h := cirMarkedInteriorProduct_components hν hr j heavy b bx hb hd hm hm' hB hB' v
    have he₁ : F (J v) = N (S[1] W) := h.2.symm
    have he₀ : G (J v) = M (S[0] W) := congrArg M h.1.symm
    change L (F (J v)) = -R (G (J v))
    rw [he₁,he₀,hL,hR]
    exact cirClosedEnergyFactorMoment_price_weak hν hr (j : ℝ) heavy W hφ hφC
  rw [hL,hR] at he
  exact he

/-- At every lower order the horizontal term can instead be evaluated
on the next state coordinate with the normalized factor profile. -/
theorem cirMarkedFactorMoment_horizontal_eq_of_weakTests {b : State → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable b μ) (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B)
    (u v : V)
    (hw : ∀ φ : cirInteriorTests, cirPriceValueTest (zero_lt_one.trans hν) hr (j : ℝ) heavy φ v =
      cirPriceWeakDerivativeTest (zero_lt_one.trans hν) hr (j : ℝ) heavy φ u) :
    N (Mul[hm,hB] (S[1] u)) = M (Mul[hm,hB] (S[0] v)) := by
  have he := cirClosedEnergyGraph_hardyMul_ae hν hr (j : ℝ) heavy false v
  rw [cirSquareRootFibre_eq_horizontal_of_weakTests hν hr (j : ℝ) heavy u v hw] at he
  apply cirPivotFactorPairing_sqrt_of_ae hν hr j heavy
  filter_upwards [he,Lp.coeFn_smul (Real.sqrt (ν/rate)) (S[1] u),
    boundedRealLpMultiplier_ae hm hB (S[1] u),boundedRealLpMultiplier_ae hm hB (S[0] v)]
    with z hz hs hu hv
  change (Real.sqrt (ν/rate) • S[1] u) z = Real.sqrt z.2 * S[0] v z at hz
  have hν₀ := zero_lt_one.trans hν
  have hk : 0 < Real.sqrt (ν/rate) := Real.sqrt_pos.mpr (div_pos hν₀ hr)
  have hscale : Real.sqrt z.2 = Real.sqrt (ν/rate)*Real.sqrt (rate*z.2/ν) := by
    rw [← Real.sqrt_mul (div_nonneg hν₀.le hr.le),
      show ν/rate*(rate*z.2/ν) = z.2 by field_simp [hr.ne',hν₀.ne']]
  rw [hs,Pi.smul_apply,smul_eq_mul,hscale,mul_assoc] at hz
  rw [hu,hv,mul_left_cancel₀ hk.ne' hz]
  ring

/-- Price Leibniz rule on two consecutive weak state coordinates. -/
theorem cirMarkedFactorMoment_lower_price_weak (b bx : State → ℝ)
    (hb : ContDiffOn ℝ ∞ b Pos)
    (hd : ∀ x y, 0 < y → HasDerivAt (fun r => b (r,y)) (bx (x,y)) x)
    (hm : AEStronglyMeasurable b μ) (hm' : AEStronglyMeasurable bx μ)
    {B B' : ℝ} (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (hB' : ∀ᵐ z ∂μ, ‖bx z‖ ≤ B')
    (u v : V)
    (hw : ∀ φ : cirInteriorTests, cirPriceValueTest (zero_lt_one.trans hν) hr (j : ℝ) heavy φ v =
      cirPriceWeakDerivativeTest (zero_lt_one.trans hν) hr (j : ℝ) heavy φ u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, (M (Mul[hm,hB] (S[0] v)) + M (Mul[hm',hB'] (S[0] u))) x * φ x) =
      -(∫ x, M (Mul[hm,hB] (S[0] u)) x * deriv φ x) := by
  rw [← cirMarkedFactorMoment_horizontal_eq_of_weakTests hν hr j heavy hm hB u v hw]
  exact cirMarkedFactorMoment_price_weak hν hr j heavy b bx hb hd hm hm' hB hB' u hφ hφC

end DufetelleMath.MathematicalFinance
