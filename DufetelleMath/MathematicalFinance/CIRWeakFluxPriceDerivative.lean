/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarWeakTests
import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceGenerator
import DufetelleMath.MathematicalFinance.CIRPriceShiftStrongContinuity
import Foundations.Analysis.WeakTestTranslationIntegral

/-! Weak price derivatives generate the normalized weighted CIR flux translations. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "P" => (fun d : ℝ => cirPriceShiftLp (E := ℝ) (lt_trans zero_lt_one hν) hr j d heavy)

/-- The scalar weighted test associated with a compact interior function. -/
noncomputable def cirFluxWeakTest (φ : cirInteriorTests) : H →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_cirInteriorTest_div_density (lt_trans zero_lt_one hν) hr j heavy φ).toLp
    (fun z => φ.val z/cirEnergyDensity ν rate j heavy z)))

theorem cirFluxWeakTest_apply (u : H) (φ : cirInteriorTests) :
    cirFluxWeakTest hν hr j heavy φ u =
      ∫ z, u z*(φ.val z/cirEnergyDensity ν rate j heavy z) ∂μe := by
  let e := memLp_cirInteriorTest_div_density (lt_trans zero_lt_one hν) hr j heavy φ
  change ⟪e.toLp _,u⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz,mul_comm]

omit [IsLocallyFiniteMeasure μe] in
/-- The weak price derivative of a normalized scalar field, tested by
compact smooth functions in the interior of the factor half-plane. -/
def cirFluxHasWeakPriceDerivative (u v : H) : Prop :=
  ∀ φ : cirInteriorTests, (∫ z, v z*(φ.val z/cirEnergyDensity ν rate j heavy z) ∂μe) =
      -(∫ z, u z*(fderiv ℝ φ.val z (1,0)/cirEnergyDensity ν rate j heavy z) ∂μe)

/-- The scalar weak price derivative relation is invariant under horizontal
translations in either weighted CIR pivot. -/
theorem cirWeakFluxPriceDerivative_priceShift (u v : H)
    (h : cirFluxHasWeakPriceDerivative j heavy u v)
    (t : ℝ) (φ : cirInteriorTests) :
    cirFluxWeakTest hν hr j heavy φ (P t v) =
      -(∫ z, P t u z*(fderiv ℝ φ.val z (1,0)/cirEnergyDensity ν rate j heavy z) ∂μe) := by
  let ψ := cirInteriorTest_priceShift (-t) φ
  let ρ := cirEnergyDensity ν rate j heavy
  have hv : ∀ z : ℝ × ℝ, z.2 ≤ 0 → φ.val z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun hz' => (not_lt_of_ge hz) (φ.prop.2.2 hz'))
  have hd (z : ℝ × ℝ) (hz : z.2 ≤ 0) : fderiv ℝ φ.val z (1,0) = 0 := by
    let D (x : ℝ × ℝ) := fderiv ℝ φ.val x (1,0)
    change D z = 0
    exact image_eq_zero_of_notMem_tsupport (fun hz' => (not_lt_of_ge hz)
      (φ.prop.2.2 ((tsupport_fderiv_apply_subset ℝ (1,0)) hz')))
  have hψ (z : ℝ × ℝ) : ψ.val z = φ.val (z.1-t,z.2) := by
    change φ.val (z+(-t,0)) = _
    have e : z+(-t,0) = (z.1-t,z.2) := Prod.ext rfl (add_zero _)
    rw [e]
  have hD (z : ℝ × ℝ) : fderiv ℝ ψ.val z (1,0) = fderiv ℝ φ.val (z.1-t,z.2) (1,0) := by
    change fderiv ℝ (fun x : ℝ × ℝ => φ.val (x+(-t,0))) z (1,0) = _
    rw [fderiv_comp_add_right]
    have e : z+(-t,0) = (z.1-t,z.2) := Prod.ext rfl (add_zero _)
    rw [e]
  rw [cirFluxWeakTest_apply,
    cirPriceShiftLp_weak_pairing (lt_trans zero_lt_one hν) hr j t heavy v φ.val hv,
    cirPriceShiftLp_weak_pairing (lt_trans zero_lt_one hν) hr j t heavy u
      (fun z => fderiv ℝ φ.val z (1,0)) hd]
  simpa only [hψ,hD] using h ψ

private theorem hasDerivWithinAt_cirFluxWeakTest_shift_right (u v : H)
    (h : cirFluxHasWeakPriceDerivative j heavy u v)
    (φ : cirInteriorTests) (t : ℝ) :
    HasDerivWithinAt (fun s => cirFluxWeakTest hν hr j heavy φ (P s u))
      (cirFluxWeakTest hν hr j heavy φ (P t v)) (Ioi t) t := by
  let L := cirFluxWeakTest hν hr j heavy φ
  let ρ := cirEnergyDensity ν rate j heavy
  have hδ : Tendsto (fun s : ℝ => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun s : ℝ => s-t) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show t < s from hs)
  have hTest := tendsto_cirPriceShift_difference_pairing (lt_trans zero_lt_one hν) hr j heavy (P t u) φ
  have hV : L (P t v) = ∫ z, P t u z*((-fderiv ℝ φ.val z (1,0))/ρ z) ∂μe := by
    rw [cirWeakFluxPriceDerivative_priceShift hν hr j heavy u v h t φ,← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change -(P t u z*(fderiv ℝ φ.val z (1,0)/ρ z)) =
        P t u z*((-fderiv ℝ φ.val z (1,0))/ρ z)
      rw [neg_div,mul_neg]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t), hV]
  refine (hTest.comp hδ).congr fun s => ?_
  have hAdd : P (s-t) (P t u) = P s u := by
    have he : cirPriceShiftLp (lt_trans zero_lt_one hν) hr j ((s-t)+t) heavy =
        (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j (s-t) heavy).comp
          (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j t heavy) :=
      cirPriceShiftLp_add (lt_trans zero_lt_one hν) hr j heavy (s-t) t
    rw [sub_add_cancel] at he
    exact (DFunLike.congr_fun he u).symm
  change (∫ z, ((s-t)⁻¹ • (P (s-t) (P t u)-P t u) : H) z*(φ.val z/ρ z) ∂μe) =
    slope (fun s => L (P s u)) t s
  rw [← cirFluxWeakTest_apply hν hr j heavy _ φ, hAdd, slope_def_module,L.map_smul,L.map_sub]

omit [IsLocallyFiniteMeasure μe] in
/-- The physical price orbit is strongly continuous at every displacement. -/
theorem continuous_cirFluxPriceOrbit (u : H) : Continuous (fun t : ℝ => P t u) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hδ : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s-t) := continuous_id.sub continuous_const
    simpa only [sub_self] using (hc.continuousAt (x := t)).tendsto
  have h := (P t).continuous.continuousAt.tendsto.comp
    ((tendsto_cirPriceShiftLp_zero (lt_trans zero_lt_one hν) hr j heavy u).comp hδ)
  refine h.congr fun s => ?_
  change P t (P (s-t) u) = P s u
  have he : cirPriceShiftLp (lt_trans zero_lt_one hν) hr j (t+(s-t)) heavy =
      (P t).comp (P (s-t)) := cirPriceShiftLp_add (lt_trans zero_lt_one hν) hr j heavy t (s-t)
  rw [show t+(s-t) = s by ring] at he
  exact (DFunLike.congr_fun he u).symm

/-- A normalized flux with a weak price derivative has that derivative
as the strong generator of translations in the weighted pivot. -/
theorem hasDerivAt_cirFluxPriceOrbit_of_weakDerivative (u v : H)
    (h : cirFluxHasWeakPriceDerivative j heavy u v) :
    HasDerivAt (fun t : ℝ => P t u) v 0 := by
  let f (t : ℝ) := P t u
  let w (t : ℝ) := P t v
  have hf : Continuous f := continuous_cirFluxPriceOrbit hν hr j heavy u
  have hw : Continuous w := continuous_cirFluxPriceOrbit hν hr j heavy v
  let L := cirFluxWeakTest hν hr j heavy
  have hSep (x : H) (hx : ∀ φ, L φ x = 0) : x = 0 := by
    apply cirScalarLp_eq_zero_of_weakTests hν hr j heavy x
    intro φ
    rw [← cirFluxWeakTest_apply hν hr j heavy x φ]
    exact hx φ
  have hRight (φ : cirInteriorTests) (t : ℝ) :
      HasDerivWithinAt (fun s => L φ (f s)) (L φ (w t)) (Ioi t) t :=
    hasDerivWithinAt_cirFluxWeakTest_shift_right hν hr j heavy u v h φ t
  have hInt (a b : ℝ) (hab : a ≤ b) : f b-f a = ∫ t in a..b, w t :=
    eq_integral_of_scalar_right_derivatives f w L hSep hab hf.continuousOn hw.continuousOn
      (fun φ t _ => hRight φ t)
  have hZero : cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy = ContinuousLinearMap.id ℝ H :=
    cirPriceShiftLp_zero (lt_trans zero_lt_one hν) hr j heavy
  have hf₀ : f 0 = u := by
    change cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy u = u
    rw [hZero]
    rfl
  have hw₀ : w 0 = v := by
    change cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy v = v
    rw [hZero]
    rfl
  have he (t : ℝ) : f t-u = ∫ s in 0..t, w s := by
    rw [← hf₀]
    rcases le_total 0 t with ht | ht
    · exact hInt 0 t ht
    · calc
        f t-f 0 = -(f 0-f t) := (neg_sub _ _).symm
        _ = -(∫ s in t..0, w s) := congrArg Neg.neg (hInt t 0 ht)
        _ = _ := (intervalIntegral.integral_symm t 0).symm
  have hd := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 0)
    hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
  have hp := hd.add_const u
  rw [hw₀] at hp
  have e : (fun t => (∫ s in 0..t, w s)+u) = f := by
    funext t
    rw [← he,sub_add_cancel]
  rwa [e] at hp

end

end DufetelleMath.MathematicalFinance
