/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftMeasure
import DufetelleMath.MathematicalFinance.CIRMeanEnergyProjection

/-! Horizontal translations on the closed physical CIR energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- A horizontal translation transports square-integrable fields at either
CIR weight, with a norm cost independent of the price center. -/
noncomputable def cirPriceShiftLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool) :
    Lp E 2 (cirEnergyMeasure ν rate j heavy) →L[ℝ] Lp E 2 (cirEnergyMeasure ν rate j heavy) :=
  let μ := cirEnergyMeasure ν rate j heavy
  let T (z : ℝ × ℝ) := (z.1+h,z.2)
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨by fun_prop,rfl⟩
  let L := Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) ENNReal.ofReal_ne_top
    (cirEnergyMeasure_map_priceShift_le hν hr j h heavy)
  (Lp.compMeasurePreservingₗᵢ ℝ T hp).toContinuousLinearMap.comp L

theorem cirPriceShiftLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    (u : Lp E 2 (cirEnergyMeasure ν rate j heavy)) :
    cirPriceShiftLp hν hr j h heavy u =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => u (z.1+h,z.2) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let T (z : ℝ × ℝ) := (z.1+h,z.2)
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨by fun_prop,rfl⟩
  let hb := cirEnergyMeasure_map_priceShift_le hν hr j h heavy
  let L := Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) ENNReal.ofReal_ne_top hb
  change Lp.compMeasurePreserving T hp (L u) =ᵐ[μ] _
  exact (Lp.coeFn_compMeasurePreserving (L u) hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hb u))

theorem cirPriceShiftLp_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    (u : Lp E 2 (cirEnergyMeasure ν rate j heavy)) :
    ‖cirPriceShiftLp hν hr j h heavy u‖ ≤ Real.exp (|h|/2)*‖u‖ := by
  let μ := cirEnergyMeasure ν rate j heavy
  let T (z : ℝ × ℝ) := (z.1+h,z.2)
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨by fun_prop,rfl⟩
  let hb := cirEnergyMeasure_map_priceShift_le hν hr j h heavy
  let L := Lp.LpToLpOfMeasureLeSMul (E := E) (p := 2) ENNReal.ofReal_ne_top hb
  change ‖Lp.compMeasurePreserving T hp (L u)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  have hL : ‖L‖ ≤ (Real.exp |h|)^(1/2 : ℝ) := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) ENNReal.ofReal_ne_top hb
  have he : (Real.exp |h|)^(1/2 : ℝ) = Real.exp (|h|/2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  rw [he] at hL
  exact (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Translating a compact test in price preserves its support in the
positive-factor interior. -/
noncomputable def cirInteriorTest_priceShift (h : ℝ) (v : cirInteriorTests) : cirInteriorTests := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight (h,0)
  have hCont : ContDiff ℝ ∞ v.val := v.prop.1
  have hC : HasCompactSupport v.val := v.prop.2.1
  refine ⟨v.val ∘ e, hCont.comp (by change ContDiff ℝ ∞ (fun z : ℝ × ℝ => z+(h,0)); fun_prop),
    hC.comp_homeomorph e, ?_⟩
  intro z hz
  have hz' := tsupport_comp_subset_preimage v.val e.continuous hz
  have hp : 0 < (e z).2 := v.prop.2.2 hz'
  change 0 < z.2+0 at hp
  change 0 < z.2
  simpa only [add_zero] using hp

private theorem cirEnergyJet_priceShift (ν rate h : ℝ) (v : cirInteriorTests) (z : ℝ × ℝ) :
    cirEnergyJet ν rate (cirInteriorTest_priceShift h v).val z = cirEnergyJet ν rate v.val (z.1+h,z.2) := by
  have hD : fderiv ℝ (cirInteriorTest_priceShift h v).val z = fderiv ℝ v.val (z+(h,0)) := by
    change fderiv ℝ (fun x : ℝ × ℝ => v.val (x+(h,0))) z = _
    exact fderiv_comp_add_right (f := v.val) (x := z) (h,0)
  have hz : z+(h,0) = (z.1+h,z.2) := Prod.ext rfl (add_zero _)
  have hv : (cirInteriorTest_priceShift h v).val z = v.val (z.1+h,z.2) := congrArg v.val hz
  simp only [cirEnergyJet, hD, hz, hv]

/-- Horizontal translation preserves the closure of the compact physical
jets and acts on their three coordinates together. -/
noncomputable def cirClosedEnergyGraph_priceShift {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let E := EuclideanSpace ℝ (Fin 3)
  let Q := cirPriceShiftLp (E := E) hν hr j h heavy
  let P := Q.comp (cirClosedEnergyGraph ν rate μ).subtypeL
  refine P.codRestrict _ fun u => ?_
  have hc : IsClosed (cirClosedEnergyGraph ν rate μ : Set (Lp E 2 μ)) :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (hc.preimage P.continuous) ?_
  intro v
  let v' := cirInteriorTest_priceShift h v
  let K := cirInteriorTestJetLinearMap ν rate μ
  let T (z : ℝ × ℝ) := (z.1+h,z.2)
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨by fun_prop,rfl⟩
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_map_priceShift_le hν hr j h heavy)
  have he : Q (K v) = K v' := by
    apply Lp.ext
    filter_upwards [cirPriceShiftLp_ae hν hr j h heavy (K v),
      hp.quasiMeasurePreserving.ae_eq_comp (hAC.ae_eq (memLp_cirEnergyJet ν rate μ v).coeFn_toLp),
      (memLp_cirEnergyJet ν rate μ v').coeFn_toLp] with z h₀ h₁ h₂
    change Q (K v) z = K v (T z) at h₀
    change K v (T z) = cirEnergyJet ν rate v.val (T z) at h₁
    change K v' z = cirEnergyJet ν rate v'.val z at h₂
    rw [h₀,h₁,h₂]
    exact (cirEnergyJet_priceShift ν rate h v z).symm
  change Q (K v) ∈ _
  rw [he]
  exact (cirInteriorTestOnGraph ν rate μ v').prop

/-- The closed jet has the uniform bound of the translated weighted field. -/
theorem cirClosedEnergyGraph_priceShift_norm_le {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    ‖cirClosedEnergyGraph_priceShift hν hr j h heavy u‖ ≤ Real.exp (|h|/2)*‖u‖ :=
  cirPriceShiftLp_norm_le hν hr j h heavy u.val

/-- The physical state and both weighted derivatives of a translated jet
are the corresponding horizontal translates. -/
theorem cirClosedEnergyGraph_priceShift_component_ae {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) i
        (cirClosedEnergyGraph_priceShift hν hr j h heavy u) =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) i u (z.1+h,z.2) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let T (z : ℝ × ℝ) := (z.1+h,z.2)
  let hp : MeasurePreserving T μ (Measure.map T μ) := ⟨by fun_prop,rfl⟩
  let hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_map_priceShift_le hν hr j h heavy)
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  let u' := cirPriceShiftLp hν hr j h heavy u.val
  change P.compLpL 2 μ u' =ᵐ[μ] fun z => P.compLpL 2 μ u.val (T z)
  filter_upwards [P.coeFn_compLpL u',
    cirPriceShiftLp_ae hν hr j h heavy u.val,
    hp.quasiMeasurePreserving.ae_eq_comp (hAC.ae_eq (P.coeFn_compLpL u.val))] with z h₀ h₁ h₂
  change u' z = u.val (T z) at h₁
  change P.compLpL 2 μ u.val (T z) = P (u.val (T z)) at h₂
  rw [h₀,h₁,h₂]

end DufetelleMath.MathematicalFinance
