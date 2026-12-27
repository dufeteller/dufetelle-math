/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompactTestDifference

/-! The weak price derivative from CIR weighted difference quotients. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace DufetelleMath.MathematicalFinance

private theorem memLp_cirCompactProfile_div_density {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) (hComp : HasCompactSupport v)
    (hSupp : tsupport v ⊆ {z | 0 < z.2}) :
    MemLp (fun z => v z/cirEnergyDensity ν rate j heavy z) 2 (cirEnergyMeasure ν rate j heavy) := by
  let f (z : ℝ × ℝ) := v z/cirEnergyDensity ν rate j heavy z
  let U := {z : ℝ × ℝ | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hK : tsupport f ⊆ tsupport v := by
    simp_rw [f,div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hComp' : HasCompactSupport f := hComp.of_isClosed_subset (isClosed_tsupport _) hK
  have hCont : Continuous f := by
    apply continuous_of_tsupport
    intro z hz
    have hPos : z ∈ U := hSupp (hK hz)
    obtain ⟨hD,hp⟩ := cirEnergyDensity_interior hν hr j heavy
    exact hv.continuousAt.div ((hD z hPos).continuousAt (hU.mem_nhds hPos)) (hp z hPos).ne'
  exact hCont.memLp_of_hasCompactSupport hComp'

/-- On compact interior tests the physical density can be divided out in
the weighted square-integrable space. -/
theorem memLp_cirInteriorTest_div_density {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (v : cirInteriorTests) :
    MemLp (fun z => v.val z/cirEnergyDensity ν rate j heavy z) 2 (cirEnergyMeasure ν rate j heavy) :=
  memLp_cirCompactProfile_div_density hν hr j heavy v.prop.1.continuous v.prop.2.1 v.prop.2.2

/-- The horizontal derivative of a compact interior test can also be
divided out by the physical density in the square-integrable space. -/
theorem memLp_cirInteriorTest_neg_priceDerivative_div_density {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (v : cirInteriorTests) :
    MemLp (fun z => (-fderiv ℝ v.val z (1,0))/cirEnergyDensity ν rate j heavy z)
      2 (cirEnergyMeasure ν rate j heavy) := by
  have hv : ContDiff ℝ ∞ v.val := v.prop.1
  have hCont : Continuous (fun z => -fderiv ℝ v.val z (1,0)) :=
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  have hComp : HasCompactSupport (fun z => -fderiv ℝ v.val z (1,0)) :=
    (v.prop.2.1.fderiv_apply (𝕜 := ℝ) (1,0)).neg
  have hSupp : tsupport (fun z => -fderiv ℝ v.val z (1,0)) ⊆ {z | 0 < z.2} := by
    change tsupport (-(fun z : ℝ × ℝ => fderiv ℝ v.val z (1,0))) ⊆ _
    rw [tsupport_neg]
    exact (tsupport_fderiv_apply_subset ℝ (1,0)).trans v.prop.2.2
  exact memLp_cirCompactProfile_div_density hν hr j heavy hCont hComp hSupp

/-- The weak pairing of the forward difference quotient of a CIR state
converges to its distributional price derivative on compact interior tests. -/
theorem tendsto_cirPriceShift_difference_pairing {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy)) (v : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let d := cirEnergyDensity ν rate j heavy
    Tendsto (fun h : ℝ => ∫ z, (h⁻¹ • (cirPriceShiftLp hν hr j h heavy u-u) : Lp ℝ 2 μ) z*(v.val z/d z) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, u z*((-fderiv ℝ v.val z (1,0))/d z) ∂μ)) := by
  intro μ d
  have hV : MemLp (fun z => v.val z/d z) 2 μ := memLp_cirInteriorTest_div_density hν hr j heavy v
  have hS₀ : ∀ z : ℝ × ℝ, z.2 ≤ 0 → v.val z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun he => (not_lt_of_ge hz) (v.prop.2.2 he))
  refine (tendsto_cirCompactTest_backwardDifference_pairing hν hr j heavy u v).congr fun h => ?_
  let P := cirPriceShiftLp hν hr j h heavy u
  let v' := cirInteriorTest_priceShift (-h) v
  have hv' : ∀ z : ℝ × ℝ, v'.val z = v.val (z.1-h,z.2) := by
    intro z
    change v.val (z+(-h,0)) = _
    have e : z+(-h,0) = (z.1-h,z.2) := Prod.ext rfl (add_zero _)
    rw [e]
  have hV' : MemLp (fun z : ℝ × ℝ => v.val (z.1-h,z.2)/d z) 2 μ := by
    simp_rw [← hv']
    exact memLp_cirInteriorTest_div_density hν hr j heavy v'
  have i₀ : Integrable (fun z => u z*(v.val z/d z)) μ := (Lp.memLp u).integrable_mul hV
  have i₁ : Integrable (fun z => u z*(v.val (z.1-h,z.2)/d z)) μ := (Lp.memLp u).integrable_mul hV'
  have iP : Integrable (fun z => P z*(v.val z/d z)) μ := (Lp.memLp P).integrable_mul hV
  have hE : (∫ z, P z*(v.val z/d z) ∂μ) = ∫ z, u z*(v.val (z.1-h,z.2)/d z) ∂μ :=
    cirPriceShiftLp_weak_pairing hν hr j h heavy u v.val hS₀
  calc
    _ = ∫ z, h⁻¹*(u z*(v.val (z.1-h,z.2)/d z)-u z*(v.val z/d z)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by ring
    _ = h⁻¹*((∫ z, P z*(v.val z/d z) ∂μ)-(∫ z, u z*(v.val z/d z) ∂μ)) := by
      rw [integral_const_mul,integral_sub i₁ i₀,hE]
    _ = ∫ z, h⁻¹*(P z*(v.val z/d z)-u z*(v.val z/d z)) ∂μ := by
      rw [integral_const_mul,integral_sub iP i₀]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul h⁻¹ (P-u),Lp.coeFn_sub P u] with z hs hsub
      rw [hs,Pi.smul_apply,hsub,Pi.sub_apply,smul_eq_mul]
      ring

end DufetelleMath.MathematicalFinance
