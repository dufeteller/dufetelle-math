/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong continuity of the physical price translations in the fixed pivot. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "H" => ↥(Lp E 2 μe)
local notation "P" => (fun d : ℝ => cirPriceShiftLp (E := E) hν hr j d heavy)

private theorem tendsto_cirPriceShiftLp_boundedContinuous
    (f : BoundedContinuousFunction (ℝ × ℝ) E) (hf : MemLp f 2 μe) :
    Tendsto (fun h : ℝ => P h (hf.toLp f)) (𝓝 0) (𝓝 (hf.toLp f)) := by
  let _ : IsFiniteMeasure μe := cirEnergyMeasure_finite hν hr j heavy
  let U := hf.toLp f
  let k (h : ℝ) (z : ℝ × ℝ) := ‖f (z.1+h,z.2)-f z‖^2
  have hK (h : ℝ) : AEStronglyMeasurable (k h) μe := by
    have hc : Continuous (fun z : ℝ × ℝ => (z.1+h,z.2)) := by fun_prop
    exact ((((f.continuous.comp hc).sub f.continuous).norm).pow 2).aestronglyMeasurable
  have hDom (h : ℝ) (z : ℝ × ℝ) : ‖k h z‖ ≤ (2*‖f‖)^2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ k h z from sq_nonneg _)]
    change ‖f (z.1+h,z.2)-f z‖^2 ≤ _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have hPoint (z : ℝ × ℝ) : Tendsto (fun h => k h z) (𝓝 0) (𝓝 (0 : ℝ)) := by
    have hC : Continuous (fun h : ℝ => k h z) := by
      have hZ : Continuous (fun h : ℝ => (z.1+h,z.2)) := by fun_prop
      exact (((f.continuous.comp hZ).sub continuous_const).norm.pow 2)
    simpa only [k,add_zero,Prod.mk.eta,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      hC.continuousAt (x := (0 : ℝ)).tendsto
  have hI := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
    (fun _ => (2*‖f‖)^2) (Eventually.of_forall hK)
    (Eventually.of_forall fun d => ae_of_all _ (hDom d))
    (integrable_const _) (ae_of_all _ hPoint)
  rw [integral_zero] at hI
  have e (h : ℝ) : ‖P h U-U‖^2 = ∫ z, k h z ∂μe := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have hU := hf.coeFn_toLp
    have hP := (cirPriceShiftLp_ae hν hr j h heavy U).trans
      ((quasiMeasurePreserving_cirPriceShift hν hr j h heavy).ae_eq_comp hU)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P h U) U,hU,hP] with z h₀ h₁ h₂
    change U z = f z at h₁
    change P h U z = f (z.1+h,z.2) at h₂
    rw [h₀,Pi.sub_apply,h₁,h₂,real_inner_self_eq_norm_sq]
  have hSq : Tendsto (fun h => ‖P h U-U‖^2) (𝓝 0) (𝓝 0) := hI.congr fun h => (e h).symm
  have hN := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  rw [Real.sqrt_zero] at hN
  change Tendsto (fun h => P h U) (𝓝 0) (𝓝 U)
  rw [tendsto_iff_dist_tendsto_zero]
  refine hN.congr fun h => ?_
  rw [dist_eq_norm]
  change Real.sqrt (‖P h U-U‖^2) = ‖P h U-U‖
  exact Real.sqrt_sq (norm_nonneg _)

/-- Price translations converge strongly to the identity on the stationary
CIR pivot at either factor weight. -/
theorem tendsto_cirPriceShiftLp_zero (u : H) : Tendsto (fun h : ℝ => P h u) (𝓝 0) (𝓝 u) := by
  let _ : IsFiniteMeasure μe := cirEnergyMeasure_finite hν hr j heavy
  let s := Lp.boundedContinuousFunction E 2 μe
  have hDense : Dense (s : Set H) := Lp.boundedContinuousFunction_dense E μe (by simp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := Real.exp 1
  have hC : 0 < C := Real.exp_pos 1
  let δ := ε/(2*(C+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨v,hvu,hv⟩ := Metric.dense_iff.mp hDense u δ hδ
  obtain ⟨f,he⟩ := hv
  have hf : MemLp f 2 μe := (f.memLp_top (μ := μe)).mono_exponent le_top
  have hv' : hf.toLp f = v := Subtype.ext he
  subst v
  have hAbs : ∀ᶠ h : ℝ in 𝓝 0, |h| < 1 := by
    exact (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.eventually
      (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hvLim := tendsto_cirPriceShiftLp_boundedContinuous hν hr j heavy f hf
  filter_upwards [hAbs,(Metric.tendsto_nhds.mp hvLim) (ε/2) (by linarith)] with h hh hs
  change dist _ u < δ at hvu
  rw [dist_comm,dist_eq_norm] at hvu
  rw [dist_eq_norm] at hs ⊢
  have hp := cirPriceShiftLp_norm_le hν hr j h heavy (u-hf.toLp f)
  have hE : Real.exp (|h|/2) ≤ C := Real.exp_le_exp.2 (by linarith)
  let v := hf.toLp f
  change ‖u-v‖ < δ at hvu
  change ‖P h v-v‖ < ε/2 at hs
  have hb : ‖P h (u-v)‖ ≤ C*‖u-v‖ :=
    hp.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have ht : P h u-u = P h (u-v)+(P h v-v)+(v-u) := by rw [map_sub]; abel
  rw [ht]
  have hh' : ‖P h (u-v)+(P h v-v)+(v-u)‖ ≤ C*‖u-v‖+‖P h v-v‖+‖u-v‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb le_rfl)) (norm_sub_rev v u).le)
  have hc' : (C+1)*δ = ε/2 := by
    dsimp only [δ]
    field_simp
  have hz := mul_lt_mul_of_pos_left hvu (show 0 < C+1 by positivity)
  linarith

end DufetelleMath.MathematicalFinance
