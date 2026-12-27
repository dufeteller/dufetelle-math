/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentAlgebra
import LSV.Heston.CIR.LaplaceSplitBounds
import LSV.Classical.OriginalWholeSpaceMomentEvolution
import LSV.Classical.ActualACTimeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Riccati derivatives and time-dependent tests for CIR Laplace transform estimates. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV.HestonPreparation
open OriginalLSVCoefficientValues
noncomputable section

def cirC (κ ξ s : ℝ) : ℝ := ξ^2*(1-Real.exp (-κ*s))/(2*κ)
def cirN (κ freq s : ℝ) : ℝ := freq*Real.exp (-κ*s)
def cirQ (κ ξ freq s : ℝ) : ℝ := 1+cirC κ ξ s*freq
def cirD (κ ξ freq s : ℝ) : ℝ := cirN κ freq s/cirQ κ ξ freq s
-- Logarithmic expression avoids differentiating a variable real power.
def cirPhi (κ ξ ν freq s y : ℝ) : ℝ :=
  Real.exp (-ν*Real.log (cirQ κ ξ freq s)-cirD κ ξ freq s*y)

theorem cirC_nonnegative (κ ξ s : ℝ) (hκ : 0<κ) (hs : 0≤s) :
    0≤cirC κ ξ s := by
  have h : Real.exp (-κ*s)≤1 := by
    rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ.le hs])
  unfold cirC
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)) (by positivity)

theorem cirC_positive (κ ξ s : ℝ) (hκ : 0<κ) (hξ : 0<ξ) (hs : 0<s) :
    0<cirC κ ξ s := by
  have h : Real.exp (-κ*s)<1 := by
    rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hκ hs])
  unfold cirC
  exact div_pos (mul_pos (sq_pos_of_pos hξ) (sub_pos.mpr h)) (by positivity)

theorem cirQ_positive (κ ξ freq s : ℝ) (hκ : 0<κ) (hfreq : 0≤freq) (hs : 0≤s) :
    0<cirQ κ ξ freq s := by
  unfold cirQ
  linarith [mul_nonneg (cirC_nonnegative κ ξ s hκ hs) hfreq]

theorem cirC_derivative (κ ξ s : ℝ) (hκ : 0<κ) :
    HasDerivAt (cirC κ ξ) (ξ^2/2*Real.exp (-κ*s)) s := by
  have h := ((((hasDerivAt_id s).const_mul (-κ)).exp).const_sub 1).const_mul (ξ^2)
  convert h.div_const (2*κ) using 1
  · funext x; simp [cirC]
  · simp only [id_eq]; field_simp [hκ.ne'] <;> ring

theorem cirN_derivative (κ freq s : ℝ) :
    HasDerivAt (cirN κ freq) (-κ*cirN κ freq s) s := by
  convert (((hasDerivAt_id s).const_mul (-κ)).exp.const_mul freq) using 1
  · rfl
  · simp [cirN]; ring

theorem cirQ_derivative (κ ξ freq s : ℝ) (hκ : 0<κ) :
    HasDerivAt (cirQ κ ξ freq) (ξ^2*cirN κ freq s/2) s := by
  convert ((cirC_derivative κ ξ s hκ).mul_const freq).const_add 1 using 1
  · rfl
  · unfold cirN; ring

theorem cirD_derivative (κ ξ freq s : ℝ) (hκ : 0<κ) (hfreq : 0≤freq) (hs : 0≤s) :
    HasDerivAt (cirD κ ξ freq)
      (-κ*cirD κ ξ freq s-ξ^2/2*(cirD κ ξ freq s)^2) s := by
  have hq := cirQ_positive κ ξ freq s hκ hfreq hs
  have h := (cirN_derivative κ freq s).div (cirQ_derivative κ ξ freq s hκ) hq.ne'
  convert h using 1
  · rfl
  · exact (laplace_riccati_quotient κ ξ (cirN κ freq s) (cirQ κ ξ freq s) hq).symm

theorem cirPhi_derivative_y (κ ξ ν freq s y : ℝ) :
    HasDerivAt (cirPhi κ ξ ν freq s) (-cirD κ ξ freq s*cirPhi κ ξ ν freq s y) y := by
  convert (((hasDerivAt_id y).const_mul (cirD κ ξ freq s)).const_sub
    (-ν*Real.log (cirQ κ ξ freq s))).exp using 1
  · rfl
  · simp [cirPhi]; ring

theorem cirPhi_second_y (κ ξ ν freq s y : ℝ) :
    HasDerivAt (fun v=>-cirD κ ξ freq s*cirPhi κ ξ ν freq s v)
      ((cirD κ ξ freq s)^2*cirPhi κ ξ ν freq s y) y := by
  convert (cirPhi_derivative_y κ ξ ν freq s y).const_mul (-cirD κ ξ freq s) using 1 <;> ring

theorem cirPhi_derivative_time (κ θ ξ ν freq s y : ℝ)
    (hκ : 0<κ) (hfreq : 0≤freq) (hs : 0≤s) (hν : ν*ξ^2/2=κ*θ) :
    HasDerivAt (fun u=>cirPhi κ ξ ν freq u y)
      (κ*(θ-y)*(-cirD κ ξ freq s*cirPhi κ ξ ν freq s y)+
        ξ^2*y/2*((cirD κ ξ freq s)^2*cirPhi κ ξ ν freq s y)) s := by
  have hq := cirQ_positive κ ξ freq s hκ hfreq hs
  have hlog := (cirQ_derivative κ ξ freq s hκ).log hq.ne'
  have h := ((hlog.const_mul (-ν)).sub ((cirD_derivative κ ξ freq s hκ hfreq hs).mul_const y)).exp
  convert h using 1
  · rfl
  · let D := cirD κ ξ freq s
    let F := cirPhi κ ξ ν freq s y
    change κ * (θ - y) * (-D * F) + ξ ^ 2 * y / 2 * (D ^ 2 * F) =
      F * (-ν * (ξ ^ 2 * cirN κ freq s / 2 / cirQ κ ξ freq s) -
        (-κ * D - ξ ^ 2 / 2 * D ^ 2) * y)
    have hD : ξ ^ 2 * cirN κ freq s / 2 / cirQ κ ξ freq s = ξ ^ 2 / 2 * D := by
      dsimp [D, cirD]
      ring
    rw [← laplace_backward_algebra κ θ ξ ν D y F hν, hD]
    ring

theorem cirPhi_initial (κ ξ ν freq y : ℝ) :
    cirPhi κ ξ ν freq 0 y=Real.exp (-freq*y) := by
  simp [cirPhi,cirD,cirN,cirQ,cirC]

theorem cirPhi_nonnegative (κ ξ ν freq s y : ℝ) : 0≤cirPhi κ ξ ν freq s y :=
  (Real.exp_pos _).le

theorem cirPhi_kernel (κ ξ ν freq s y : ℝ) (hκ : 0<κ) (hfreq : 0≤freq) (hs : 0≤s) :
    cirPhi κ ξ ν freq s y=laplaceKernel (cirC κ ξ s) (y*Real.exp (-κ*s)) ν freq := by
  have hq := cirQ_positive κ ξ freq s hκ hfreq hs
  unfold cirPhi laplaceKernel
  rw [sub_eq_add_neg,Real.exp_add,Real.rpow_def_of_pos (show 0<1+cirC κ ξ s*freq from hq)]
  congr 1
  · unfold cirQ; congr 1 <;> ring
  · unfold cirD cirN cirQ; congr 1 <;> ring

-- A direct adaptation of ActualMomentEvolution + ActualACTimeTest,
-- valid also for the nonperiodic law moments. M,D are explicit functions.
theorem initial_evolution_AC (M D : ℝ→ℝ) (T : ℝ) (hT : 0<T)
    (hi : IntervalIntegrable D volume 0 T)
    (he : ∀ t∈Icc 0 T,M t-M 0=∫ u in 0..t,D u) :
    AbsolutelyContinuousOnInterval M 0 T := by
  have h0 : (0:ℝ)∈uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl,hT.le⟩
  have hp := hi.absolutelyContinuousOnInterval_intervalIntegral h0
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => M 0) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => M 0)).contDiffOn.absolutelyContinuousOnInterval
  apply (hc.add hp).congr
  intro x hx
  rw [uIcc_of_le hT.le] at hx
  have hh := he x hx
  change M 0+(∫ u in 0..x,D u)=M x
  linarith

theorem initial_evolution_derivative_ae (M D : ℝ→ℝ) (T : ℝ) (hT : 0<T)
    (hi : IntervalIntegrable D volume 0 T)
    (he : ∀ t∈Icc 0 T,M t-M 0=∫ u in 0..t,D u) :
    ∀ᵐ t : ℝ,t∈Icc 0 T → HasDerivAt M (D t) t := by
  have h0 : (0:ℝ)∈uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨le_rfl,hT.le⟩
  have hn0 : ∀ᵐ t : ℝ,t≠0 := by simp [ae_iff]
  have hnT : ∀ᵐ t : ℝ,t≠T := by simp [ae_iff]
  filter_upwards [hi.ae_hasDerivAt_integral,hn0,hnT] with t hd ht0 htT
  intro ht
  have hti : t∈Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htT⟩
  have htI : t∈uIcc 0 T := by simpa [uIcc_of_le hT.le] using ht
  apply ((hd htI 0 h0).const_add (M 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hti] with x hx
  change M x=M 0+(∫ u in 0..x,D u)
  linarith [he x ⟨hx.1.le,hx.2.le⟩]

theorem initial_evolution_AC_multiplier (M D α : ℝ→ℝ) (T a b : ℝ) (hT : 0<T)
    (hi : IntervalIntegrable D volume 0 T)
    (he : ∀ t∈Icc 0 T,M t-M 0=∫ u in 0..t,D u)
    (ha : a∈Icc 0 T) (hb : b∈Icc 0 T) (hab : a≤b)
    (hα : AbsolutelyContinuousOnInterval α a b) :
    α b*M b-α a*M a=∫ t in a..b,deriv α t*M t+α t*D t := by
  have hsub : uIcc a b⊆uIcc 0 T := by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact fun x hx=>⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have hM := (initial_evolution_AC M D T hT hi he).mono hsub
  rw [←hα.integral_deriv_mul_eq_sub hM]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [initial_evolution_derivative_ae M D T hT hi he] with t hd
  intro ht
  have htI : t∈Icc 0 T := by
    have hh := hsub (uIoc_subset_uIcc ht)
    simpa [uIcc_of_le hT.le] using hh
  rw [(hd htI).deriv]

-- Instantiate the AC product rule on the actual G0 whole-space law.
theorem whole_space_lawMoment_AC_multiplier
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (α : ℝ→ℝ) (a b : ℝ)
    (ha : a∈Icc 0 d.T) (hb : b∈Icc 0 d.T) (hab : a≤b)
    (hα : AbsolutelyContinuousOnInterval α a b) :
    α b*C.lawMoment φ b-α a*C.lawMoment φ a=
      ∫ t in a..b,deriv α t*C.lawMoment φ t+α t*C.generatorMoment φ t := by
  apply initial_evolution_AC_multiplier _ _ _ d.T a b hT _ _ ha hb hab hα
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (C.generatorMoment_integrable H φ hφ hc)
  · intro t ht
    have hh := C.lawMoment_initial_evolution H φ hφ hc t ht
    simpa only [OriginalLSVCoefficientValues.WholeSpaceDensityCurve.lawMoment,C.initial] using hh


end
end LSV.HestonPreparation
