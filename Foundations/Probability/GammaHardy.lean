/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GammaPowerMoments
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! The gamma Hardy inequalities and the stationary gamma current. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.Probability

/-- The derivative of the gamma weight in the interior of its support. -/
theorem hasDerivAt_gammaPDFReal_interior (ν rate y : ℝ) (hy : 0 < y) :
    HasDerivAt (gammaPDFReal ν rate) (((ν-1)/y-rate)*gammaPDFReal ν rate y) y := by
  let c := rate^ν/(Real.Gamma ν)
  have he : gammaPDFReal ν rate =ᶠ[𝓝 y] fun z => c*z^(ν-1)*Real.exp (-(rate*z)) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    simp only [gammaPDFReal,ite_eq_left (show 0 ≤ z from hz.le),c]
  have hP := (Real.hasDerivAt_rpow_const (x := y) (p := ν-1) (.inl hy.ne')).const_mul c
  have hE : HasDerivAt (fun z : ℝ => Real.exp (-(rate*z))) (Real.exp (-(rate*y))*(-rate)) y := by
    simpa using ((hasDerivAt_id y).const_mul rate).neg.exp
  refine (HasDerivAt.congr_of_eventuallyEq ?_ he)
  rw [he.eq_of_nhds]
  convert hP.fun_mul hE using 1
  have h := Real.rpow_sub_one hy.ne' (ν-1)
  rw [h]
  ring

/-- The CIR diffusion weight has the equilibrium gamma current. -/
theorem hasDerivAt_mul_gammaPDFReal_interior (ν rate y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => z*gammaPDFReal ν rate z) ((ν-rate*y)*gammaPDFReal ν rate y) y := by
  have hId : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
  convert hId.fun_mul (hasDerivAt_gammaPDFReal_interior ν rate y hy) using 1
  field_simp
  ring

private theorem integrable_of_continuousOn_positive_compact
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0) {f : ℝ → ℝ}
    (hC : ContinuousOn f (Ioi 0)) (hZ : ∀ x ∉ K, f x = 0) :
    Integrable f volume :=
  ((hC.mono hKpos).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hZ

private theorem integral_weighted_square_deriv_zero
    (w w' f : ℝ → ℝ)
    (hw : ∀ y > 0, HasDerivAt w (w' y) y)
    (hw' : ContinuousOn w' (Ioi 0)) (hf : ContDiff ℝ ∞ f)
    (hfS : HasCompactSupport f) (hfpos : tsupport f ⊆ Ioi 0) :
    (∫ y, w' y*(f y)^2 + 2*w y*f y*deriv f y) = 0 := by
  let K := tsupport f
  have hK : IsCompact K := hfS
  have hC : ContinuousOn w (Ioi 0) := fun y hy => (hw y hy).continuousAt.continuousWithinAt
  have hF := ((contDiff_infty_iff_deriv.mp hf).2).continuous
  have hZ (x : ℝ) (hx : x ∉ K) : f x = 0 := notMem_support.mp (fun h => hx (subset_closure h))
  have iF : Integrable (fun y => w y*(f y)^2) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos
      (hC.mul (hf.continuous.continuousOn.pow 2)) (fun x hx => by simp [hZ x hx])
  have iD : Integrable (fun y => w' y*(f y)^2+2*w y*f y*deriv f y) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos
      ((hw'.mul (hf.continuous.continuousOn.pow 2)).add
        (((continuousOn_const.mul hC).mul hf.continuous.continuousOn).mul hF.continuousOn))
      (fun x hx => by simp [hZ x hx])
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) iD iF
  by_cases hx : x ∈ K
  · have hD := (hw x (hfpos hx)).fun_mul (((hf.differentiable (by simp) x).hasDerivAt).fun_pow 2)
    convert hD using 1
    norm_num
    ring
  · have hFx : (fun y => w y*(f y)^2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx)] with y hy
      simp [hZ y hy]
    have hA : HasDerivAt (fun y => w y*(f y)^2) 0 x :=
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hFx
    simpa [hZ x hx] using hA

/-- The sharp gamma Hardy constants in the two directions used by the
CIR weighted form, on the compactly supported interior test core. -/
theorem gammaPDFReal_hardy_interior_core
    {ν rate : ℝ} (hν : 1 < ν) (hrate : 0 < rate) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfS : HasCompactSupport f) (hfpos : tsupport f ⊆ Ioi 0) :
    let π := gammaPDFReal ν rate
    let M := ∫ y, (f y)^2*π y
    let E := ∫ y, y*(deriv f y)^2*π y
    (∫ y, y*(f y)^2*π y) ≤ (2*ν/rate)*M+(4/rate^2)*E ∧
      (∫ y, (f y)^2/y*π y) ≤ (2*rate/(ν-1))*M+(4/(ν-1)^2)*E := by
  intro π M E
  let K := tsupport f
  have hK : IsCompact K := hfS
  have hpos : 0 < ν-1 := by linarith
  have hπ (y : ℝ) (hy : 0 < y) : HasDerivAt π (((ν-1)/y-rate)*π y) y :=
    hasDerivAt_gammaPDFReal_interior ν rate y hy
  have hπC : ContinuousOn π (Ioi 0) := fun y hy => (hπ y hy).continuousAt.continuousWithinAt
  have hyC : ContinuousOn (id : ℝ → ℝ) (Ioi 0) := continuous_id.continuousOn
  have hyinv : ContinuousOn (fun y : ℝ => (ν-1)/y) (Ioi 0) :=
    continuousOn_const.div hyC (fun y hy => ne_of_gt hy)
  have hfC : ContinuousOn f (Ioi 0) := hf.continuous.continuousOn
  have hdC : ContinuousOn (deriv f) (Ioi 0) := ((contDiff_infty_iff_deriv.mp hf).2).continuous.continuousOn
  have hZ (x : ℝ) (hx : x ∉ K) : f x = 0 := notMem_support.mp (fun h => hx (subset_closure h))
  have hDZ (x : ℝ) (hx : x ∉ K) : deriv f x = 0 := deriv_of_notMem_tsupport hx
  have iM : Integrable (fun y => (f y)^2*π y) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos ((hfC.pow 2).mul hπC)
      (fun x hx => by simp [hZ x hx])
  have iE : Integrable (fun y => y*(deriv f y)^2*π y) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos ((hyC.mul (hdC.pow 2)).mul hπC)
      (fun x hx => by simp [hDZ x hx])
  have iT : Integrable (fun y => y*(f y)^2*π y) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos ((hyC.mul (hfC.pow 2)).mul hπC)
      (fun x hx => by simp [hZ x hx])
  have iU : Integrable (fun y => (f y)^2/y*π y) volume :=
    integrable_of_continuousOn_positive_compact hK hfpos
      (((hfC.pow 2).div hyC (fun y hy => ne_of_gt hy)).mul hπC) (fun x hx => by simp [hZ x hx])
  let T := ∫ y, y*(f y)^2*π y
  let U := ∫ y, (f y)^2/y*π y
  let D₁ := fun y => 2*y*π y*f y*deriv f y
  let D₂ := fun y => -(2*π y*f y*deriv f y)
  have iD₁ : Integrable D₁ volume :=
    integrable_of_continuousOn_positive_compact hK hfpos
       ((((continuousOn_const.mul hyC).mul hπC).mul hfC).mul hdC)
       (fun x hx => by simp [D₁,hZ x hx])
  have iD₂ : Integrable D₂ volume :=
    integrable_of_continuousOn_positive_compact hK hfpos
       ((((continuousOn_const.mul hπC).mul hfC).mul hdC).neg)
       (fun x hx => by simp [D₂,hZ x hx])
  have hI₁ : rate*T = ν*M + ∫ y, D₁ y := by
    have h := integral_weighted_square_deriv_zero (fun y => y*π y)
      (fun y => (ν-rate*y)*π y) f (hasDerivAt_mul_gammaPDFReal_interior ν rate)
      ((continuousOn_const.sub (continuousOn_const.mul hyC)).mul hπC) hf hfS hfpos
    have he : (fun y => (ν-rate*y)*π y*(f y)^2+2*(y*π y)*f y*deriv f y) =
        fun y => (ν*((f y)^2*π y)-rate*(y*(f y)^2*π y))+D₁ y := by
      funext y
      dsimp only [D₁]
      ring
    rw [he] at h
    change integral volume (((fun y => ν*((f y)^2*π y))-(fun y => rate*(y*(f y)^2*π y)))+D₁) = 0 at h
    rw [integral_add' ((iM.const_mul ν).sub (iT.const_mul rate)) iD₁,
      integral_sub' (iM.const_mul ν) (iT.const_mul rate),integral_const_mul,integral_const_mul] at h
    change ν*M-rate*T+ (∫ y, D₁ y) = 0 at h
    linarith only [h]
  have hI₂ : (ν-1)*U = rate*M+∫ y, D₂ y := by
    have h := integral_weighted_square_deriv_zero π (fun y => ((ν-1)/y-rate)*π y) f hπ
      ((hyinv.sub continuousOn_const).mul hπC) hf hfS hfpos
    have he : (fun y => ((ν-1)/y-rate)*π y*(f y)^2+2*π y*f y*deriv f y) =
        fun y => ((ν-1)*((f y)^2/y*π y)-rate*((f y)^2*π y))-D₂ y := by
      funext y
      dsimp only [D₂]
      ring
    rw [he] at h
    change integral volume (((fun y => (ν-1)*((f y)^2/y*π y))-(fun y => rate*((f y)^2*π y)))-D₂) = 0 at h
    rw [integral_sub' ((iU.const_mul (ν-1)).sub (iM.const_mul rate)) iD₂,
      integral_sub' (iU.const_mul (ν-1)) (iM.const_mul rate),integral_const_mul,integral_const_mul] at h
    change (ν-1)*U-rate*M-(∫ y, D₂ y) = 0 at h
    linarith only [h]
  have hY₁ (y : ℝ) (hy : y ∈ K) :
      D₁ y ≤ (rate/2)*(y*(f y)^2*π y)+(2/rate)*(y*(deriv f y)^2*π y) := by
    have hrate₂ : 0 < rate/2 := by positivity
    have hsq := sq_nonneg ((rate/2)*f y-deriv f y)
    have hY : 2*f y*deriv f y ≤ (rate/2)*(f y)^2+(2/rate)*(deriv f y)^2 := by
      apply (le_of_mul_le_mul_left ?_ hrate₂)
      apply sub_nonneg.mp
      convert hsq using 1
      field_simp
      ring
    have hh := mul_le_mul_of_nonneg_left hY
      (mul_nonneg (hfpos hy).le (gammaPDFReal_nonneg (a := ν) (by linarith only [hν]) hrate y))
    dsimp only [D₁]
    nlinarith only [hh]
  have hY₂ (y : ℝ) (hy : y ∈ K) :
      D₂ y ≤ ((ν-1)/2)*((f y)^2/y*π y)+(2/(ν-1))*(y*(deriv f y)^2*π y) := by
    have hy' : 0 < y := hfpos hy
    have hp : 0 < (ν-1)/2 := by positivity
    have hs : 0 ≤ (((ν-1)/2)*f y+y*deriv f y)^2 := sq_nonneg _
    have hY : -(2*f y*deriv f y) ≤ ((ν-1)/2)*((f y)^2/y)+(2/(ν-1))*(y*(deriv f y)^2) := by
      apply le_of_mul_le_mul_left ?_ (mul_pos hp hy')
      field_simp [hpos.ne',hy'.ne']
      nlinarith only [hs]
    have hh := mul_le_mul_of_nonneg_right hY (gammaPDFReal_nonneg (a := ν) (by linarith only [hν]) hrate y)
    dsimp only [D₂]
    nlinarith only [hh]
  have hL₁ : (∫ y, D₁ y) ≤ (rate/2)*T+(2/rate)*E := by
    have h := integral_mono iD₁ ((iT.const_mul (rate/2)).add (iE.const_mul (2/rate))) (fun y => by
      by_cases hy : y ∈ K
      · exact hY₁ y hy
      · simp [D₁,hZ y hy,hDZ y hy])
    simp only [Pi.add_apply] at h
    rw [integral_add (iT.const_mul (rate/2)) (iE.const_mul (2/rate)),
      integral_const_mul,integral_const_mul] at h
    exact h
  have hL₂ : (∫ y, D₂ y) ≤ ((ν-1)/2)*U+(2/(ν-1))*E := by
    have h := integral_mono iD₂ ((iU.const_mul ((ν-1)/2)).add (iE.const_mul (2/(ν-1)))) (fun y => by
      by_cases hy : y ∈ K
      · exact hY₂ y hy
      · simp [D₂,hZ y hy,hDZ y hy])
    simp only [Pi.add_apply] at h
    rw [integral_add (iU.const_mul ((ν-1)/2)) (iE.const_mul (2/(ν-1))),
      integral_const_mul,integral_const_mul] at h
    exact h
  constructor
  · change T ≤ _
    apply le_of_mul_le_mul_left ?_ (show 0 < rate/2 by positivity)
    calc
      _ ≤ ν*M+(2/rate)*E := by linarith only [hI₁,hL₁]
      _ = _ := by
        field_simp
        ring
  · change U ≤ _
    apply le_of_mul_le_mul_left ?_ (show 0 < (ν-1)/2 by positivity)
    calc
      _ ≤ rate*M+(2/(ν-1))*E := by linarith only [hI₂,hL₂]
      _ = _ := by
        field_simp [hpos.ne']
        ring

/-- Multiplication by the factor shifts the gamma shape up by one. -/
theorem mul_gammaPDFReal_eq_gammaPDFReal_succ {ν rate y : ℝ} (hν : 1 < ν)
    (hr : 0 < rate) (hy : 0 < y) :
    y*gammaPDFReal ν rate y = (ν/rate)*gammaPDFReal (ν+1) rate y := by
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos (by linarith)
  simp only [gammaPDFReal,ite_eq_left hy.le,Real.Gamma_add_one (show ν ≠ 0 by linarith),add_sub_cancel_right]
  rw [Real.rpow_add hr,Real.rpow_one,show ν = ν-1+1 by ring,Real.rpow_add hy,Real.rpow_one]
  field_simp [hG.ne',hr.ne',show ν ≠ 0 by linarith]
  ring_nf

private theorem compact_gamma_weight_factor_integrable
    {ν rate : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Ioi 0)) (hg0 : ∀ x ∉ K, g x = 0) :
    Integrable (fun y => g y * gammaPDFReal ν rate y) volume := by
  have hπ : ContinuousOn (gammaPDFReal ν rate) (Ioi 0) := fun y hy =>
    (hasDerivAt_gammaPDFReal_interior ν rate y hy).continuousAt.continuousWithinAt
  exact (((hg.mul hπ).mono hKpos).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    (fun y hy => by simp [hg0 y hy])

private theorem integral_gamma_weight_tilt
    {ν rate : ℝ} (hν : 1 < ν) (hrate : 0 < rate) {K : Set ℝ} (hK : IsCompact K)
    (hKpos : K ⊆ Ioi 0) (g : ℝ → ℝ) (hg : ContinuousOn g (Ioi 0)) (hg0 : ∀ x ∉ K, g x = 0) :
    (∫ y, g y*((1+y)*gammaPDFReal ν rate y)) =
      (∫ y, g y*gammaPDFReal ν rate y)+(ν/rate)*(∫ y, g y*gammaPDFReal (ν+1) rate y) := by
  have i₁ := compact_gamma_weight_factor_integrable (ν := ν) (rate := rate) hK hKpos g hg hg0
  have i₂ := compact_gamma_weight_factor_integrable (ν := ν+1) (rate := rate) hK hKpos g hg hg0
  have he : (fun y => g y*((1+y)*gammaPDFReal ν rate y)) =
      fun y => g y*gammaPDFReal ν rate y+(ν/rate)*(g y*gammaPDFReal (ν+1) rate y) := by
    funext y
    by_cases hy : y ∈ K
    · have h := mul_gammaPDFReal_eq_gammaPDFReal_succ hν hrate (hKpos hy)
      linear_combination g y*h
    · simp [hg0 y hy]
  rw [he,integral_add i₁ (i₂.const_mul _),integral_const_mul]

/-- The second CIR energy weight is a positive mixture of two gamma
shapes. Both Hardy inequalities retain explicit constants in that
weighted energy. -/
theorem gammaPDFReal_one_add_factor_hardy_interior_core
    {ν rate : ℝ} (hν : 1 < ν) (hrate : 0 < rate) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfS : HasCompactSupport f) (hfpos : tsupport f ⊆ Ioi 0) :
    let π := fun y => (1+y)*gammaPDFReal ν rate y
    let M := ∫ y, (f y)^2*π y
    let E := ∫ y, y*(deriv f y)^2*π y
    (∫ y, y*(f y)^2*π y) ≤ (2*(ν+1)/rate)*M+(4/rate^2)*E ∧
      (∫ y, (f y)^2/y*π y) ≤ (2*rate/(ν-1))*M+(4/(ν-1)^2)*E := by
  intro π M E
  let K := tsupport f
  have hK : IsCompact K := hfS
  have hν₁ : 1 < ν+1 := by linarith
  have hν₀ : 0 < ν := by linarith
  have hfC : ContinuousOn f (Ioi 0) := hf.continuous.continuousOn
  have hdC : ContinuousOn (deriv f) (Ioi 0) := ((contDiff_infty_iff_deriv.mp hf).2).continuous.continuousOn
  have hyC : ContinuousOn id (Ioi (0:ℝ)) := continuous_id.continuousOn
  have hZ (x : ℝ) (hx : x ∉ K) : f x = 0 := notMem_support.mp (fun h => hx (subset_closure h))
  have hdZ (x : ℝ) (hx : x ∉ K) : deriv f x = 0 := deriv_of_notMem_tsupport hx
  have hMass := integral_gamma_weight_tilt hν hrate hK hfpos (fun y => (f y)^2)
    (hfC.pow 2) (fun x hx => by simp [hZ x hx])
  have hEnergy := integral_gamma_weight_tilt hν hrate hK hfpos (fun y => y*(deriv f y)^2)
    (hyC.mul (hdC.pow 2)) (fun x hx => by simp [hdZ x hx])
  have hMoment := integral_gamma_weight_tilt hν hrate hK hfpos (fun y => y*(f y)^2)
    (hyC.mul (hfC.pow 2)) (fun x hx => by simp [hZ x hx])
  have hInv := integral_gamma_weight_tilt hν hrate hK hfpos (fun y => (f y)^2/y)
    ((hfC.pow 2).div hyC (fun y hy => ne_of_gt hy)) (fun x hx => by simp [hZ x hx])
  obtain ⟨hT,hV⟩ := gammaPDFReal_hardy_interior_core hν hrate f hf hfS hfpos
  obtain ⟨hT₁,hV₁⟩ := gammaPDFReal_hardy_interior_core hν₁ hrate f hf hfS hfpos
  have hM₀ : 0 ≤ ∫ y, (f y)^2*gammaPDFReal ν rate y :=
    integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (gammaPDFReal_nonneg hν₀ hrate _))
  have hM₁ : 0 ≤ ∫ y, (f y)^2*gammaPDFReal (ν+1) rate y :=
    integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (gammaPDFReal_nonneg (by linarith only [hν₁]) hrate _))
  have hE₁ : 0 ≤ ∫ y, y*(deriv f y)^2*gammaPDFReal (ν+1) rate y := by
    apply integral_nonneg
    intro y
    by_cases hy : y < 0
    · simp [gammaPDFReal,ite_eq_right (not_le.mpr hy)]
    · exact mul_nonneg (mul_nonneg (le_of_not_gt hy) (sq_nonneg _))
        (gammaPDFReal_nonneg (by linarith only [hν₁]) hrate _)
  have hCoeffT : 2*ν/rate ≤ 2*(ν+1)/rate :=
    div_le_div_of_nonneg_right (by linarith) hrate.le
  have hCoeffV : 2*rate/(ν+1-1) ≤ 2*rate/(ν-1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hCoeffE : 4/(ν+1-1)^2 ≤ 4/(ν-1)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  constructor
  · dsimp only [π,M,E]
    rw [hMoment,hMass,hEnergy]
    have hd := mul_le_mul_of_nonneg_left hT₁ (div_nonneg hν₀.le hrate.le)
    have hm := mul_le_mul_of_nonneg_right hCoeffT hM₀
    linarith only [hT,hd,hm]
  · dsimp only [π,M,E]
    rw [hInv,hMass,hEnergy]
    have hv := hV₁.trans (add_le_add
      (mul_le_mul_of_nonneg_right hCoeffV hM₁) (mul_le_mul_of_nonneg_right hCoeffE hE₁))
    have hd := mul_le_mul_of_nonneg_left hv (div_nonneg hν₀.le hrate.le)
    linarith only [hV,hd]

/-- The stationary factor scaled to mean one has exactly the three
moments needed for the rank-one part of the linearized CIR flux. -/
theorem gammaMeasure_normalizedFactor_moments {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    let m := fun y => rate*y/ν
    (∫ y, m y ∂gammaMeasure ν rate) = 1 ∧
    (∫ y, (m y)^2 ∂gammaMeasure ν rate) = 1+1/ν ∧
    (∫ y, (m y)⁻¹ ∂gammaMeasure ν rate) = ν/(ν-1) := by
  intro m
  have hν₀ : 0 < ν := by linarith
  have hΓ := (Real.Gamma_pos_of_pos hν₀).ne'
  have hΓ₁ : Real.Gamma (ν+1) = ν*Real.Gamma ν := Real.Gamma_add_one hν₀.ne'
  have hΓ₂ : Real.Gamma (ν+2) = (ν+1)*ν*Real.Gamma ν := by
    rw [show ν+2 = ν+1+1 by ring,Real.Gamma_add_one (by linarith : ν+1 ≠ 0),hΓ₁]
    ring
  have hΓm : Real.Gamma ν = (ν-1)*Real.Gamma (ν-1) := by
    calc
      Real.Gamma ν = Real.Gamma (ν-1+1) := by rw [sub_add_cancel]
      _ = _ := Real.Gamma_add_one (by linarith : ν-1 ≠ 0)
  have hM₁ := integral_gammaMeasure_rpow (a := ν) (r := rate) (t := 1) hν₀ hr (by positivity)
  have hM₂ := integral_gammaMeasure_rpow (a := ν) (r := rate) (t := 2) hν₀ hr (by positivity)
  have hMi := integral_gammaMeasure_rpow (a := ν) (r := rate) (t := -1) hν₀ hr (by linarith)
  simp only [Real.rpow_one,hΓ₁] at hM₁
  simp only [Real.rpow_two,hΓ₂] at hM₂
  simp only [Real.rpow_neg_one,show ν + -1 = ν-1 by ring] at hMi
  have hInv : (∫ y, y⁻¹ ∂gammaMeasure ν rate) = rate/(ν-1) := by
    rw [hMi,hΓm]
    field_simp [hr.ne',show ν-1 ≠ 0 by linarith,(Real.Gamma_pos_of_pos (by linarith : 0 < ν-1)).ne']
  have hm₁ : m = fun y => (rate/ν)*y := funext (fun y => by dsimp only [m]; ring)
  have hm₁i : (fun y => (m y)⁻¹) = fun y => (ν/rate)*y⁻¹ := by
    funext y
    rw [hm₁,mul_inv_rev,inv_div]
    ring
  constructor
  · rw [hm₁,integral_const_mul,hM₁]
    field_simp [hν₀.ne',hr.ne',hΓ]
  constructor
  · simp only [hm₁,mul_pow,integral_const_mul]
    rw [hM₂]
    field_simp [hν₀.ne',hr.ne',hΓ]
  · rw [hm₁i,integral_const_mul,hInv]
    field_simp [hr.ne',show ν-1 ≠ 0 by linarith]

/-- The gamma current cancels between the crossed derivative and the
rank-one drift. This is the fibre mean identity in the centered
linearized CIR flux. -/
theorem integral_gammaPDFReal_centered_current_cancel {ν rate : ℝ} (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hS : HasCompactSupport u) (hPos : tsupport u ⊆ Ioi 0) :
    (∫ y, y*gammaPDFReal ν rate y*deriv u y) =
      ∫ y, (rate*y-ν)*gammaPDFReal ν rate y*u y := by
  let π := gammaPDFReal ν rate
  let K := tsupport u
  let F := fun y => y*π y*u y
  let A := fun y => (ν-rate*y)*π y*u y
  let B := fun y => y*π y*deriv u y
  have hπ : ContinuousOn π (Ioi 0) := fun y hy =>
    (hasDerivAt_gammaPDFReal_interior ν rate y hy).continuousAt.continuousWithinAt
  have huC := hu.continuous.continuousOn (s := Ioi (0:ℝ))
  have hdC := ((contDiff_infty_iff_deriv.mp hu).2).continuous.continuousOn (s := Ioi (0:ℝ))
  have hyC := continuous_id.continuousOn (s := Ioi (0:ℝ))
  have hZero (y : ℝ) (hy : y ∉ K) : u y = 0 := notMem_support.mp (fun h => hy (subset_closure h))
  have iF : Integrable F volume := by
    have h : IntegrableOn F K volume := (((hyC.mul hπ).mul huC).mono hPos).integrableOn_compact hS
    exact h.integrable_of_forall_notMem_eq_zero (fun y hy => by simp [F,hZero y hy])
  have iA : Integrable A volume :=
    ((((continuousOn_const.sub (continuousOn_const.mul hyC)).mul hπ).mul huC).mono hPos
      |>.integrableOn_compact hS).integrable_of_forall_notMem_eq_zero
        (fun y hy => by simp [hZero y hy])
  have iB : Integrable B volume := by
    have h : IntegrableOn B K volume := (((hyC.mul hπ).mul hdC).mono hPos).integrableOn_compact hS
    exact h.integrable_of_forall_notMem_eq_zero (fun y hy => by simp [B,deriv_of_notMem_tsupport hy])
  have hD (y : ℝ) : HasDerivAt F (A y+B y) y := by
    by_cases hy : y ∈ K
    · exact (hasDerivAt_mul_gammaPDFReal_interior ν rate y (hPos hy)).fun_mul
        (hu.differentiable (by simp) y).hasDerivAt
    · have he : F =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (f := u)).isOpen_compl.mem_nhds (show y ∈ Kᶜ from hy)] with z hz
        simp [F,hZero z hz]
      simpa [A,B,hZero y hy,deriv_of_notMem_tsupport hy] using
        (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq he
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hD (iA.add iB) iF
  rw [integral_add iA iB] at h
  change (∫ y, B y) = _
  rw [eq_neg_of_add_eq_zero_right h,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [A,π]; ring)

/-- A nonnegative finite weight preserves a squared-energy bound under
convergence in measure. No integrability of the weighted limit has to
be supplied to use this lower-semicontinuity estimate. -/
theorem weighted_square_lintegral_le_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ≥0) (hw : AEMeasurable w μ)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, AEMeasurable (f n) μ)
    (hConv : TendstoInMeasure μ f atTop g)
    (C : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hC : Tendsto C atTop (𝓝 B))
    (hBound : ∀ n, (∫⁻ x, (w x:ℝ≥0∞)*ENNReal.ofReal ((f n x)^2) ∂μ) ≤ C n) :
    (∫⁻ x, (w x:ℝ≥0∞)*ENNReal.ofReal ((g x)^2) ∂μ) ≤ B := by
  obtain ⟨s,hs,hPoint⟩ := hConv.exists_seq_tendsto_ae
  let F := fun n x => (w x:ℝ≥0∞)*ENNReal.ofReal ((f (s n) x)^2)
  have hEq : (fun x => (w x:ℝ≥0∞)*ENNReal.ofReal ((g x)^2)) =ᵐ[μ]
      fun x => liminf (fun n => F n x) atTop := by
    filter_upwards [hPoint] with x hx
    have h := (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)
    have hc := ENNReal.continuous_const_mul (a := (w x:ℝ≥0∞)) ENNReal.coe_ne_top
    exact ((hc.tendsto _).comp h).liminf_eq.symm
  have hF (n : ℕ) : AEMeasurable (F n) μ :=
    hw.coe_nnreal_ennreal.mul (((hf (s n)).pow_const (2:ℕ)).ennreal_ofReal)
  rw [lintegral_congr_ae hEq]
  calc
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := lintegral_liminf_le' hF
    _ ≤ liminf (fun n => C (s n)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun n => hBound (s n))
    _ = B := (hC.comp hs.tendsto_atTop).liminf_eq

end DufetelleMath.Probability
