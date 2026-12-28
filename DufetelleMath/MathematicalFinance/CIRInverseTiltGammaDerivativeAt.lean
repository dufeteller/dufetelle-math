/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltGammaTaylor

/-! Differentiability of the inverse tilt throughout the original gamma pivot. -/

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

private theorem hasDerivAt_inverseTilt (y a : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-z*y/2)) ((-y/2)*Real.exp (-a*y/2)) a := by
  have H := ((hasDerivAt_id a).const_mul (-y/2)).exp
  convert H using 1
  · funext x
    exact congrArg Real.exp (by change -x*y/2 = (-y/2)*x; ring)
  · rw [id_eq,mul_one,mul_comm (Real.exp _)]
    exact congrArg (fun z : ℝ => (-y/2)*Real.exp z) (by ring)

private theorem norm_inverseTilt_remainder_le {α β y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hy : 0 ≤ y) :
    ‖Real.exp (-β*y/2)-Real.exp (-α*y/2)-(β-α)*((-y/2)*Real.exp (-α*y/2))‖ ≤
      ((β-α)^2/4)*y^2 := by
  let f (z : ℝ) := Real.exp (-z*y/2)
  let d := (-y/2)*f α
  let R (z : ℝ) := f z-f α-(z-α)*d
  let I := Icc (min α β) (max α β)
  have hD (z : ℝ) : HasDerivAt R ((-y/2)*(f z-f α)) z := by
    have H := ((hasDerivAt_inverseTilt y z).sub_const (f α)).sub
      (((hasDerivAt_id z).sub_const α).mul_const d)
    refine H.congr_deriv ?_
    dsimp only [d]
    ring
  have hBound (z : ℝ) (hz : z ∈ I) : ‖deriv R z‖ ≤ (y/2)*(|β-α| * (y/2)) := by
    have hz₀ : 0 ≤ z := (le_min hα hβ).trans hz.1
    have hAbs : |z-α| ≤ |β-α| := by
      rcases le_total α β with hab | hba
      · have hz₁ : α ≤ z := (min_eq_left hab).symm.le.trans hz.1
        have hz₂ : z ≤ β := hz.2.trans (max_eq_right hab).le
        rwa [abs_of_nonneg (sub_nonneg.mpr hz₁),abs_of_nonneg (sub_nonneg.mpr hab),sub_le_sub_iff_right]
      · have hz₁ : β ≤ z := (min_eq_right hba).symm.le.trans hz.1
        have hz₂ : z ≤ α := hz.2.trans (max_eq_left hba).le
        rw [abs_of_nonpos (sub_nonpos.mpr hz₂),abs_of_nonpos (sub_nonpos.mpr hba)]
        linarith
    have hf := (cirInverseTilt_increment_le_factor hz₀ hα hy).trans
      (mul_le_mul_of_nonneg_right hAbs (by positivity))
    rw [(hD z).deriv,norm_mul,Real.norm_of_nonpos (by linarith : -y/2 ≤ 0),
      neg_div,neg_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have haI : α ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have hbI : β ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have hStep := (convex_Icc (min α β) (max α β)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hD z).differentiableAt) hBound haI hbI
  have hZero : R α = 0 := by simp [R]
  change ‖R β‖ ≤ _
  calc
    ‖R β‖ ≤ (y/2)*(|β-α| * (y/2))*‖β-α‖ := by simpa only [hZero,sub_zero] using hStep
    _ = _ := by rw [Real.norm_eq_abs,show (β-α)^2 = |β-α|^2 from (sq_abs _).symm]; ring

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "A" => (Lp ℝ 2 γ : Type)

include hν hr in
theorem memLp_cirInverseTiltGammaSlope (α : ℝ) (hα : 0 ≤ α) :
    MemLp (fun y : ℝ => (-y/2)*Real.exp (-α*y/2)) 2 γ := by
  refine ((memLp_cirGammaFactor hν hr).const_smul (1/2 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
  have he : Real.exp (-α*y/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change ‖(-y/2)*Real.exp (-α*y/2)‖ ≤ (1/2)*y
  rw [norm_mul,Real.norm_of_nonpos (by linarith : -y/2 ≤ 0),neg_div,neg_neg,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_of_le_one_right (by positivity) he).trans_eq (by ring)

noncomputable def cirInverseTiltGammaSlope (α : ℝ) (hα : 0 ≤ α) : A :=
  (memLp_cirInverseTiltGammaSlope hν hr α hα).toLp _

/-- Uniform quadratic expansion about any nonnegative tilt in the original gamma square norm. -/
theorem norm_cirInverseTiltGammaClass_remainder_le (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let y₂ := (memLp_cirGammaFactorSq hν hr).toLp (fun y : ℝ => y^2)
    ‖cirInverseTiltGammaClass hν hr β hβ-cirInverseTiltGammaClass hν hr α hα-
      (β-α) • cirInverseTiltGammaSlope hν hr α hα‖ ≤ ((β-α)^2/4)*‖y₂‖ := by
  intro y₂
  let U := cirInverseTiltGammaClass hν hr β hβ
  let V := cirInverseTiltGammaClass hν hr α hα
  let W := cirInverseTiltGammaSlope hν hr α hα
  change ‖U-V-(β-α) • W‖ ≤ ((β-α)^2/4)*‖y₂‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (U-V) ((β-α) • W),Lp.coeFn_sub U V,Lp.coeFn_smul (β-α) W,
    (memLp_cirInverseTilt_gamma hν hr β hβ).coeFn_toLp,(memLp_cirInverseTilt_gamma hν hr α hα).coeFn_toLp,
    (memLp_cirInverseTiltGammaSlope hν hr α hα).coeFn_toLp,
    (memLp_cirGammaFactorSq hν hr).coeFn_toLp,ae_nonneg_gammaMeasure ν rate]
    with y hR hUV hW hU hV hDeriv hy₂ hy
  change U y = Real.exp (-β*y/2) at hU
  change V y = Real.exp (-α*y/2) at hV
  change W y = (-y/2)*Real.exp (-α*y/2) at hDeriv
  change y₂ y = y^2 at hy₂
  rw [hR,Pi.sub_apply,hUV,Pi.sub_apply,hW,Pi.smul_apply,smul_eq_mul,hU,hV,hDeriv,hy₂,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_inverseTilt_remainder_le hα hβ hy

/-- The nonnegative tilt path is differentiable with its actual original-gamma profile. -/
theorem hasDerivWithinAt_cirInverseTiltGammaClass (α : ℝ) (hα : 0 ≤ α) :
    let f (b : ℝ) := if hb : 0 ≤ b then cirInverseTiltGammaClass hν hr b hb else cirInverseTiltGammaClass hν hr 0 le_rfl
    HasDerivWithinAt f (cirInverseTiltGammaSlope hν hr α hα) (Ici 0) α := by
  intro f
  let D := cirInverseTiltGammaSlope hν hr α hα
  let y₂ := (memLp_cirGammaFactorSq hν hr).toLp (fun y : ℝ => y^2)
  let R (b : ℝ) := f b-f α-(b-α) • D
  have hO : R =O[𝓝[Ici (0 : ℝ)] α] fun b => (b-α)^2 := by
    refine isBigO_iff.mpr ⟨‖y₂‖/4,?_⟩
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hpos : 0 ≤ b := hb
    have hb' : f b = cirInverseTiltGammaClass hν hr b hpos := dite_eq_left hpos
    have ha' : f α = cirInverseTiltGammaClass hν hr α hα := dite_eq_left hα
    change ‖f b-f α-(b-α) • D‖ ≤ (‖y₂‖/4)*‖(b-α)^2‖
    rw [hb',ha',Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_cirInverseTiltGammaClass_remainder_le hν hr α b hα hpos).trans_eq (by ring)
  have hSub : Tendsto (fun b : ℝ => b-α) (𝓝[Ici (0 : ℝ)] α) (𝓝 (α-α)) :=
    ((continuous_id : Continuous (id : ℝ → ℝ)).sub continuous_const).continuousAt.continuousWithinAt
  have hz : Tendsto (fun b : ℝ => b-α) (𝓝[Ici (0 : ℝ)] α) (𝓝 0) := by
    simpa only [sub_self] using hSub
  have hSmall : (fun b : ℝ => (b-α)^2) =o[𝓝[Ici (0 : ℝ)] α] fun b => b-α :=
    (isLittleO_pow_id (by decide : 1 < 2)).comp_tendsto hz
  exact hasDerivWithinAt_iff_isLittleO.mpr (hO.trans_isLittleO hSmall)

end DufetelleMath.MathematicalFinance
