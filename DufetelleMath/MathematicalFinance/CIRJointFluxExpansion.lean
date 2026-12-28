/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRelativeMomentExpansion
import Foundations.Analysis.AnalyticFluxCombination

/-! Joint expansion of the normalized price and covariance sources. -/

open Metric
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis.PointwiseBanachAlgebra

variable {Z Ω : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : PointwiseBanachAlgebraData Z Ω)

/-- Forget the norm rescaling of the scalar algebra in the two operator inputs. -/
noncomputable def toBaseCLM : PointwiseBanachAlgebra D →L[ℝ] Z :=
  LinearMap.mkContinuous
    ({ toFun := fun x => x.val
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : PointwiseBanachAlgebra D →ₗ[ℝ] Z)
    1 (fun x => (norm_val_le x).trans_eq (one_mul _).symm)

@[simp] theorem toBaseCLM_apply (x : PointwiseBanachAlgebra D) :
    toBaseCLM D x = x.val := rfl

end DufetelleMath.Analysis.PointwiseBanachAlgebra

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Z Y Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y)

local notation "A" => PointwiseBanachAlgebra D
local notation "E" => (A × X)
local notation "H" => ContinuousLinearMap.fst ℝ A X
local notation "U" => ContinuousLinearMap.snd ℝ A X
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp (p.comp U)
local notation "K" => (PointwiseBanachAlgebra.ofBaseCLM D).comp (k.comp U)
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)

/-- The normalized pair at the reference is the constant pair of units. -/
theorem cirRelativeMomentProfiles_zero (h : HasCIRRelativeMomentExpansion D p k) :
    cirRelativeFluxProfiles 0 H P K 0 = (1,1) := by
  obtain ⟨r,C,hr,_,_,hq,_⟩ := h.2.2
  have hh := hq 0 (mem_ball_self hr)
  simpa only [map_zero,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    norm_le_zero_iff,sub_eq_zero] using hh

/-- On the product of the market algebra and the two-weight state, the joint
variation has both the pure profile variation and the direct state variation.
The norm of the flux space controls the entire two-weight output jet. -/
def HasCIRJointFluxExpansion : Prop :=
  let f := cirRelativeFluxProfiles 0 H P K
  let L := H + P - K
  let d := L.prod ((1/2 : ℝ) • L)
  let g (x : E) := S (J (f x)) + B (J (f x)) x.2
  let Dg := (S.comp J).comp d + (B (J (1,1))).comp U
  let R (x : E) := g x - S (J (1,1)) - Dg x
  g 0 = S (J (1,1)) ∧ AnalyticAt ℝ g 0 ∧ HasFDerivAt g Dg 0 ∧
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    (∀ x ∈ ball (0 : E) r, ‖R x‖ ≤ C*‖x‖^2) ∧
    ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r,
      ‖R x-R y‖ ≤ C*max ‖x‖ ‖y‖*‖x-y‖

theorem hasCIRJointFluxExpansion (h : HasCIRRelativeMomentExpansion D p k) :
    HasCIRJointFluxExpansion D p k S B := by
  let f := cirRelativeFluxProfiles 0 H P K
  let g (x : E) := S (J (f x)) + B (J (f x)) x.2
  have he : f 0 = (1,1) := cirRelativeMomentProfiles_zero D p k h
  have hg : g 0 = S (J (1,1)) := by
    change S (J (f 0)) + B (J (f 0)) 0 = _
    rw [he,map_zero,add_zero]
  have result := analyticFluxCombination (S.comp J) (B.comp J) U h.1 h.2.1
  refine ⟨hg,?_⟩
  have hsnd (x : E) : U x = x.2 := rfl
  simpa only [ContinuousLinearMap.comp_apply, hsnd,
    cirRelativeMomentProfiles_zero D p k h, Prod.snd_zero, map_zero, add_zero] using result

end DufetelleMath.MathematicalFinance.BanachLSV
