/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxDataFamily

/-! Read physical representatives of a compatible Bochner flux family. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" j "]" => (Lp ℝ 2 μ[j] : Type)
local notation "F[" j "]" => (Lp (H[j] × H[j]) 2 τ : Type)
local notation "U" => cirUniformFluxDataFamily (T := T) hν hr heavy

/-- The two components of a uniform flux family coincide as physical functions across centers. -/
theorem cirUniformFluxDataFamily_changeCenter_ae (u : U) (j k : ℤ) :
    ∀ᵐ t ∂τ, ((u.val j t).1 =ᵐ[μ[j]] (u.val k t).1) ∧ ((u.val j t).2 =ᵐ[μ[j]] (u.val k t).2) := by
  let P := cirEnergyPivot_changeCenter hν hr heavy k j
  let R : (H[k] × H[k]) →L[ℝ] (H[j] × H[j]) := P.prodMap P
  have hCenter := (mem_uniformCompatibleFamily_iff (cirBochnerFluxData_changeCenter (T := T) hν hr heavy) u.val).mp u.prop
  have hEq : R.compLpL 2 τ (u.val k) = u.val j := hCenter k j
  have hP (f : H[k]) : P f =ᵐ[μ[j]] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (cirEnergyMeasure_center_le hν hr (k : ℝ) (j : ℝ) heavy) f
  filter_upwards [R.coeFn_compLpL (u.val k)] with t ht
  have hE : u.val j t = R (u.val k t) := (congrArg (fun f : F[j] => f t) hEq).symm.trans ht
  have h₁ : (u.val j t).1 = P (u.val k t).1 := congrArg Prod.fst hE
  have h₂ : (u.val j t).2 = P (u.val k t).2 := congrArg Prod.snd hE
  exact ⟨(EventuallyEq.of_eq (congrArg (fun f : H[j] => (f : (ℝ × ℝ) → ℝ)) h₁)).trans (hP _),
    (EventuallyEq.of_eq (congrArg (fun f : H[j] => (f : (ℝ × ℝ) → ℝ)) h₂)).trans (hP _)⟩

end DufetelleMath.MathematicalFinance
