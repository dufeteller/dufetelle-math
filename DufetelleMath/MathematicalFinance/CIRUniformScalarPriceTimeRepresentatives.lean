/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimePhysicalAgreement
import Foundations.Analysis.UniformScalarPriceTimeRepresentative

/-! Common weak price derivative traces and their bounded representatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "w" => cirScalarPriceWeight
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s

/-- Weak differentiation transfers agreement of the price traces to each jet coordinate. -/
theorem cirUniformScalarPriceTimeSpace_trace_ae (U : cirUniformScalarPriceTimeSpace hT s)
    (j k : ℤ) (t : Θ) (i : Fin (s+1)) : ((U.val j).val.1 t).val i =ᵐ[volume] ((U.val k).val.1 t).val i := by
  let u := (U.val j).val.1 t
  let v := (U.val k).val.1 t
  have hu := (mem_weightedScalarPriceJet_iff (hw j) (hp j) s u.val).mp u.prop
  have hv := (mem_weightedScalarPriceJet_iff (hw k) (hp k) s v.val).mp v.prop
  have step (l : Fin s) (h : u.val l.castSucc =ᵐ[volume] v.val l.castSucc) :
      u.val l.succ =ᵐ[(volume : Measure ℝ)] v.val l.succ := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (locallyIntegrable_of_memLp_priceDensity (hw j) (hp j) (Lp.memLp (u.val l.succ)))
      (locallyIntegrable_of_memLp_priceDensity (hw k) (hp k) (Lp.memLp (v.val l.succ)))
    intro φ hφ hc
    have he := integral_congr_ae (h.mono fun x hx => congrArg (·*deriv φ x) hx)
    simpa only [smul_eq_mul,mul_comm (φ _)] using
      (hu l φ hφ hc).trans ((congrArg Neg.neg he).trans (hv l φ hφ hc).symm)
  change u.val i =ᵐ[volume] v.val i
  induction i using Fin.induction with
  | zero => exact cirUniformScalarPriceTimeSpace_value_ae hT s U j k t
  | succ i ih => exact step i ih

/-- Every derivative below the last strongly continuous order has a
uniformly bounded price representative and retains pointwise time continuity. -/
theorem exists_cirUniformScalarPriceTimeSpace_multiplier
    (U : cirUniformScalarPriceTimeSpace hT s) (k : Fin s) :
    ∃ a : Θ → BoundedContinuousFunction ℝ ℝ,
      (∀ t, ‖a t‖ ≤ (2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)*‖U‖) ∧
      (∀ x, Continuous (fun t => a t x)) ∧ ∀ j t, a t =ᵐ[volume] ((U.val j).val.1 t).val k.castSucc := by
  let u (j : ℤ) := weightedScalarPriceTimeJet_trace (hw j) (hp j) hT s (U.val j) k.castSucc
  let v (j : ℤ) := weightedScalarPriceTimeJet_trace (hw j) (hp j) hT s (U.val j) k.succ
  have hN (j : ℤ) : ‖U.val j‖ ≤ ‖U‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero U.val j
  have he (j : ℤ) (t : Θ) : u j t =ᵐ[volume] u 0 t :=
    cirUniformScalarPriceTimeSpace_trace_ae hT s U j 0 t k.castSucc
  have hf (j : ℤ) (x : ℝ) (hx : x ∈ Ioc (j : ℝ) ((j : ℝ)+1)) :
      Real.exp (-Real.sqrt 2) ≤ w j x := by
    have ha : |x-(j : ℝ)| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]; linarith only [hx.2]
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,one_pow] at hb
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (by linarith))
  exact exists_uniformScalarPriceTimeRepresentative w hw hp u v (Real.exp_pos _) (norm_nonneg U) hf
    (fun j => (norm_weightedScalarPriceTimeJet_trace_le (hw j) (hp j) hT s (U.val j) k.castSucc).trans (hN j))
    (fun j => (norm_weightedScalarPriceTimeJet_trace_le (hw j) (hp j) hT s (U.val j) k.succ).trans (hN j)) he
    (fun j t => weightedScalarPriceTimeJet_trace_weakTest (hw j) (hp j) hT s (U.val j) t k)

end DufetelleMath.MathematicalFinance
