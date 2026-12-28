/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarBandJetInputs
import Foundations.Analysis.WeightedScalarPriceTimeProductFromJets

/-! Common weak price coordinates for scalar factors in Bochner products. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
/-- The uniform scalar space viewed as the domain of the square-time coordinates. -/
abbrev cirScalarBochnerJetDomain := (cirUniformScalarPriceTimeSpace hT s : Type)

variable (z : cirScalarBochnerJetDomain hT s) (j : ℤ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "hw" => continuous_cirScalarPriceWeight j
local notation "hp" => cirScalarPriceWeight_pos j
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "I" => Icc (j : ℝ) ((j : ℝ)+1)

/-- The square-time weak jet of the scalar price factor, extended by zero. -/
noncomputable def cirScalarBochnerJet : ℕ → Lp H 2 τ :=
  weightedScalarPriceTimeJet_bochnerSeq hw hp hT s (z.val j)

local notation "U" => cirScalarBochnerJet hT s z j

theorem cirScalarBochnerJet_apply {d : ℕ} (hd : d ≤ s+1) :
    U d = weightedScalarPriceTimeJet_bochner hw hp hT s (z.val j) ⟨d,Nat.lt_succ_of_le hd⟩ :=
  dite_eq_left (Nat.lt_succ_of_le hd)

theorem cirScalarBochnerJet_eq_zero {d : ℕ} (hd : s+1 < d) : U d = 0 :=
  dite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hd))

/-- The common physical field of the three band multipliers is exactly
the scalar input to the whole-line Bochner product on every used index. -/
theorem cirScalarBandJetValue_eq_bochner {d : ℕ} (hd : d ≤ s+1) (t : ℝ) (x : I) :
    cirScalarBandJetValue hT s z j d t x = U d t x := by
  rw [cirScalarBochnerJet_apply hT s z j hd]
  exact cirScalarBandJetValue_apply hT s z j hd t x

theorem cirScalarBochnerJet_locallyIntegrable (d : ℕ) (t : ℝ) :
    LocallyIntegrable (U d t) volume :=
  locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp (U d t))

/-- The spatial tests for all available orders hold on one full-measure
set of times, including the derivative from order s to s+1. -/
theorem cirScalarBochnerJet_weakTest :
    ∀ᵐ t ∂τ, ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, U (d+1) t x*φ x) = -(∫ x, U d t x*deriv φ x) := by
  filter_upwards [weightedScalarPriceTimeJet_bochner_weakTest hw hp hT s (z.val j)] with t ht
  intro d hd φ hφ hc
  let test (ψ : ℝ → ℝ) (u : Lp H 2 τ) := ∫ x, u t x * ψ x
  have h₁ := congrArg (test φ) (cirScalarBochnerJet_apply hT s z j (Nat.succ_le_of_lt hd))
  have h₀ := congrArg (test (deriv φ)) (cirScalarBochnerJet_apply hT s z j hd.le)
  exact h₁.trans ((ht ⟨d,hd⟩ φ hφ hc).trans (congrArg Neg.neg h₀.symm))

private theorem scalarBochnerZero_ae :
    ∀ᵐ t ∂τ, U 0 t = ((z.val j).val.1 (clampTimeInterval hT t)).val 0 := by
  filter_upwards [weightedScalarPriceTimeJet_trace_bochner_ae hw hp hT s (z.val j) 0] with t ht
  have he := congrArg (fun u : Lp H 2 τ => u t) (cirScalarBochnerJet_apply hT s z j (Nat.zero_le (s+1)))
  exact he.trans ht.symm

private theorem scalarJet_eq_of_tests (u v : ℕ → ℝ → ℝ)
    (hu : ∀ d, LocallyIntegrable (u d) volume)
    (hv : ∀ d, LocallyIntegrable (v d) volume)
    (hDu : ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) x*φ x) = -(∫ x, u d x*deriv φ x))
    (hDv : ∀ d < s+1, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v (d+1) x*φ x) = -(∫ x, v d x*deriv φ x))
    (h₀ : u 0 =ᵐ[volume] v 0) : ∀ d ≤ s+1, u d =ᵐ[volume] v d := by
  intro d hd
  induction d with
  | zero => exact h₀
  | succ d ih =>
    have h := ih ((Nat.le_succ d).trans hd)
    apply ae_eq_of_integral_contDiff_smul_eq (hu (d+1)) (hv (d+1))
    intro φ hφ hc
    have he := integral_congr_ae (h.mono fun x hx => congrArg (·*deriv φ x) hx)
    simpa only [smul_eq_mul,mul_comm (φ _)] using
      (hDu d hd φ hφ hc).trans ((congrArg Neg.neg he).trans (hDv d hd φ hφ hc).symm)

/-- At almost every date all scalar factors, including the last square-time
derivative, agree at different centers as unweighted physical fields. -/
theorem cirScalarBochnerJet_ae (k : ℤ) :
    ∀ᵐ t ∂τ, ∀ d ≤ s+1, U d t =ᵐ[volume] cirScalarBochnerJet hT s z k d t := by
  filter_upwards [cirScalarBochnerJet_weakTest hT s z j,cirScalarBochnerJet_weakTest hT s z k,
    scalarBochnerZero_ae hT s z j,scalarBochnerZero_ae hT s z k] with t hj hk hj₀ hk₀
  refine scalarJet_eq_of_tests s (fun d => U d t) (fun d => cirScalarBochnerJet hT s z k d t)
    (fun d => cirScalarBochnerJet_locallyIntegrable hT s z j d t)
    (fun d => cirScalarBochnerJet_locallyIntegrable hT s z k d t) hj hk ?_
  have h₀ := cirUniformScalarPriceTimeSpace_value_ae hT s z j k (clampTimeInterval hT t)
  filter_upwards [h₀] with x hx
  exact (congrArg (fun u : H => u x) hj₀).trans (hx.trans (congrArg (fun u => u x) hk₀.symm))

end DufetelleMath.MathematicalFinance
