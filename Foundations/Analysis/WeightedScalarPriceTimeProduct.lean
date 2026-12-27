/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ScalarTimeLeibnizCoordinates
import Foundations.Analysis.WeightedScalarPriceTimeAssembly
import Foundations.Analysis.WeakScalarPriceJetProductTests

/-! Closure of the weighted mixed scalar price space under bounded Leibniz products. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable {T : ℝ} (hT : 0 ≤ T)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "E" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "P" => C(Θ,E)
local notation "Q" => (Lp E 2 τ : Type)

include hw hp in
private theorem weightedScalarLeibniz_weakTest {n k : ℕ} (hk : k < n)
    (u v : ℕ → E) (p q : E)
    (hpq₀ : p =ᵐ[μ] scalarPriceJetProduct (fun i x => u i x) (fun i x => v i x) k)
    (hpq₁ : q =ᵐ[μ] scalarPriceJetProduct (fun i x => u i x) (fun i x => v i x) (k+1))
    (hDu : ∀ i < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (i+1) x*φ x) = -(∫ x, u i x*deriv φ x))
    (hDv : ∀ i < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v (i+1) x*φ x) = -(∫ x, v i x*deriv φ x))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, q x*φ x) = -(∫ x, p x*deriv φ x) := by
  have hAC : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hLoc (z : E) := locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp z)
  have hh := scalarPriceJetProduct_weakTest hk (fun i x => u i x) (fun i x => v i x)
    (fun i _ => hLoc (u i)) (fun i _ => hLoc (v i)) hDu hDv φ hφ hφC
  exact (integral_congr_ae ((hAC.ae_eq hpq₁).mono fun x hx => congrArg (·*φ x) hx)).trans
    (hh.trans ((congrArg Neg.neg (integral_congr_ae ((hAC.ae_eq hpq₀).mono
      fun x hx => congrArg (·*deriv φ x) hx))).symm))

/-- The spatial Leibniz product belongs to the complete mixed price jet
when the lower-order multipliers have uniformly bounded representatives. -/
theorem exists_weightedScalarPriceTimeJet_product {s : ℕ} (hs : 2 ≤ s)
    (u v : ℕ → P) (U V : ℕ → Q) (a b : ℕ → Θ → A)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (haB : ∀ i t, ‖a i t‖ ≤ B) (hbB : ∀ i t, ‖b i t‖ ≤ C)
    (haCont : ∀ i x, Continuous (fun t => a i t x)) (hbCont : ∀ i x, Continuous (fun t => b i t x))
    (hu : ∀ i ≤ s, ‖u i‖ ≤ B) (hv : ∀ i ≤ s, ‖v i‖ ≤ C)
    (hU : ∀ i ≤ s+1, ‖U i‖ ≤ B) (hV : ∀ i ≤ s+1, ‖V i‖ ≤ C)
    (huRep : ∀ i < s, ∀ t, a i t =ᵐ[μ] u i t) (hvRep : ∀ i < s, ∀ t, b i t =ᵐ[μ] v i t)
    (hURep : ∀ i ≤ s, (fun t => u i (clampTimeInterval hT t)) =ᵐ[τ] U i)
    (hVRep : ∀ i ≤ s, (fun t => v i (clampTimeInterval hT t)) =ᵐ[τ] V i)
    (huTest : ∀ (t : Θ) i, i < s → ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (i+1) t x*φ x) = -(∫ x, u i t x*deriv φ x))
    (hvTest : ∀ (t : Θ) i, i < s → ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v (i+1) t x*φ x) = -(∫ x, v i t x*deriv φ x))
    (hUTest : ∀ᵐ t ∂τ, ∀ i < s+1, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, U (i+1) t x*φ x) = -(∫ x, U i t x*deriv φ x))
    (hVTest : ∀ᵐ t ∂τ, ∀ i < s+1, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, V (i+1) t x*φ x) = -(∫ x, V i t x*deriv φ x)) :
    ∃ z : weightedScalarPriceTimeJet hw hp hT s, ‖z‖ ≤ (s+2 : ℝ)*((2 : ℝ)^(s+1)*(B*C)) ∧
      (∀ t (k : Fin (s+1)), (z.val.1 t).val k =ᵐ[μ]
        scalarPriceJetProduct (fun i x => u i t x) (fun i x => v i t x) k) ∧
      (∀ᵐ t ∂τ, ∀ k : Fin (s+2), (z.val.2 t).val k =ᵐ[μ]
        scalarPriceJetProduct (fun i x => U i t x) (fun i x => V i t x) k) := by
  have h := exists_scalarTimeLeibnizCoordinates hT hs u v U V a b hB hC haB hbB haCont hbCont
    hu hv hU hV huRep hvRep hURep hVRep
  let c := h.choose
  let f := h.choose_spec.choose
  have hc := h.choose_spec.choose_spec.1
  have hf := h.choose_spec.choose_spec.2.1
  have hcRep := h.choose_spec.choose_spec.2.2.1
  have hfRep := h.choose_spec.choose_spec.2.2.2.1
  have hCompat := h.choose_spec.choose_spec.2.2.2.2
  let K := (2 : ℝ)^(s+1)*(B*C)
  have hK : 0 ≤ K := by positivity
  have hPow (k : ℕ) (hk : k ≤ s+1) : (2 : ℝ)^k*(B*C) ≤ K :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hB hC)
  let cF (k : Fin (s+1)) := c k.val
  let fF (k : Fin (s+2)) := f k.val
  have hcBound (k : Fin (s+1)) : ‖cF k‖ ≤ K :=
    (hc k (Nat.le_of_lt_succ k.isLt)).trans (hPow k (Nat.le_of_lt_succ k.isLt |>.trans (Nat.le_succ s)))
  have hfBound (k : Fin (s+2)) : ‖fF k‖ ≤ K :=
    (hf k (Nat.le_of_lt_succ k.isLt)).trans (hPow k (Nat.le_of_lt_succ k.isLt))
  have hcTest (t : Θ) (k : Fin s) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
      (∫ x, cF k.succ t x*φ x) = -(∫ x, cF k.castSucc t x*deriv φ x) :=
    weightedScalarLeibniz_weakTest hw hp k.isLt (fun i => u i t) (fun i => v i t)
      (cF k.castSucc t) (cF k.succ t) (hcRep _ k.isLt.le t) (hcRep _ (Nat.succ_le_of_lt k.isLt) t)
      (huTest t) (hvTest t) φ hφ hφC
  have hfAll : ∀ᵐ t ∂τ, ∀ k : Fin (s+2),
      fF k t =ᵐ[μ] scalarPriceJetProduct (fun i x => U i t x) (fun i x => V i t x) k :=
    ae_all_iff.2 fun k => hfRep k (Nat.le_of_lt_succ k.isLt)
  have hfTest : ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, fF k.succ t x*φ x) = -(∫ x, fF k.castSucc t x*deriv φ x) := by
    filter_upwards [hfAll,hUTest,hVTest] with t ht hu' hv'
    exact fun k φ hφ hφC => weightedScalarLeibniz_weakTest hw hp k.isLt (fun i => U i t) (fun i => V i t)
      (fF k.castSucc t) (fF k.succ t) (ht k.castSucc) (ht k.succ) hu' hv' φ hφ hφC
  have hZ := exists_weightedScalarPriceTimeJet_of_coordinates hw hp hT s cF fF hK hcBound hfBound
    (fun k => hCompat _ (Nat.le_of_lt_succ k.isLt)) hcTest hfTest
  have hScale : K ≤ (s+2 : ℝ)*K := le_mul_of_one_le_left hK (by linarith [Nat.cast_nonneg (α := ℝ) s])
  refine ⟨hZ.choose,hZ.choose_spec.1.trans (max_le hScale le_rfl),?_,?_⟩
  · intro t k
    rw [hZ.choose_spec.2.1 t k]
    exact hcRep _ (Nat.le_of_lt_succ k.isLt) t
  · filter_upwards [hZ.choose_spec.2.2,hfAll] with t ht ht'
    intro k
    rw [ht k]
    exact ht' k

end DufetelleMath.Analysis
