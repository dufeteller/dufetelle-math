/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeAssembly
import Foundations.Analysis.ContinuousInitialTraceEquality

/-! Assemble a weighted price jet from time-dependent coordinates obeying the Leibniz rule. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Iterate the two coordinate shifts to generate the binomial sums. -/
private def leibnizIter {E : Type*} [Add E] (g : ℕ → ℕ → E) : ℕ → ℕ → ℕ → E
  | 0, i, j => g i j
  | k+1, i, j => leibnizIter g k (i+1) j + leibnizIter g k i (j+1)

private theorem leibnizIter_norm {E : Type*} [NormedAddCommGroup E]
    {s : ℕ} {B : ℝ} {g : ℕ → ℕ → E} (hg : ∀ i j, i+j ≤ s → ‖g i j‖ ≤ B)
    (k i j : ℕ) (hk : k+i+j ≤ s) : ‖leibnizIter g k i j‖ ≤ 2^k * B := by
  induction k generalizing i j with
  | zero =>
    rw [leibnizIter,pow_zero,one_mul]
    exact hg i j (by omega)
  | succ k ih =>
    rw [leibnizIter]
    exact (norm_add_le _ _).trans ((add_le_add (ih (i+1) j (by omega))
      (ih i (j+1) (by omega))).trans_eq (by rw [pow_succ',mul_assoc,two_mul]))

private theorem leibnizIter_norm_le {E : Type*} [NormedAddCommGroup E]
    {s : ℕ} {B : ℝ} {g : ℕ → ℕ → E} (hB : 0 ≤ B)
    (hg : ∀ i j, i+j ≤ s → ‖g i j‖ ≤ B) (k : Fin (s+1)) :
    ‖leibnizIter g k.val 0 0‖ ≤ 2^s * B :=
  (leibnizIter_norm hg k.val 0 0 (Nat.le_of_lt_succ k.isLt)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ k.isLt)) hB)

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable {T : ℝ} (hT : 0 < T)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w)) : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "cl" => clampTimeInterval hT.le

private theorem leibnizIter_trace {s : ℕ} (c : ℕ → ℕ → C(Θ,H)) (f : ℕ → ℕ → Lp H 2 τ)
    (hTrace : ∀ i j, i+j ≤ s → (fun t => c i j (cl t)) =ᵐ[τ] f i j)
    (k i j : ℕ) (hk : k+i+j ≤ s) :
    (fun t => leibnizIter c k i j (cl t)) =ᵐ[τ] fun t => leibnizIter f k i j t := by
  induction k generalizing i j with
  | zero => exact hTrace i j (by omega)
  | succ k ih =>
    filter_upwards [ih (i+1) j (by omega),ih i (j+1) (by omega),
      Lp.coeFn_add (leibnizIter f k (i+1) j) (leibnizIter f k i (j+1))] with t h₁ h₂ he
    exact (congrArg₂ (· + ·) h₁ h₂).trans he.symm

private theorem leibnizIter_weak {s : ℕ} (f : ℕ → ℕ → Lp H 2 τ)
    (hWeak : ∀ᵐ t ∂τ, ∀ i j, i+j ≤ s →
      (f i j t,f (i+1) j t + f i (j+1) t) ∈ weightedPriceSobolevGraph hw hp)
    (k i j : ℕ) (hk : k+i+j ≤ s) :
    ∀ᵐ t ∂τ, (leibnizIter f k i j t,leibnizIter f (k+1) i j t) ∈
      weightedPriceSobolevGraph hw hp := by
  induction k generalizing i j with
  | zero =>
    filter_upwards [hWeak,Lp.coeFn_add (f (i+1) j) (f i (j+1))] with t h he
    change (f i j t,(f (i+1) j + f i (j+1)) t) ∈ weightedPriceSobolevGraph hw hp
    rw [he,Pi.add_apply]
    exact h i j (by omega)
  | succ k ih =>
    filter_upwards [ih (i+1) j (by omega),ih i (j+1) (by omega),
      Lp.coeFn_add (leibnizIter f k (i+1) j) (leibnizIter f k i (j+1)),
      Lp.coeFn_add (leibnizIter f (k+1) (i+1) j) (leibnizIter f (k+1) i (j+1))]
      with t h₁ h₂ e₁ e₂
    change ((leibnizIter f k (i+1) j + leibnizIter f k i (j+1)) t,
      (leibnizIter f (k+1) (i+1) j + leibnizIter f (k+1) i (j+1)) t) ∈ _
    rw [e₁,e₂,Pi.add_apply,Pi.add_apply]
    exact (weightedPriceSobolevGraph hw hp).add_mem h₁ h₂

private theorem leibnizTrace_weakTest (c d : C(Θ,H)) (f g : Lp H 2 τ)
    (hc : (fun t => c (cl t)) =ᵐ[τ] f) (hd : (fun t => d (cl t)) =ᵐ[τ] g)
    (h : ∀ᵐ t ∂τ, (f t,g t) ∈ weightedPriceSobolevGraph hw hp)
    (t : Θ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    (∫ x, d t x*φ x) = -(∫ x, c t x*deriv φ x) := by
  obtain ⟨L,hL⟩ := exists_weightedPriceTestPairing hw hp hφ.continuous hC
  obtain ⟨R,hR⟩ := exists_weightedPriceTestPairing hw hp
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hC.deriv
  let F : C(Θ,ℝ) := ⟨fun t => L (d t),L.continuous.comp d.continuous⟩
  let G : C(Θ,ℝ) := ⟨fun t => -R (c t),(R.continuous.comp c.continuous).neg⟩
  have he : F = G := by
    apply continuousMap_eq_of_ae_initialTrace hT
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hc,hd,h] with u hu h₁ h₂ h₃
    have hu' := Ioc_subset_Icc_self hu
    have ht := (projIcc_of_mem hT.le hu').trans (clampTimeInterval_apply_of_mem hT.le hu').symm
    change L (d (projIcc 0 T hT.le u)) = -R (c (projIcc 0 T hT.le u))
    rw [ht,h₁,h₂,hL,hR]
    exact h₃ φ hφ hC
  exact (hL _).symm.trans ((congrArg (fun U : C(Θ,ℝ) => U t) he).trans (congrArg Neg.neg (hR _)))

/-- The order-`s` continuous trace and order-`s+1` Bochner price jet of a
product follow from the adjacent weak Leibniz identities for its mixed coordinates. -/
theorem exists_weightedScalarPriceTimeJet_of_leibniz (s : ℕ)
    (c : ℕ → ℕ → C(Θ,H)) (f : ℕ → ℕ → Lp H 2 τ)
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i j, i+j ≤ s → ‖c i j‖ ≤ B)
    (hf : ∀ i j, i+j ≤ s+1 → ‖f i j‖ ≤ B)
    (hTrace : ∀ i j, i+j ≤ s → (fun t => c i j (cl t)) =ᵐ[τ] f i j)
    (hWeak : ∀ᵐ t ∂τ, ∀ i j, i+j ≤ s → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, (f (i+1) j t + f i (j+1) t : H) x*φ x) = -(∫ x, f i j t x*deriv φ x)) :
    ∃ U : weightedScalarPriceTimeJet hw hp hT.le s,
      ‖U‖ ≤ max (2^s*B) ((s+2 : ℝ)*(2^(s+1)*B)) ∧ ∀ t, (U.val.1 t).val 0 = c 0 0 t := by
  let C₀ (k : Fin (s+1)) := leibnizIter c k.val 0 0
  let F₀ (k : Fin (s+2)) := leibnizIter f k.val 0 0
  have htrace (k : Fin (s+1)) : (fun t => C₀ k (cl t)) =ᵐ[τ] F₀ k.castSucc :=
    leibnizIter_trace hT c f hTrace k.val 0 0 (Nat.le_of_lt_succ k.isLt)
  have hweak (k : Fin (s+1)) :
      ∀ᵐ t ∂τ, (F₀ k.castSucc t,F₀ k.succ t) ∈ weightedPriceSobolevGraph hw hp :=
    leibnizIter_weak hw hp f (s := s) hWeak k.val 0 0 (Nat.le_of_lt_succ k.isLt)
  have hstrong (t : Θ) (k : Fin s) :=
    leibnizTrace_weakTest hw hp hT _ _ _ _ (htrace k.castSucc) (htrace k.succ) (hweak k.castSucc) t
  have hWeak₀ : ∀ᵐ t ∂τ, ∀ (k : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, F₀ k.succ t x * φ x) = -(∫ x, F₀ k.castSucc t x * deriv φ x) := by
    filter_upwards [ae_all_iff.mpr hweak] with t ht
    exact fun k => ht k
  have assembled := exists_weightedScalarPriceTimeJet_of_coordinates hw hp hT.le s C₀ F₀
    (B := 2^s*B) (C := 2^(s+1)*B)
    (mul_nonneg (by positivity) hB) (leibnizIter_norm_le hB hc) (leibnizIter_norm_le hB hf)
    htrace hstrong hWeak₀
  exact ⟨assembled.choose,assembled.choose_spec.1,fun t => assembled.choose_spec.2.1 t 0⟩

end DufetelleMath.Analysis
