/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeProductFromJets
import Foundations.Analysis.PaddedUniformScalarMultipliers

/-! Uniform multiplication at each price center, from common lower-order representatives. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (w : ℤ → ℝ → ℝ)
  (hw : ∀ j, Continuous (w j)) (hp : ∀ j x, 0 < w j x)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)

/-- Uniform lower derivatives represented by continuous price functions at every time. -/
def HasUniformLowerPriceRepresentatives (u : ∀ j, J[j]) (B : ℝ) : Prop :=
  ∀ i : Fin s, ∃ a : Θ → A, (∀ t, ‖a t‖ ≤ B) ∧ (∀ x, Continuous (fun t => a t x)) ∧
    ∀ j t, a t =ᵐ[volume] ((u j).val.1 t).val i.castSucc

private theorem paddedAtPriceCenter (u : ∀ j, J[j]) {B K : ℝ} (hb : 0 ≤ B)
    (hu : HasUniformLowerPriceRepresentatives (s := s) hT w hw hp u (K*B)) (j : ℤ) :
    ∃ a : ℕ → Θ → A, (∀ i t, ‖a i t‖ ≤ max 1 K * B) ∧
      (∀ i x, Continuous (fun t => a i t x)) ∧ ∀ (i : Fin s) t,
        a i t =ᵐ[μ[j]] ((u j).val.1 t).val i.castSucc := by
  let R (i : Fin s) (a : Θ → A) := ∀ t, a t =ᵐ[μ[j]] ((u j).val.1 t).val i.castSucc
  refine exists_paddedUniformScalarMultipliers
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hb) R ?_
  intro i
  obtain ⟨a,ha,hc,he⟩ := hu i
  refine ⟨a,fun t => (ha t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb),hc,?_⟩
  intro t
  have hAC : μ[j] ≪ volume :=
    withDensity_absolutelyContinuous (volume : Measure ℝ) (ENNReal.ofReal ∘ w j)
  exact hAC.ae_eq (he j t)

private theorem scalarPriceBudget_reassoc (s : ℕ) (B C L : ℝ) :
    (s+2 : ℝ)*((2 : ℝ)^(s+1)*((L*B)*(L*C))) = (s+2 : ℝ)*(2 : ℝ)^(s+1)*L^2*B*C := by ring

/-- A product trace and a mixed-norm bound, with one constant for every center. -/
def HasLocalPriceTimeJetProduct (u v : ∀ j, J[j]) (B C K : ℝ) (j : ℤ) : Prop :=
    ∃ z : J[j], ‖z‖ ≤ (s+2 : ℝ)*(2 : ℝ)^(s+1)*(max 1 K)^2*B*C ∧
      ∀ t, ((z.val.1 t).val 0 : ℝ → ℝ) =ᵐ[volume]
        fun x => ((u j).val.1 t).val 0 x*((v j).val.1 t).val 0 x

/-- A common Sobolev multiplier budget yields the mixed product estimate at every center.
No control of the highest derivative as a multiplier is needed. -/
theorem exists_uniformLocalPriceTimeJet_mul (hs : 2 ≤ s)
    (u v : ∀ j, J[j]) {B C K : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : ∀ j, ‖u j‖ ≤ B) (hv : ∀ j, ‖v j‖ ≤ C)
    (ha : HasUniformLowerPriceRepresentatives (s := s) hT w hw hp u (K*B))
    (hd : HasUniformLowerPriceRepresentatives (s := s) hT w hw hp v (K*C)) (j : ℤ) :
    HasLocalPriceTimeJetProduct (s := s) hT w hw hp u v B C K j := by
  have a := paddedAtPriceCenter (s := s) (B := B) (K := K) hT w hw hp u hb ha j
  have b := paddedAtPriceCenter (s := s) (B := C) (K := K) hT w hw hp v hc hd j
  have hK : 1 ≤ max 1 K := le_max_left _ _
  have hx := (hu j).trans (le_mul_of_one_le_left hb hK)
  have hy := (hv j).trans (le_mul_of_one_le_left hc hK)
  have h := @exists_weightedScalarPriceTimeJet_mul (w j) (hw j) (hp j) T hT s hs
    (u j) (v j) a.choose b.choose (max 1 K * B) (max 1 K * C) hx hy
    a.choose_spec.1 b.choose_spec.1 a.choose_spec.2.1 b.choose_spec.2.1
    a.choose_spec.2.2 b.choose_spec.2.2
  have hAC : volume ≪ μ[j] :=
    withDensity_absolutelyContinuous' (hw j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp j x)).ne')
  exact ⟨h.choose,h.choose_spec.1.trans_eq (scalarPriceBudget_reassoc s B C (max 1 K)),
    fun t => hAC.ae_eq (h.choose_spec.2 t)⟩

end DufetelleMath.Analysis
