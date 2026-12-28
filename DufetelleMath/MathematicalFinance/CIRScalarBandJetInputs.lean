/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalScalarPriceTimeProduct
import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestrictionRepresentatives
import Foundations.Analysis.WeightedPriceBochnerBandTrace

/-! Scalar inputs for the light and heavy mixed price flux jets on each unit price band. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "W" => ((Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2))

/-- The two relevant embeddings have constants independent of the order,
the price center and the time horizon. -/
noncomputable def cirScalarBandJetBudget : ℝ := max K W

theorem cirScalarBandJetBudget_nonneg : 0 ≤ cirScalarBandJetBudget :=
  (show 0 ≤ K by positivity).trans (le_max_left _ _)

variable (z : cirUniformScalarPriceTimeSpace hT s) (j : ℤ)
local notation "I" => Icc (j : ℝ) ((j : ℝ)+1)
local notation "μ" => volume.comap (Subtype.val : I → ℝ)
local notation "A" => (Lp C(I,ℝ) ⊤ τ : Type)
local notation "R₂" => (Lp (Lp ℝ 2 μ) 2 τ : Type)
local notation "R∞" => (Lp (Lp ℝ 2 μ) ⊤ τ : Type)
local notation "hw" => continuous_cirScalarPriceWeight j
local notation "hp" => cirScalarPriceWeight_pos j
local notation "N" => cirScalarTimeJetNorm (s := s) hT z
local notation "B" => (cirScalarBandJetBudget * N)
local notation "q" => weightedScalarPriceTimeJet_bochner hw hp hT s (z.val j)
local notation "p" => weightedScalarPriceTimeJet_trace hw hp hT s (z.val j)

private theorem scalarBandCoordinate_le : ‖z.val j‖ ≤ N :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z.val j

theorem cirScalarBandJetNorm_nonneg : 0 ≤ N :=
  (norm_nonneg _).trans (scalarBandCoordinate_le hT s z 0)

/-- The physical representative used by all three mixed norms. Orders
beyond the available Bochner jet are extended by zero. -/
noncomputable def cirScalarBandJetValue (d : ℕ) (t : ℝ) (x : I) : ℝ :=
  if hd : d ≤ s+1 then q ⟨d,Nat.lt_succ_of_le hd⟩ t x else 0

local notation "F" => cirScalarBandJetValue hT s z j

theorem cirScalarBandJetValue_apply {d : ℕ} (hd : d ≤ s+1) (t : ℝ) (x : I) :
    F d t x = q ⟨d,Nat.lt_succ_of_le hd⟩ t x :=
  dite_eq_left hd

private theorem scalarBandTrace_eq (k : Fin (s+1)) :
    ∀ᵐ t ∂τ, p k (projIcc 0 T hT t) = q k.castSucc t := by
  filter_upwards [weightedScalarPriceTimeJet_trace_bochner_ae hw hp hT s (z.val j) k,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hm : t ∈ Icc 0 T := ⟨ht'.1.le,ht'.2⟩
  exact (congrArg (p k) ((projIcc_of_mem hT hm).trans
    (clampTimeInterval_apply_of_mem hT hm).symm)).trans ht

private theorem scalarBandTrace_le (k : Fin (s+1)) : ‖p k‖ ≤ N :=
  (norm_weightedScalarPriceTimeJet_trace_le hw hp hT s (z.val j) k).trans
    (scalarBandCoordinate_le hT s z j)

private theorem scalarBandLow (k : Fin s) :
    ∃ b : A, ‖b‖ ≤ B ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b t x = F k.val t x := by
  have hFloor (x : ℝ) (hx : x ∈ Ioc (j : ℝ) ((j : ℝ)+1)) :
      Real.exp (-Real.sqrt 2) ≤ cirScalarPriceWeight j x := by
    have h₀ : 0 ≤ x - (j : ℝ) := sub_nonneg.mpr hx.1.le
    have h₁ : x - (j : ℝ) ≤ 1 := by linarith only [hx.2]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (by linarith only [pow_le_pow_left₀ h₀ h₁ 2]))
  obtain ⟨b,hb,hRep⟩ := exists_weightedPriceSobolevBochnerBandTrace hT hw hp (j : ℝ)
    (Real.exp (-Real.sqrt 2)) (Real.exp_pos _) hFloor (p k.castSucc) (p k.succ)
    (fun t => weightedScalarPriceTimeJet_trace_weakTest hw hp hT s (z.val j) t k)
  refine ⟨b,hb.trans ?_,?_⟩
  · exact mul_le_mul (le_max_left _ _) (max_le (scalarBandTrace_le hT s z j k.castSucc)
      (scalarBandTrace_le hT s z j k.succ)) (le_max_of_le_left (norm_nonneg _))
        cirScalarBandJetBudget_nonneg
  · filter_upwards [hRep,scalarBandTrace_eq hT s z j k.castSucc] with t ht he
    filter_upwards [ht] with x hx
    rw [cirScalarBandJetValue_apply hT s z j (k.isLt.le.trans (Nat.le_succ s))]
    exact hx.trans (congrArg (fun u => u (x : ℝ)) he)

private theorem scalarBandSquare (k : Fin (s+2)) :
    ∃ b : R₂, ‖b‖ ≤ B ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b t x = F k.val t x := by
  let R := cirUnitPriceBandRestriction (X := ℝ) (j : ℝ)
  have hR : ‖R.compLpL 2 τ‖ ≤ cirScalarBandJetBudget :=
    (R.norm_compLpL_le.trans (norm_cirUnitPriceBandRestriction_le _)).trans (le_max_right _ _)
  have hu : ‖q k‖ ≤ N := (norm_weightedScalarPriceTimeJet_bochner_le hw hp hT s (z.val j) k).trans
    (scalarBandCoordinate_le hT s z j)
  refine ⟨R.compLpL 2 τ (q k), ((R.compLpL 2 τ).le_opNorm _).trans
    (mul_le_mul hR hu (norm_nonneg _) cirScalarBandJetBudget_nonneg),?_⟩
  filter_upwards [cirUnitPriceBandRestriction_bochner_ae (j : ℝ) (q k)] with t ht
  filter_upwards [ht] with x hx
  exact hx.trans (cirScalarBandJetValue_apply hT s z j (Nat.le_of_lt_succ k.isLt) t x).symm

private theorem scalarBandTop :
    ∃ b : R∞, ‖b‖ ≤ B ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b t x = F s t x := by
  let R := cirUnitPriceBandRestriction (X := ℝ) (j : ℝ)
  let v := boundedBochnerTimePath hT (p (Fin.last s))
  have hR : ‖R.compLpL ⊤ τ‖ ≤ cirScalarBandJetBudget :=
    (R.norm_compLpL_le.trans (norm_cirUnitPriceBandRestriction_le _)).trans (le_max_right _ _)
  have hv : ‖v‖ ≤ N := (norm_boundedBochnerTimePath_le hT _).trans
    (scalarBandTrace_le hT s z j (Fin.last s))
  refine ⟨R.compLpL ⊤ τ v, ((R.compLpL ⊤ τ).le_opNorm _).trans
    (mul_le_mul hR hv (norm_nonneg _) cirScalarBandJetBudget_nonneg),?_⟩
  have ht : v =ᵐ[τ] q (Fin.last s).castSucc :=
    (boundedBochnerTimePath_ae hT _).trans (scalarBandTrace_eq hT s z j (Fin.last s))
  filter_upwards [cirUnitPriceBandRestriction_bochner_ae (j : ℝ) v,ht] with t hb he
  filter_upwards [hb] with x hx
  rw [cirScalarBandJetValue_apply hT s z j (Nat.le_succ s)]
  exact hx.trans (congrArg (fun u => u (x : ℝ)) he)

/-- One family supplies the two light top orders and the heavy top order,
with one common scalar field and the lower-order continuous band multipliers. -/
theorem exists_cirScalarBandJetInputs :
    ∃ (b : ℕ → A) (b₂ : ℕ → R₂) (bTop : R∞),
      (∀ d < s, ‖b d‖ ≤ B) ∧ (∀ d ≤ s+1, ‖b₂ d‖ ≤ B) ∧ ‖bTop‖ ≤ B ∧
      (∀ d < s, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b d t x = F d t x) ∧
      (∀ d ≤ s+1, ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, b₂ d t x = F d t x) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂μ, bTop t x = F s t x) := by
  choose b hb hb' using scalarBandLow hT s z j
  choose b₂ hb₂ hb₂' using scalarBandSquare hT s z j
  obtain ⟨bTop,hbTop,hbTop'⟩ := scalarBandTop hT s z j
  refine ⟨fun d => if h : d < s then b ⟨d,h⟩ else 0,
    fun d => if h : d ≤ s+1 then b₂ ⟨d,Nat.lt_succ_of_le h⟩ else 0,
    bTop,?_,?_,hbTop,?_,?_,hbTop'⟩
  · intro d h
    simp only [dite_eq_left h]
    exact hb ⟨d,h⟩
  · intro d h
    simp only [dite_eq_left h]
    exact hb₂ ⟨d,Nat.lt_succ_of_le h⟩
  · intro d h
    simp only [dite_eq_left h]
    exact hb' ⟨d,h⟩
  · intro d h
    simp only [dite_eq_left h]
    exact hb₂' ⟨d,Nat.lt_succ_of_le h⟩

end DufetelleMath.MathematicalFinance
