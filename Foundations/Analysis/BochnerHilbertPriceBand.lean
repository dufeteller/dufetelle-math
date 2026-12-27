/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedHilbertPriceSobolevBand
import Foundations.Analysis.BoundedBochnerPair
import Foundations.Analysis.ClosedSubmoduleBochnerLift

/-! Continuous unit-band representatives for Hilbert-valued price sections. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing square-integrable fields costs at most the sum of their norms. -/
theorem norm_bochnerPair_two_le (u v : Lp E 2 τ) :
    ‖bochnerPair u v‖ ≤ ‖u‖ + ‖v‖ := by
  let L := ContinuousLinearMap.inl ℝ E E
  let R := ContinuousLinearMap.inr ℝ E E
  have hl : ‖L.compLpL 2 τ u‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [L.coeFn_compLpL u] with t ht
    rw [ht]
    change ‖(u t, (0 : E))‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hr : ‖R.compLpL 2 τ v‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [R.coeFn_compLpL v] with t ht
    rw [ht]
    change ‖((0 : E),v t)‖ ≤ _
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact (norm_add_le _ _).trans (add_le_add hl hr)

/-- A square-time representative with a uniform bound gives a bounded-time class. -/
theorem exists_top_of_bochner_bound {X : Type*} [NormedAddCommGroup X] (u : Lp X 2 τ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ᵐ t ∂τ, ‖u t‖ ≤ B) :
    ∃ r : Lp X ⊤ τ, ‖r‖ ≤ B ∧ r =ᵐ[τ] u := by
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable u) B h
  refine ⟨hm.toLp u,?_,hm.coeFn_toLp⟩
  rw [Lp.norm_toLp,eLpNorm_exponent_top (Lp.aestronglyMeasurable u),← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)

variable [CompleteSpace E] [SeparableSpace E]
    {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "V" => (Lp E 2 μ : Type _)

include hw hp in
/-- Time sections satisfying all weak price tests have continuous versions on a band.
The pointwise estimate also applies when the inputs have bounded time norms. -/
theorem exists_bochnerWeightedHilbertPriceBand (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x) (u v : Lp V 2 τ)
    (h : ∀ᵐ t ∂τ, ∀ (z : E) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪z,v t x⟫_ℝ*φ x) = -(∫ x, ⟪z,u t x⟫_ℝ*deriv φ x)) :
    ∃ r : Lp C(Icc a (a+1),E) 2 τ, ‖r‖ ≤ 2*(Real.sqrt b)⁻¹*(‖u‖ + ‖v‖) ∧
      ∀ᵐ t ∂τ, ‖r t‖ ≤ 2*(Real.sqrt b)⁻¹*max ‖u t‖ ‖v t‖ ∧
        ∀ᵐ x ∂volume.comap (Subtype.val : Icc a (a+1) → ℝ), r t x = u t x := by
  let S := weightedHilbertPriceSobolevGraph («H» := E) hw hp
  have hS : ∀ᵐ t ∂τ, bochnerPair u v t ∈ S := by
    filter_upwards [bochnerPair_ae u v,h] with t ht ha
    rw [ht]
    exact mem_weightedHilbertPriceSobolevGraph_of_weakTests hw hp _ _ ha
  obtain ⟨q,hq,eq⟩ := exists_closedSubmoduleBochnerLift S _ hS
  obtain ⟨L,hL,hE⟩ := exists_weightedHilbertPriceSobolevBandOperator («H» := E) hw hp a b hb hB
  refine ⟨L.compLpL 2 τ q,?_,?_⟩
  · have H := (ContinuousLinearMap.norm_compLpL_le (p := 2) («μ» := τ) L).trans hL
    exact ((L.compLpL 2 τ).le_of_opNorm_le H q).trans
      (mul_le_mul_of_nonneg_left (hq.trans_le (norm_bochnerPair_two_le u v)) (by positivity))
  filter_upwards [eq,bochnerPair_ae u v,L.coeFn_compLpL q] with t ht et lt
  have e : (q t).val = (u t,v t) := ht.trans et
  rw [lt]
  refine ⟨(L.le_of_opNorm_le hL (q t)).trans_eq ?_,?_⟩
  · change _ * ‖(q t).val‖ = _
    rw [e,Prod.norm_def]
  · have mp := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Icc a (a+1)) measurableSet_Icc
    filter_upwards [mp.quasiMeasurePreserving.ae (ae_restrict_of_ae (hE (q t)))] with x hx
    exact (hx x.property).trans (congrArg (fun p : V × V => p.1 x) e)

end DufetelleMath.Analysis
