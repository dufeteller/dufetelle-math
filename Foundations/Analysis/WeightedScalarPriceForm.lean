/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerScalarMultiplication
import Mathlib.MeasureTheory.Function.L2Space

/-! A Gårding estimate for a scalar price equation in a weighted pivot. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "B" => (Lp ℝ ⊤ μ : Type _)

private noncomputable def scalarPricePairing (A C : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ V H ℝ).flip C).comp (innerSL ℝ)).comp A

private theorem scalarPricePairing_apply (A C : V →L[ℝ] H) (u v : V) :
    scalarPricePairing A C u v = inner ℝ (A u) (C v) := rfl

/-- Scalar price form with the principal, drift, score and reaction
coefficients after collecting the terms paired with each coordinate. -/
noncomputable def weightedScalarPriceForm (S D : V →L[ℝ] H) (a b c q : B) : V →L[ℝ] V →L[ℝ] ℝ :=
  scalarPricePairing ((bochnerScalarMul a).comp D+(bochnerScalarMul b).comp S) D +
    scalarPricePairing ((bochnerScalarMul c).comp D+(bochnerScalarMul q).comp S) S

theorem weightedScalarPriceForm_apply (S D : V →L[ℝ] H) (a b c q : B) (u v : V) :
    weightedScalarPriceForm S D a b c q u v =
      inner ℝ (bochnerScalarMul a (D u)) (D v) + inner ℝ (bochnerScalarMul b (S u)) (D v) +
      (inner ℝ (bochnerScalarMul c (D u)) (S v) + inner ℝ (bochnerScalarMul q (S u)) (S v)) := by
  simp only [weightedScalarPriceForm,add_apply,scalarPricePairing_apply,
    ContinuousLinearMap.comp_apply,inner_add_left]

/-- The spatial form depends continuously and linearly on its four
collected coefficients. -/
noncomputable def weightedScalarPriceCoefficientMap (S D : V →L[ℝ] H) :
    (B × B × B × B) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  let M : B →L[ℝ] H →L[ℝ] H := bochnerScalarMul
  let L (F : V →L[ℝ] H) := ((ContinuousLinearMap.compL ℝ V H H).flip F).comp M
  let R (C : V →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ V H (V →L[ℝ] ℝ))
      (((ContinuousLinearMap.compL ℝ V H ℝ).flip C).comp (innerSL ℝ))
  let p₁ := ContinuousLinearMap.fst ℝ B (B × B × B)
  let p₂ := ContinuousLinearMap.snd ℝ B (B × B × B)
  let p₃ := ContinuousLinearMap.snd ℝ B (B × B)
  let p₄ := ContinuousLinearMap.snd ℝ B B
  let A := (L D).comp p₁+(L S).comp ((ContinuousLinearMap.fst ℝ B (B × B)).comp p₂)
  let Q := (L D).comp ((ContinuousLinearMap.fst ℝ B B).comp (p₃.comp p₂))+
    (L S).comp (p₄.comp (p₃.comp p₂))
  (R D).comp A+(R S).comp Q

theorem weightedScalarPriceCoefficientMap_apply (S D : V →L[ℝ] H) (a b c q : B) :
    weightedScalarPriceCoefficientMap S D (a,b,c,q) = weightedScalarPriceForm S D a b c q := rfl

private theorem lower_scalarPriceDiagonal (a : B) (v : H) {m : ℝ} (ha : ∀ᵐ x ∂μ, m ≤ a x) :
    m*‖v‖^2 ≤ inner ℝ (bochnerScalarMul a v) v := by
  have iv := (Lp.memLp v).integrable_sq
  have hi := L2.integrable_inner (𝕜 := ℝ) (bochnerScalarMul a v) v
  have hb : ∀ᵐ x ∂μ, m*(v x)^2 ≤ inner ℝ (bochnerScalarMul a v x) (v x) := by
    filter_upwards [ha,bochnerScalarMul_ae a v] with x hx hmul
    rw [hmul,Real.inner_apply,smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (v x))]
  have h := integral_mono_ae (iv.const_mul m) hi hb
  have hn : (∫ x, v x ^ 2 ∂μ) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,pow_two]
  rwa [integral_const_mul,hn,← L2.inner_def] at h

private theorem lower_scalarPriceMixed (b : B) (u v : H) :
    -(‖b‖*‖u‖*‖v‖) ≤ inner ℝ (bochnerScalarMul b u) v := by
  have h := (norm_inner_le_norm (𝕜 := ℝ) (bochnerScalarMul b u) v).trans
    (mul_le_mul_of_nonneg_right (norm_bochnerScalarMul_le b u) (norm_nonneg v))
  rw [Real.norm_eq_abs] at h
  exact (neg_le_neg h).trans (neg_abs_le _)

/-- A positive principal coefficient and bounded lower-order
coefficients give a common Gårding estimate on the scalar graph. -/
theorem weightedScalarPriceForm_garding (S D : V →L[ℝ] H) (a b c q : B)
    {m : ℝ} (hm : 0 < m) (ha : ∀ᵐ x ∂μ, m ≤ a x)
    (hGraph : ∀ u : V, ‖u‖^2 ≤ ‖S u‖^2+‖D u‖^2) (u : V) :
    m/2*‖u‖^2 ≤ weightedScalarPriceForm S D a b c q u u +
      (m/2+(‖b‖+‖c‖)^2/(2*m)+‖q‖)*‖S u‖^2 := by
  let v := ‖S u‖
  let g := ‖D u‖
  let k := ‖b‖+‖c‖
  have hY : k*v*g ≤ m/2*g^2+k^2/(2*m)*v^2 := by
    apply le_of_mul_le_mul_left ?_ (show 0 < 2*m by positivity)
    field_simp [hm.ne']
    nlinarith only [sq_nonneg (m*g-k*v)]
  have hp := lower_scalarPriceDiagonal a (D u) ha
  have hb := lower_scalarPriceMixed b (S u) (D u)
  have hc := lower_scalarPriceMixed c (D u) (S u)
  have hq := lower_scalarPriceMixed q (S u) (S u)
  have hgraph := mul_le_mul_of_nonneg_left (hGraph u) (show 0 ≤ m/2 by positivity)
  have hsum : m*g^2-k*v*g-‖q‖*v^2 ≤ weightedScalarPriceForm S D a b c q u u := by
    rw [weightedScalarPriceForm_apply]
    dsimp only [v,g,k]
    linarith only [hp,hb,hc,hq]
  calc
    m/2*‖u‖^2 ≤ m/2*(v^2+g^2) := hgraph
    _ ≤ _ := by linarith only [hY,hsum]

end DufetelleMath.Analysis
