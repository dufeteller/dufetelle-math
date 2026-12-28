/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerHilbertPriceBand
import DufetelleMath.MathematicalFinance.CIRProductBandInputs
import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestrictionRepresentatives

/-! Band bounds from compatible square-integrable fibres with weak price derivatives. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : Measure ℝ}
local notation "I[" i "]" => Icc (i : ℝ) ((i : ℝ)+1)
local notation "ν[" i "]" => volume.comap (Subtype.val : I[i] → ℝ)
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)
local notation "W" => ((Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2))

/-- The uniform square-time bound, the identification of all centers, and the
distributional price identities for the first n+1 coordinates of a fibre jet. -/
structure IsCIRFibreJet (v : ∀ i : ℤ, ℕ → V[i]) (n : ℕ) (C : ℝ) : Prop where
  bound : ∀ (i : ℤ) (d : ℕ), d ≤ n → ‖v i d‖ ≤ C
  centers : ∀ (i j : ℤ) (d : ℕ), d ≤ n → ∀ᵐ t ∂τ, v i d t =ᵐ[volume] v j d t
  tests : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d < n, ∀ (a : E) (φ : ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ⟪a,v i (d+1) t x⟫_ℝ*φ x) = -(∫ x, ⟪a,v i d t x⟫_ℝ*deriv φ x)

variable {n : ℕ} {C D : ℝ}

/-- The smooth square-time estimates give band estimates for every center. -/
theorem IsCIRFibreJet.squareBands {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (j : ℤ) :
    HasCIRSquareBandInputs j n (v j) (W*C) := by
  intro i
  let L := cirUnitPriceBandRestriction (X := E) (i : ℝ)
  let R := L.compLpL 2 τ
  refine ⟨fun d => R (v i d),?_,?_⟩
  · have hL : ‖R‖ ≤ W := (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := τ) L).trans
      (norm_cirUnitPriceBandRestriction_le _)
    intro d hd
    exact (R.le_of_opNorm_le hL (v i d)).trans (mul_le_mul_of_nonneg_left (h.bound i d hd) (by positivity))
  · intro d hd
    have mp := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := I[i]) measurableSet_Icc
    filter_upwards [cirUnitPriceBandRestriction_bochner_ae (i : ℝ) (v i d),h.centers i j d hd] with t ht et
    exact ht.trans (mp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae et))

private theorem cirFibreBand_lower (i : ℤ) (x : ℝ) (hx : x ∈ Ioc (i : ℝ) ((i : ℝ)+1)) :
    Real.exp (-Real.sqrt 2) ≤ cirScalarPriceWeight i x := by
  have hxy : 0 ≤ x-i := sub_nonneg.mpr hx.1.le
  have h1 : x-i ≤ 1 := by linarith only [hx.2]
  have h2 := pow_le_pow_left₀ hxy h1 2
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (by linarith only [h2])))

variable [CompleteSpace E] [SeparableSpace E]

private theorem IsCIRFibreJet.continuousBand {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C)
    (i j : ℤ) (d : ℕ) (hd : d < n) :
    ∃ r : Lp (ContinuousMap (I[i]) E) 2 τ, ‖r‖ ≤ K*(C+C) ∧
      (∀ᵐ t ∂τ, ‖r t‖ ≤ K * max ‖v i d t‖ ‖v i (d+1) t‖) ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], r t x = v j d t x := by
  obtain ⟨r,hr,er⟩ := exists_bochnerWeightedHilbertPriceBand (continuous_cirScalarPriceWeight i)
    (cirScalarPriceWeight_pos i) i _ (Real.exp_pos _) (cirFibreBand_lower i) (v i d) (v i (d+1))
    ((h.tests i).mono fun _ ht => ht d hd)
  refine ⟨r,hr.trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.bound i d hd.le) (h.bound i (d+1) hd)) (by positivity)),er.mono fun _ hr => hr.1,?_⟩
  have mp := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := I[i]) measurableSet_Icc
  filter_upwards [er,h.centers i j d hd.le] with t ht et
  exact EventuallyEq.trans ht.2 (mp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae et))

/-- The heavy top product uses one continuous coordinate in square time. -/
theorem IsCIRFibreJet.heavyBands {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (hn : 0 < n) (j : ℤ) :
    HasCIRHeavyBandInputs j (v j) (K*(C+C)) := by
  intro i
  obtain ⟨r,hr,_,er⟩ := h.continuousBand i j 0 hn
  exact ⟨r,hr,er⟩

/-- Bounded-time pivot observations through order two control the two strong
light coordinates, uniformly in the choice of the reference center. -/
theorem IsCIRFibreJet.lightBands {v : ∀ i : ℤ, ℕ → V[i]} (h : IsCIRFibreJet v n C) (hn : 2 ≤ n) (hD : 0 ≤ D)
    (hv : ∀ (i : ℤ) (d : ℕ), d ≤ 2 → ∀ᵐ t ∂τ, ‖v i d t‖ ≤ D) (j : ℤ) :
    HasCIRLightBandInputs j (v j) (K*D) := by
  intro i
  have p (d : ℕ) (hd : d ≤ 1) : ∃ r : Lp (ContinuousMap (I[i]) E) ⊤ τ,
      ‖r‖ ≤ K*D ∧ ∀ᵐ t ∂τ, ∀ᵐ x ∂ν[i], r t x = v j d t x := by
    obtain ⟨q,_,hq,eq⟩ := h.continuousBand i j d (by omega)
    have hq' : ∀ᵐ t ∂τ, ‖q t‖ ≤ K*D := by
      filter_upwards [hq,hv i d (by omega),hv i (d+1) (by omega)] with t ht h₁ h₂
      exact ht.trans (mul_le_mul_of_nonneg_left (max_le h₁ h₂) (by positivity))
    obtain ⟨r,hr,er⟩ := exists_top_of_bochner_bound q (by positivity) hq'
    refine ⟨r,hr,?_⟩
    filter_upwards [er,eq] with t ht et
    rw [ht]
    exact et
  let r (d : ℕ) : Lp (ContinuousMap (I[i]) E) ⊤ τ := if hd : d ≤ 1 then (p d hd).choose else 0
  have hr (d : ℕ) (hd : d ≤ 1) : r d = (p d hd).choose := dite_eq_left hd
  refine ⟨r,?_,?_⟩
  · intro d hd
    rw [hr d hd]
    exact (p d hd).choose_spec.1
  · intro d hd
    rw [hr d hd]
    exact (p d hd).choose_spec.2

end DufetelleMath.MathematicalFinance
