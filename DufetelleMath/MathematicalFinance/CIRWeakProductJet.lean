/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceBandReconstruction
import Foundations.Analysis.BochnerPriceJetProduct
import Foundations.Analysis.LocallyIntegrableWeightedPrice
import DufetelleMath.MathematicalFinance.CIRScalarPricePivotCenters

/-! Reconstruction and distributional identification of a Leibniz jet from unit bands. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {τ : Measure ℝ} [SFinite τ] (j : ℤ)
local notation "I[" i "]" => Icc (i : ℝ) ((i : ℝ)+1)
local notation "ν[" i "]" => volume.comap (Subtype.val : I[i] → ℝ)
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "U" => (Lp (Lp ℝ 2 μ) 2 τ : Type)
local notation "V" => (Lp (Lp E 2 μ) 2 τ : Type _)
local notation "P[" u "," v "," k "]" => bochnerPriceJetProduct u v k

variable [SecondCountableTopology (Lp E 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)))]

/-- Every unweighted band carries the same pointwise Leibniz expression and bound. -/
def HasCIRProductBands (u : ℕ → U) (v : ℕ → V) (k : ℕ) (B : ℝ) : Prop :=
  ∀ i : ℤ, ∃ z : Lp (Lp E 2 (ν[i])) 2 τ, ‖z‖ ≤ B ∧
    ∀ᵐ t ∂τ, (fun x : I[i] => P[u,v,k] t x) =ᵐ[ν[i]] z t

/-- All bands determine one square-integrable coordinate at the smooth center.
The representative is given with respect to Lebesgue measure so it can be tested directly. -/
theorem exists_cirProductSection (u : ℕ → U) (v : ℕ → V) (k : ℕ) {B : ℝ}
    (h : HasCIRProductBands j u v k B) :
    ∃ z : V, ‖z‖ ≤ cirPriceBandReconstructionBound * B ∧
      ∀ᵐ t ∂τ, P[u,v,k] t =ᵐ[volume] z t := by
  choose z hz he using h
  have hB := (norm_nonneg (z 0)).trans (hz 0)
  obtain ⟨f,hf,ef⟩ := exists_joint_bochnerPriceJetProduct u v k
  have hAC : volume ≪ μ :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j x)).ne')
  have e (i : ℤ) : ∀ᵐ t ∂τ, (fun x : I[i] => f (t,x)) =ᵐ[ν[i]] z i t := by
    have mp := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := I[i]) measurableSet_Icc
    filter_upwards [ef,he i] with t ht ht'
    exact (mp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (hAC.ae_eq ht))).trans ht'
  obtain ⟨w,hw,ew⟩ := exists_cirPriceBandTimeSections f hf hB z hz e j
  refine ⟨w,hw,?_⟩
  filter_upwards [ef,ew] with t ht ht'
  exact (hAC.ae_eq ht).symm.trans ht'

/-- The order-n product in the actual smooth weight, with a single full set of times
for every coordinate, every Hilbert observation and every compact price test. -/
def IsCIRWeakProductJet (u : ℕ → U) (v : ℕ → V) (n : ℕ) (B : ℝ) (w : ℕ → V) : Prop :=
  (∀ k ≤ n, ‖w k‖ ≤ cirPriceBandReconstructionBound * B) ∧
  ∀ᵐ t ∂τ, (∀ k ≤ n, P[u,v,k] t =ᵐ[volume] w k t) ∧
    ∀ k < n, ∀ (a : E) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,w (k+1) t x⟫_ℝ*φ x) = -(∫ x, ⟪a,w k t x⟫_ℝ*deriv φ x)

/-- Weak price tests on the factors and the mixed band estimates suffice for the
global weak product. No price derivative of the top scalar multiplier is used. -/
theorem exists_cirWeakProductJet (u : ℕ → U) (v : ℕ → V) (n : ℕ) {B : ℝ}
    (h : ∀ k ≤ n, HasCIRProductBands j u v k B)
    (hu : ∀ᵐ t ∂τ, ∀ k < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (k+1) t x*φ x) = -(∫ x, u k t x*deriv φ x))
    (hv : ∀ᵐ t ∂τ, ∀ k < n, ∀ (a : E) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,v (k+1) t x⟫_ℝ*φ x) = -(∫ x, ⟪a,v k t x⟫_ℝ*deriv φ x)) :
    ∃ w : ℕ → V, IsCIRWeakProductJet j u v n B w := by
  have p (k : ℕ) (hk : k ≤ n) := exists_cirProductSection j u v k (h k hk)
  let w (k : ℕ) : V := if hk : k ≤ n then (p k hk).choose else 0
  have he (k : ℕ) : ∀ᵐ t ∂τ, k ≤ n → P[u,v,k] t =ᵐ[volume] w k t := by
    by_cases hk : k ≤ n
    · rw [show w k = (p k hk).choose from dite_eq_left hk]
      exact (p k hk).choose_spec.2.mono fun _ ht _ => ht
    · exact ae_of_all _ fun _ h' => (hk h').elim
  refine ⟨w,?_,?_⟩
  · intro k hk
    rw [show w k = (p k hk).choose from dite_eq_left hk]
    exact (p k hk).choose_spec.1
  filter_upwards [hu,hv,ae_all_iff.mpr he] with t h₁ h₂ h₃
  refine ⟨h₃,?_⟩
  intro k hk a φ hφ hc
  let L : E →L[ℝ] ℝ := innerSL ℝ a
  have hw := continuous_cirScalarPriceWeight j
  have hp := cirScalarPriceWeight_pos j
  have hAC : volume ≪ μ :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hl (d : ℕ) (_hd : d ≤ n) : LocallyIntegrable (fun x => L (v d t x)) volume :=
    (locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp (L.compLpL 2 μ (v d t)))).congr
      (hAC.ae_eq (L.coeFn_compLpL (v d t)))
  exact bochnerPriceJetProduct_weakTest u v L t
    (fun d _ => locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp (u d t))) hl
    h₁ (fun d hd => h₂ d hd a) w h₃ hk φ hφ hc

end DufetelleMath.MathematicalFinance
