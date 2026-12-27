/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.MeasurablePriceJetMultiplier
import DufetelleMath.MathematicalFinance.CIRFibreBandInputs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Multiplication of compatible physical fibre jets by price-smooth coefficients
which are only required to be jointly measurable in time and price. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem locallyIntegrable_smoothCoefficient {f : ℝ → ℝ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ x, |f x| ≤ B) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  have hc : IntegrableOn (fun _ : ℝ => B) s volume := continuousOn_const.integrableOn_compact hs
  exact hc.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))

private theorem smoothCoefficient_weakTest {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, g x*φ x) = -(∫ x, f x*deriv φ x) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := g) (v := φ) (v' := deriv φ)
    (fun x _ => hd x) (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (hf.integrable_smul_right_of_hasCompactSupport (hφ.continuous_deriv (by simp)) hc.deriv)
    (hg.integrable_smul_right_of_hasCompactSupport hφ.continuous hc)
    (hf.integrable_smul_right_of_hasCompactSupport hφ.continuous hc)
  exact (neg_eq_iff_eq_neg.mp h.symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {τ : Measure ℝ} [SFinite τ]
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" i "]" => (Lp (Lp E 2 (μ[i])) 2 τ : Type _)

private theorem smoothFibre_ac (j : ℤ) : volume ≪ μ[j] :=
  withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j x)).ne')

variable {n : ℕ} {B C : ℝ}

private theorem smoothFibreCoordinates {v : ∀ i : ℤ, ℕ → V[i]} (hv : IsCIRFibreJet (E := E) (τ := τ) v n C)
    (b : ℕ → ℝ → ℝ → ℝ) (hB : 0 ≤ B)
    (hm : ∀ d ≤ n, Measurable (fun z : ℝ × ℝ => b d z.1 z.2))
    (hb : ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ x, |b d t x| ≤ B) (i : ℤ) :
    ∃ w : ℕ → V[i], (∀ d ≤ n, ‖w d‖ ≤ (2 : ℝ)^n*(B*C)) ∧
      ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ᵐ x ∂volume,
        w d t x = vectorPriceJetProduct (fun k => b k t) (fun k => v i k t) d x := by
  let : IsLocallyFiniteMeasure μ[i] := IsLocallyFiniteMeasure.withDensity_ofReal (continuous_cirScalarPriceWeight i)
  have p := exists_measurablePriceJetProduct_bochnerSquare b (v i) hB hm hb (hv.bound i)
  let w (d : ℕ) := if hd : d ≤ n then (p d hd).choose else 0
  have hw (d : ℕ) (hd : d ≤ n) : w d = (p d hd).choose := dite_eq_left hd
  refine ⟨w,fun d hd => (congrArg norm (hw d hd)).le.trans (p d hd).choose_spec.1,ae_all_iff.2 ?_⟩
  intro d
  by_cases hd : d ≤ n
  · rw [hw d hd]
    exact (p d hd).choose_spec.2.mono fun _ ht _ => (smoothFibre_ac i).ae_le ht
  · exact ae_of_all _ fun _ h => (hd h).elim

/-- Bounded measurable scalar price jets preserve both weak price differentiation
and compatibility of the fibre representatives, with the exact binomial budget. -/
theorem IsCIRFibreJet.exists_smoothMul {v : ∀ i : ℤ, ℕ → V[i]} (hv : IsCIRFibreJet (E := E) (τ := τ) v n C)
    (b : ℕ → ℝ → ℝ → ℝ) (hB : 0 ≤ B)
    (hm : ∀ d ≤ n, Measurable (fun z : ℝ × ℝ => b d z.1 z.2))
    (hb : ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ x, |b d t x| ≤ B)
    (hd : ∀ᵐ t ∂τ, ∀ d < n, ∀ x, HasDerivAt (b d t) (b (d+1) t x) x) :
    ∃ w : ∀ i : ℤ, ℕ → V[i], IsCIRFibreJet (E := E) (τ := τ) w n ((2 : ℝ)^n*(B*C)) ∧
      ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ᵐ x ∂volume,
        w i d t x = vectorPriceJetProduct (fun k => b k t) (fun k => v i k t) d x := by
  choose w hw he using smoothFibreCoordinates hv b hB hm hb
  refine ⟨w,⟨hw,?_,?_⟩,he⟩
  · intro i j d hdn
    let r := Finset.range (d+1)
    have hcenter (k : ℕ) (_hk : k ∈ r) := hv.centers i j (d-k) ((Nat.sub_le _ _).trans hdn)
    filter_upwards [he i,he j,(eventually_all_finset r).mpr hcenter] with t hi hj ht
    filter_upwards [hi d hdn,hj d hdn,(eventually_all_finset r).mpr ht] with x hx hy hz
    refine hx.trans (Eq.trans ?_ hy.symm)
    exact Finset.sum_congr rfl fun k hk =>
      congrArg (fun z : E => (d.choose k : ℝ) • (b k t x • z)) (hz k hk)
  · intro i
    filter_upwards [he i,hv.tests i,hb,hd] with t ht ht' hb' hd'
    intro k hk a φ hφ hc
    let L : E →L[ℝ] ℝ := innerSL ℝ a
    have hu (d : ℕ) (hdn : d ≤ n) : LocallyIntegrable (b d t) volume :=
      locallyIntegrable_smoothCoefficient ((hm d hdn).comp measurable_prodMk_left) (hb' d hdn)
    have hV (d : ℕ) (_hdn : d ≤ n) : LocallyIntegrable (fun x => L (v i d t x)) volume :=
      (locallyIntegrable_of_memLp_priceDensity (continuous_cirScalarPriceWeight i)
        (cirScalarPriceWeight_pos i) (Lp.memLp (L.compLpL 2 μ[i] (v i d t)))).congr
        ((smoothFibre_ac i).ae_eq (L.coeFn_compLpL (v i d t)))
    have eq (d : ℕ) (hdn : d ≤ n) (ψ : ℝ → ℝ) :
        (∫ x, ⟪a,w i d t x⟫_ℝ*ψ x) =
          ∫ x, L (vectorPriceJetProduct (fun l => b l t) (fun l => v i l t) d x)*ψ x :=
      integral_congr_ae ((ht d hdn).mono fun x hx => congrArg (fun y => L y * ψ x) hx)
    rw [eq _ hk φ,eq _ hk.le (deriv φ)]
    exact vectorPriceJetProduct_weakTest hk L (fun l => b l t) (fun l => v i l t) hu hV
      (fun d hd => smoothCoefficient_weakTest (hu d hd.le) (hu (d+1) hd) (hd' d hd))
      (fun d hd => ht' d hd a) φ hφ hc

end DufetelleMath.MathematicalFinance
