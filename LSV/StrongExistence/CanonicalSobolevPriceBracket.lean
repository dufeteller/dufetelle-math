/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SobolevPriceBracket
import LSV.StrongExistence.FactorFirstPricePrefactor

/-! Local bracket comparison with the original canonical price coefficients. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- Replace the inverse root by its local Sobolev representative along
both prices and bound the squared gap of the original price coefficients.
The compact factor set can lie in either of the chapter's factor domains. -/
theorem exists_integrable_original_price_bracket_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : WholeSpaceGeneratorFluxes S) (ν : Measure ℝ) [SFinite ν]
    (hTime : ∀ᵐ t ∂ν, t ∈ Icc 0 d.T)
    (X Y : ℝ → Ω → ℝ × ℝ)
    (hX : Measurable (fun w : ℝ × Ω => (X w.1 w.2).1))
    (hY : Measurable (fun w : ℝ × Ω => (Y w.1 w.2).1))
    {R p V La Lv Lr : ℝ} (hR : 0 ≤ R) (hp : 1 < p)
    (hV : 0 ≤ V) (hLa : 0 ≤ La) (hLv : 0 ≤ Lv) (hLr : 0 ≤ Lr)
    (K : Set ℝ)
    (hCoef : ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ K,
      |Real.sqrt (Real.exp (d.ell (t,(x,z))))| ≤ V ∧
      |d.a (t,x) - d.a (t,y)| ≤ La * |x - y| ∧
      |Real.sqrt (Real.exp (d.ell (t,(x,z)))) - Real.sqrt (Real.exp (d.ell (t,(y,z))))| ≤ Lv * |x - y| ∧
      |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ Lr * |x - y|)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hMargX : ∀ᵐ t ∂ν, μ.map (fun ω => (X t ω).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂ν, μ.map (fun ω => (Y t ω).1) = volume.withDensity (fun x => q (t,x)))
    (hBound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ c)
    (active : ℝ × Ω → Prop)
    (hActive : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      (X w.1 w.2).1 ∈ Icc (-R) R ∧ (Y w.1 w.2).1 ∈ Icc (-R) R ∧
      (X w.1 w.2).2 ∈ K ∧ (X w.1 w.2).2 = (Y w.1 w.2).2)
    (F D : ℝ × ℝ → ℝ) (hF : Measurable F) (hD : Measurable D) :
    let J := Icc (-R - 1) (R + 1)
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, F (t,x) =
      (Real.sqrt (d.wholeSpaceConditionalMoment S.density (t,x)))⁻¹) →
    (∀ᵐ t ∂ν, ∀ x ∈ J, ∀ y ∈ J,
      IntervalIntegrable (fun z => D (t,z)) volume x y ∧
        F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) →
    (∫⁻ t, ((1 + ∫⁻ y in J,
      ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ∞ →
    let σ := fun (t : ℝ) (z : ℝ × ℝ) =>
      let k := Real.exp z.1 * Real.sqrt (d.wholeSpaceEffectiveVariance S.density (t,z))
      let r := d.rho (t,z)
      (k * r, k * Real.sqrt (1 - r^2))
    ∃ G : ℝ × Ω → ℝ, Integrable G (ν.prod μ) ∧
      ∀ᵐ w : ℝ × Ω ∂ν.prod μ, 0 ≤ G w ∧ (active w →
        let x := X w.1 w.2
        let y := Y w.1 w.2
        ((σ w.1 x).1 - (σ w.1 y).1)^2 + ((σ w.1 x).2 - (σ w.1 y).2)^2 ≤
          |Real.exp x.1 - Real.exp y.1| * G w) := by
  intro J hRep hFTC hEnergy σ
  let Q := Icc (-R) R
  let M := fun w => (Real.sqrt (d.wholeSpaceConditionalMoment S.density w))⁻¹
  let K₀ := fun (t : ℝ) (z : ℝ × ℝ) =>
    factorFirstPricePrefactor z.1 (d.a (t,z.1)) (Real.sqrt (Real.exp (d.ell (t,z)))) (d.rho (t,z))
  have hM : Measurable M := H.core.conditional_measurable.sqrt.inv
  have hQJ : Q ⊆ J := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hTime' : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, w.1 ∈ Icc 0 d.T :=
    Measure.quasiMeasurePreserving_fst.ae hTime
  have hMX := hMargX.mono (fun _ ht => ht.symm ▸ withDensity_absolutelyContinuous _ _)
  have hMY := hMargY.mono (fun _ ht => ht.symm ▸ withDensity_absolutelyContinuous _ _)
  have hRepX := price_marginal_local_representatives_agree μ ν (fun t ω => (X t ω).1) hX
    hMX J measurableSet_Icc F M hF hM hRep
  have hRepY := price_marginal_local_representatives_agree μ ν (fun t ω => (Y t ω).1) hY
    hMY J measurableSet_Icc F M hF hM hRep
  obtain ⟨C, L, hC, hL, hCL⟩ :=
    factorFirstPricePrefactor_bounds (R := R) (M := d.amax) d.amin_pos hV hLa hLv hLr
      d.rhoStar_nonneg d.rhoStar_lt_one
  have hPref : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      (X w.1 w.2).1 ∈ Q ∧ (Y w.1 w.2).1 ∈ Q ∧
      ‖K₀ w.1 (X w.1 w.2)‖ ≤ C ∧ ‖K₀ w.1 (Y w.1 w.2)‖ ≤ C ∧
      ‖K₀ w.1 (X w.1 w.2) - K₀ w.1 (Y w.1 w.2)‖ ≤ L * |(X w.1 w.2).1 - (Y w.1 w.2).1| := by
    filter_upwards [hActive, hTime'] with w hw ht ha
    obtain ⟨hx, hy, hz, hez⟩ := hw ha
    let x := (X w.1 w.2).1
    let y := (Y w.1 w.2).1
    let z := (X w.1 w.2).2
    obtain ⟨hu, hab, huv, hrs⟩ := hCoef w.1 ht x hx y hy z hz
    have hv := (hCoef w.1 ht y hy x hx z hz).1
    have hs : (X w.1 w.2) = (x,z) := rfl
    have hy' : (Y w.1 w.2) = (y,z) := Prod.ext rfl hez.symm
    rw [hs, hy']
    exact ⟨hx, hy, hCL hx hy (d.a_bounds _ ht _) (d.a_bounds _ ht _) hu hv
      (d.rho_bound _ ht _ _) (d.rho_bound _ ht _ _) hab huv hrs⟩
  obtain ⟨G, hGi, hG⟩ := exists_integrable_price_bracket_budget_of_sobolev μ ν
    (fun t ω => (X t ω).1) (fun t ω => (Y t ω).1) hX F D hF hD hR hp hC hL q hq c hc
    hMargX hBound (fun w => K₀ w.1 (X w.1 w.2)) (fun w => K₀ w.1 (Y w.1 w.2)) active hPref hFTC hEnergy
  refine ⟨G, hGi, ?_⟩
  filter_upwards [hG, hRepX, hRepY, hActive, hTime'] with w ⟨hG₀, hG⟩ hRepX hRepY hAct ht
  refine ⟨hG₀, fun ha => ?_⟩
  obtain ⟨hx, hy, _, _⟩ := hAct ha
  have h₁ : σ w.1 (X w.1 w.2) = F (w.1,(X w.1 w.2).1) • K₀ w.1 (X w.1 w.2) := by
    rw [hRepX (hQJ hx)]
    exact d.factorFirstPricePrefactor_eq S.density _ _ _ ht
  have h₂ : σ w.1 (Y w.1 w.2) = F (w.1,(Y w.1 w.2).1) • K₀ w.1 (Y w.1 w.2) := by
    rw [hRepY (hQJ hy)]
    exact d.factorFirstPricePrefactor_eq S.density _ _ _ ht
  dsimp only
  rw [h₁, h₂]
  exact hG ha

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
