/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SobolevPriceBracket
import LSV.StrongExistence.SpecifiedFactorFirstLaw

/-! The bracket estimate of Proposition 15.4 for a specified coefficient law. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV

/-- Under the same prescribed price marginal, the Sobolev representative
of the inverse-root moment gives an integrable bound for the squared gap
of the two genuine price coefficients. -/
theorem exists_integrable_specified_price_bracket_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [SFinite ν]
    (X Y : ℝ → Ω → ℝ × ℝ)
    (hX : Measurable (fun w : ℝ × Ω => (X w.1 w.2).1))
    (hY : Measurable (fun w : ℝ × Ω => (Y w.1 w.2).1))
    (c : FactorFirstCoefficients) (M : ℝ × ℝ → ℝ) (hM : Measurable M)
    (K₀ : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hprice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • K₀ (t,z))
    {R p C L : ℝ} (hR : 0 ≤ R) (hp : 1 < p) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hMargX : ∀ᵐ t ∂ν, μ.map (fun ω => (X t ω).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂ν, μ.map (fun ω => (Y t ω).1) = volume.withDensity (fun x => q (t,x)))
    (hBound : ∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ b)
    (active : ℝ × Ω → Prop)
    (hPref : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      (X w.1 w.2).1 ∈ Icc (-R) R ∧ (Y w.1 w.2).1 ∈ Icc (-R) R ∧
      ‖K₀ (w.1,X w.1 w.2)‖ ≤ C ∧ ‖K₀ (w.1,Y w.1 w.2)‖ ≤ C ∧
      ‖K₀ (w.1,X w.1 w.2) - K₀ (w.1,Y w.1 w.2)‖ ≤
        L * |(X w.1 w.2).1 - (Y w.1 w.2).1|)
    (F D : ℝ × ℝ → ℝ) (hF : Measurable F) (hD : Measurable D) :
    let J := Icc (-R - 1) (R + 1)
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, F (t,x) = M (t,x)) →
    (∀ᵐ t ∂ν, ∀ x ∈ J, ∀ y ∈ J,
      IntervalIntegrable (fun z => D (t,z)) volume x y ∧
        F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) →
    (∫⁻ t, ((1 + ∫⁻ y in J,
      ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ⊤ →
    ∃ G : ℝ × Ω → ℝ, Integrable G (ν.prod μ) ∧
      ∀ᵐ w : ℝ × Ω ∂ν.prod μ, 0 ≤ G w ∧ (active w →
        let x := X w.1 w.2
        let y := Y w.1 w.2
        (c.priceB (w.1,x) - c.priceB (w.1,y))^2 +
          (c.priceU (w.1,x) - c.priceU (w.1,y))^2 ≤
          |Real.exp x.1 - Real.exp y.1| * G w) := by
  intro J hRep hFTC hEnergy
  have hQJ : Icc (-R) R ⊆ J := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hMX := hMargX.mono (fun _ ht => ht.symm ▸ withDensity_absolutelyContinuous _ _)
  have hMY := hMargY.mono (fun _ ht => ht.symm ▸ withDensity_absolutelyContinuous _ _)
  have hRepX := price_marginal_local_representatives_agree μ ν (fun t ω => (X t ω).1) hX
    hMX J measurableSet_Icc F M hF hM hRep
  have hRepY := price_marginal_local_representatives_agree μ ν (fun t ω => (Y t ω).1) hY
    hMY J measurableSet_Icc F M hF hM hRep
  obtain ⟨G, hGi, hG⟩ := exists_integrable_price_bracket_budget_of_sobolev μ ν
    (fun t ω => (X t ω).1) (fun t ω => (Y t ω).1) hX F D hF hD hR hp hC hL q hq b hb
    hMargX hBound (fun w => K₀ (w.1,X w.1 w.2)) (fun w => K₀ (w.1,Y w.1 w.2)) active hPref hFTC hEnergy
  refine ⟨G, hGi, ?_⟩
  filter_upwards [hG, hRepX, hRepY, hPref] with w ⟨hG₀,hG⟩ hRepX hRepY hA
  refine ⟨hG₀, fun ha => ?_⟩
  obtain ⟨hx,hy,_,_,_⟩ := hA ha
  have h₁ := (hprice w.1 (X w.1 w.2)).trans
    (congrArg (fun m : ℝ => m • K₀ (w.1,X w.1 w.2)) (hRepX (hQJ hx)).symm)
  have h₂ := (hprice w.1 (Y w.1 w.2)).trans
    (congrArg (fun m : ℝ => m • K₀ (w.1,Y w.1 w.2)) (hRepY (hQJ hy)).symm)
  have hh := hG ha
  dsimp only at hh ⊢
  rw [← h₁, ← h₂] at hh
  exact hh

end LSV
