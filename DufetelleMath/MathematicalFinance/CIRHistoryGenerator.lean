/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCoordinateLaw

/-! Generator identities for all finite histories of the coordinate process. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

variable {ν rate T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

variable {Q A C : Path}

local notation "Ω" => (Θ → State)
local notation "evalAt[" t "]" => (fun ω : Ω => ω t)
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)

private theorem integral_of_cirTilt {Q₀ : Measure State} (hac : Q₀ ≪ μ)
    (v : H) (hv : ∀ᵐ z ∂μ, 0 ≤ v z) (φ : State → ℝ) :
    (∫ z, φ z ∂Q₀.withDensity (fun z => ENNReal.ofReal (v z))) =
      ∫ z, v z * φ z ∂Q₀ := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (Lp.stronglyMeasurable v).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hac.ae_le ?_)
  filter_upwards [hv] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

/-- On each history event of the price and factor, the generator integrated in
time gives the increment of each compact smooth spatial test. -/
def HasCIRHistoryGenerator (ν rate ξ : ℝ) (hT : 0 ≤ T) (A C : Path) (P : Measure Ω) : Prop :=
  ∀ (B : Θ → Set State), (∀ i, MeasurableSet (B i)) →
    ∀ (I : Finset Θ) (s t : Θ), (∀ i ∈ I, i ≤ s) → s ≤ t →
    ∀ φ : State → ℝ, IsCIRGeneratorTest φ →
      let R := P.restrict {ω | ∀ i ∈ I, ω i ∈ B i}
      let b := fun u => ∫ z, cirPhysicalSpatialGenerator ν rate ξ (A (s.val+u))
        (C (s.val+u)) φ z ∂R.map evalAt[clampTimeInterval hT (s.val+u)]
      IntegrableOn b (Ioc 0 (t.val-s.val)) ∧
        (∫ z, φ z ∂R.map evalAt[t]) - (∫ z, φ z ∂R.map evalAt[s]) =
          ∫ u in Ioc 0 (t.val-s.val), b u

include hν hr in
theorem HasCIRHistoryEvolution.generator (hT : 0 ≤ T) {Z : ℝ → ℝ → Op} {P : Measure Ω}
    (hq : IsCIRRegularReference ν rate T Q) (h : IsCIRPricingEvolution T ξ Q A C Z)
    (hp : HasCIRHistoryEvolution Q Z P) : HasCIRHistoryGenerator ν rate ξ hT A C P := by
  have hac (t : Θ) : law[Q,t] ≪ μ := by
    rw [cirPriceGammaLaw,cirLightEnergyMeasure_withDensity_price hν hr 0 _ (hq.1 t).1]
    exact withDensity_absolutelyContinuous _ _
  intro B hB I s t hs hst φ hφ R b
  obtain ⟨v,hv,he,ht⟩ := hp B hB I s hs
  have h₀ (ψ : State → ℝ) : (∫ z, ψ z ∂R.map evalAt[s]) =
      ∫ z, v z * ψ z ∂law[Q,s] := by
    unfold R
    rw [he,integral_of_cirTilt (hac s) v hv]
  have h₁ (r : Θ) (hsr : s ≤ r) (ψ : State → ℝ) :
      (∫ z, ψ z ∂R.map evalAt[r]) = ∫ z, Z s.val r.val v z * ψ z ∂law[Q,r] := by
    unfold R
    rw [ht r hsr,integral_of_cirTilt (hac r) _ (h.1 _ _ hsr v hv)]
  let d (u : ℝ) := ∫ z, Z s.val (s.val+u) v z *
    cirPhysicalSpatialGenerator ν rate ξ (A (s.val+u)) (C (s.val+u)) φ z
      ∂cirPriceGammaLaw ν rate (Q (s.val+u))
  have hd : b =ᵐ[volume.restrict (Ioc 0 (t.val-s.val))] d := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t.val-s.val))] with u hu
    have hu' : s.val+u ∈ Icc 0 T := ⟨add_nonneg s.property.1 hu.1.le,
      (le_sub_iff_add_le'.mp hu.2).trans t.property.2⟩
    unfold b
    rw [clampTimeInterval_apply_of_mem hT hu']
    exact h₁ ⟨s.val+u,hu'⟩ (le_add_of_nonneg_right hu.1.le) _
  have hg := (h.2.2.2 s.val t.val s.property.1 hst t.property.2 v).2.2 φ hφ
  refine ⟨hg.1.congr hd.symm,?_⟩
  rw [h₁ t hst,h₀,integral_congr_ae hd]
  exact hg.2

end DufetelleMath.MathematicalFinance
