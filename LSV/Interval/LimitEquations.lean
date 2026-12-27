/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.AllTests
import LSV.Interval.OccupationSlices

/-!
# Exact interior equation from a rate estimate and strong compactness

The construction uses no prescribed curve of joint laws and no assumption
on a representative of the L¹ limit. This is a conditional implication.
Existence of the required subsequence and the dissipation inequality are
separate mathematical tasks. An interior equation is not yet a path law.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {φ : ℕ → InteriorTest d} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {L : ℝ} {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

/-- Select a nonnegative Borel representative, identically zero outside
the physical cylinder. All convergence and weighted bounds are preserved. -/
theorem DensityLimit.representative (H : DensityLimit P pn p) :
    ∃ r : Cylinder → ℝ, Measurable r ∧ (∀ z, 0 ≤ r z) ∧
      (∀ z, point z ∉ d.domain → r z = 0) ∧ p =ᵐ[d.cylinder] r ∧ DensityLimit P pn r := by
  let S := point ⁻¹' d.domain
  have hm : MeasurableSet S := measurable_point ((measurable_fst measurableSet_Icc).inter
    ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet))
  have hi := H.strong.1.1
  let r := S.indicator (fun z => max (hi.mk p z) 0)
  have he : p =ᵐ[d.cylinder] r := by
    filter_upwards [d.ae_domain,H.limit_nonnegative,hi.ae_eq_mk] with z hz h₀ he
    rw [show r z = _ from indicator_of_mem (show z ∈ S from hz) _,← he,max_eq_left h₀]
  refine ⟨r,(hi.measurable_mk.max measurable_const).indicator hm,
    fun z => indicator_nonneg (fun _ _ => le_max_right _ _) _,
    fun z hz => indicator_of_notMem (show z ∉ S from hz) _,he,
    ⟨⟨H.strong.1.congr he,H.strong.2.1,?_⟩,H.positive,H.budget⟩⟩
  refine H.strong.2.2.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [he] with z hz
  simp only [hz]

/-- Every field refers to the same curve and density. No regularity of
the Borel coefficients outside the strip is asserted. -/
structure InteriorEquation (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) (p : Cylinder → ℝ)
    (C : ℝ → ProbabilityMeasure (ℝ × ℝ)) : Prop where
  continuous : ContinuousOn C (Icc 0 d.T)
  initial : C 0 = μ
  lives : ∀ t ∈ Icc 0 d.T, d.Lives (C t)
  calibration : ∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  outside : ∀ z, point z ∉ d.domain → p z = 0
  density : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t
  confinement : Integrable (fun w => P.R (Potential.ty w)) (d.occupation p)
  coefficients : Integrable (d.variance p) (d.occupation p) ∧
    Integrable d.b (d.occupation p) ∧
    Integrable (fun w => d.eta w^2) (d.occupation p) ∧
    Integrable (d.cross p) (d.occupation p)
  denominator : Measurable (d.denominator p) ∧ ∀ tx, 0 < d.denominator p tx
  exact : ∀ᵐ t ∂d.clock,
    Integrable (fun z => d.V (t,z)) (C t : Measure (ℝ × ℝ)) ∧
    Integrable (fun z => d.denominator p (t,z.1)) (C t : Measure (ℝ × ℝ)) ∧
    (fun z => d.denominator p (t,z.1)) =ᵐ[(C t : Measure (ℝ × ℝ))]
      (C t : Measure (ℝ × ℝ))[fun z => d.V (t,z) |
        MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance]
  equation : ∀ f : InteriorTest d,
    Integrable (f.action p) (d.occupation p) ∧
    IntegrableOn (sliceAverage C (f.action p)) (Icc 0 d.T) ∧
    ∀ t ∈ Icc 0 d.T, f.value (C t) = f.value μ + ∫ s in Ioc 0 t, sliceAverage C (f.action p) s

theorem Approximation.limit_equations (Z : ScalarRealization A μ)
    (S : Approximation P μ Z.Q φ L) (B : Bounds P D) (hμ : P.Initial μ)
    (hφ : InteriorTest.Core φ) {k : ℝ} (hk : 0 ≤ k) (h : S.RateBound Z.density k)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) (hi : Integrable p d.cylinder)
    (hs : Tendsto (fun n => ∫ z, |S.density Z.density (σ n) z - p z| ∂d.cylinder)
      atTop (𝓝 0)) :
    ∃ r C, p =ᵐ[d.cylinder] r ∧ DensityLimit P (fun n => S.density Z.density (σ n)) r ∧
      InteriorEquation P μ Z.Q r C := by
  obtain ⟨H,M,hM⟩ := S.limit_of_strong Z.density (S.energy_balance Z B) hk h σ p hi hs
  obtain ⟨r,hr,h₀,ho,he,H'⟩ := H.representative
  obtain ⟨C,hC,hC₀,hl,hcal,hlaw,hf⟩ :=
    S.recover Z.density B A hσ H' hM hφ Z.equation.1.continuousOn hμ.1 hr h₀
  refine ⟨r,C,he,H',hC,hC₀,fun t _ => hl t,hcal,hr,h₀,ho,hlaw,H'.occupation_R hr h₀,
    H'.characteristics B A hr h₀,⟨d.denom_measurable hr,d.denom_positive r⟩,
    H'.law_moment B hr h₀ hlaw,fun f => ?_⟩
  have ha := H'.action_integrable B A hr h₀ f
  obtain ⟨_,hi',he'⟩ := d.disintegrate hr h₀ hlaw (f.action_measurable hr) ha
  refine ⟨ha,hi',fun t ht => ?_⟩
  rw [he' t ht]
  exact hφ.extend H' B A hr h₀ μ (C t) ht (hf t ht) f

/-- Unconditional construction of the scalar law, the core and the
approximations. The second clause specifies precisely the two estimates
still required to obtain the interior equation. -/
theorem calibrated_interior_reduction (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ (Z : ScalarRealization A μ) (φ : ℕ → InteriorTest d), InteriorTest.Core φ ∧
      ∀ L > 0, ∃ S : Approximation P μ Z.Q φ L, S.EnergyBalance ∧
      ∀ k ≥ 0, S.RateBound Z.density k →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∀ p : Cylinder → ℝ, Integrable p d.cylinder →
      Tendsto (fun n => ∫ z, |S.density Z.density (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0) →
      ∃ r C, p =ᵐ[d.cylinder] r ∧ DensityLimit P (fun n => S.density Z.density (σ n)) r ∧
        InteriorEquation P μ Z.Q r C := by
  obtain ⟨Z,hZ⟩ := calibrated_galerkin_existence A B μ hμ
  obtain ⟨φ,hφ⟩ := InteriorTest.exists_core d
  refine ⟨Z,φ,hφ,fun L hL => ?_⟩
  obtain ⟨S,hS⟩ := hZ φ L hL
  exact ⟨S,hS,fun _ hk h _ hσ _ hi hs => S.limit_equations Z B hμ hφ hk h hσ hi hs⟩

end
end LSV.Interval
