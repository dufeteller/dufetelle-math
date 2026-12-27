/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SobolevDirection

/-!
# Interior solution with simultaneous Sobolev regularity

The density of time and space and the density used in the Sobolev
conclusion agree on the entire plane. There is one selected curve,
before the choice of a time slab or an exponent.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

variable {D : Directions d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

theorem Model.sliceLaw_extended (d : Model) (p : Cylinder → ℝ) (t : ℝ) :
    d.sliceLaw p t = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z => ENNReal.ofReal (d.extended p (t,z))) := by
  rw [sliceLaw,d.plane_eq,← withDensity_indicator d.band_measurable]
  congr 1
  funext z
  by_cases hb : z ∈ d.band <;> simp [extended,hb]

theorem Model.occupation_extended (d : Model) (hp : Measurable p) :
    d.occupation p = d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended p w)) := by
  let f := fun w => ENNReal.ofReal (p (regroup w))
  have he : (fun w => ENNReal.ofReal (d.extended p w)) =
      (univ ×ˢ d.band).indicator f := by
    funext w
    rw [d.extended_eq]
    by_cases hw : w ∈ univ ×ˢ d.band
    · rw [indicator_of_mem hw,indicator_of_mem hw]
      rfl
    · rw [indicator_of_notMem hw,indicator_of_notMem hw,ENNReal.ofReal_zero]
  rw [he,withDensity_indicator (MeasurableSet.univ.prod d.band_measurable),d.ambient_eq]
  ext1 s hs
  rw [occupation,Measure.map_apply measurable_point hs,withDensity_apply _ (measurable_point hs),
    withDensity_apply _ hs]
  have h := (MeasurePreserving.symm regroup d.regroup_preserving).restrict_preimage hs
  exact h.lintegral_comp (f := f) (hp.comp regroup.measurable).ennreal_ofReal

/-- Sobolev regularity in both spatial variables. The mixed time norm of
the undifferentiated density is recorded as well as both derivatives. -/
structure Sobolev (d : Model) (f : Point → ℝ) (δ r : ℝ) : Prop where
  root : MemLp (fun w => f w ^ (1/r)) (ENNReal.ofReal r) (d.slab δ)
  mass : MemLp (fun t => ∫ z, |f (t,z)|) (ENNReal.ofReal r) (d.late δ)
  price : DirectionalRegularity (d.late δ) f r (1,0)
  factor : DirectionalRegularity (d.late δ) f r (0,1)

theorem Approximation.limit_sobolev (Z : ScalarRealization H μ)
    (S : Approximation P μ Z.Q φ L) (hr : 1 < r) (hδ : 0 < δ)
    (hb : S.ScoreBudget Z.density r) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hl : DensityLimit P (fun n => S.density Z.density (σ n)) p)
    (hc : InteriorEquation P μ Z.Q p C) :
    Sobolev d (d.extended p) δ r := by
  have hp0 := d.extended_nonnegative hc.nonnegative
  refine ⟨density_root_memLp _ _ _ (zero_lt_one.trans hr) (hl.strong_late hδ).1 (ae_of_all _ hp0),
    ?_,S.limit_direction Z (u := S.X Z.density) (Or.inl ⟨rfl,rfl⟩) hr hδ hb hσ hl hc,
    S.limit_direction Z (u := S.Y) (Or.inr ⟨rfl,rfl⟩) hr hδ hb hσ hl hc⟩
  apply (memLp_const (1 : ℝ)).ae_eq
  filter_upwards [hc.late_mass hδ] with t ht
  simp only [abs_of_nonneg (hp0 _),ht]

theorem calibrated_sobolev_existence (H : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ (Z : ScalarRealization H μ) (p : Cylinder → ℝ)
      (C : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      InteriorEquation P μ Z.Q p C ∧
      (∃ pn, DensityLimit P pn p) ∧
      d.occupation p = d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended p w)) ∧
      (∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = volume.withDensity
        (fun z => ENNReal.ofReal (d.extended p (t,z)))) ∧
      ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, B.Allows r → Sobolev d (d.extended p) δ r := by
  obtain ⟨L,Z,φ,S,M,σ,p,C,_,_,_,_,_,hb,hσ,hl,hc⟩ := calibrated_interior_existence H B μ hμ
  exact ⟨Z,p,C,hc,⟨_,hl⟩,d.occupation_extended hc.measurable,
    hc.density.mono fun t ht => ht.trans (d.sliceLaw_extended p t),
    fun _ hδ r hr => S.limit_sobolev Z hr.1 hδ (hb r hr) hσ hl hc⟩

end
end LSV.Interval
