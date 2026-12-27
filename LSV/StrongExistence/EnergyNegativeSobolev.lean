/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyDensityTrace

/-! A square-integrable divergence current defines the distributional time
derivative as a Bochner L² curve in the dual periodic Sobolev space. -/

open MeasureTheory Set LSV.CommonMarginal
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace LSV

/-- The real square-integrable functions on the normalized rectangle. -/
abbrev PeriodicRectangleL2 (Lx Ly : ℝ) :=
  Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly))

private theorem continuous_memLp_rectangle (Lx Ly : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 ((cellMeasure Lx).prod (cellMeasure Ly)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) hf.continuousOn
  have : IsFiniteMeasure ((cellMeasure Lx).prod (cellMeasure Ly)) := by
    refine ⟨?_⟩
    rw [normalized_rectangle_measure,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top _ _)
  have b : MemLp f ∞ ((cellMeasure Lx).prod (cellMeasure Ly)) := by
    apply memLp_top_of_bound hf.aestronglyMeasurable B
    rw [normalized_rectangle_measure]
    exact (Measure.ae_smul_measure (rectangleMeasure_ae_mem Lx Ly) _).mono hB
  exact b.mono_exponent le_top

/-- The graph coordinates for a smooth test: its value and its two
spatial derivatives in the real rectangle L² space. -/
def smoothPeriodicSobolevJet (Lx Ly : ℝ) (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly :=
  ⟨(continuous_memLp_rectangle Lx Ly hψ.continuous).toLp ψ,
    (continuous_memLp_rectangle Lx Ly (smooth_partialX ψ hψ).continuous).toLp (partialX ψ),
    (continuous_memLp_rectangle Lx Ly (smooth_partialY ψ hψ).continuous).toLp (partialY ψ)⟩

/-- Periodic H¹ defined as the closure of smooth periodic functions in
the norm of the graph of the two first derivatives. -/
def periodicSobolevH1 (Lx Ly : ℝ) :
    Submodule ℝ (PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly) :=
  (Submodule.span ℝ {v | ∃ (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ),
    PeriodicXY ψ Lx Ly ∧ v=smoothPeriodicSobolevJet Lx Ly ψ hψ}).topologicalClosure

/-- A smooth periodic test is an element of the Sobolev space with its
usual gradient coordinates. -/
def smoothPeriodicSobolevTest {Lx Ly : ℝ} (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : PeriodicXY ψ Lx Ly) : periodicSobolevH1 Lx Ly :=
  ⟨smoothPeriodicSobolevJet Lx Ly ψ hψ, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨ψ,hψ,hp,rfl⟩)⟩

/-- The dual of the periodic H¹ space. -/
abbrev periodicSobolevHminusOne (Lx Ly : ℝ) :=
  periodicSobolevH1 Lx Ly →L[ℝ] ℝ

private def periodicDivergenceCLM (Lx Ly : ℝ) :
    (PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly) →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let X := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let tail := (ContinuousLinearMap.snd ℝ X (X × X)).comp H.subtypeL
  let dx := (ContinuousLinearMap.fst ℝ X X).comp tail
  let dy := (ContinuousLinearMap.snd ℝ X X).comp tail
  let Bx := ((ContinuousLinearMap.compL ℝ H X ℝ).flip dx).comp (innerSL ℝ)
  let By := ((ContinuousLinearMap.compL ℝ H X ℝ).flip dy).comp (innerSL ℝ)
  (-(Lx*Ly)/2) • (Bx.comp (ContinuousLinearMap.fst ℝ X X)+By.comp (ContinuousLinearMap.snd ℝ X X))

private theorem rectangle_real_representative {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (j : ℝ × (ℝ × ℝ) → ℝ) (hj : MemLp j 2 (activeRectMeasure T Lx Ly)) :
    ∃ J : ℝ → PeriodicRectangleL2 Lx Ly, MemLp J 2 (activeTimeMeasure T) ∧
      ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, J t z=j (t,z) := by
  obtain ⟨V,hV,eV⟩ := exists_rectangle_representative hx hy j hj
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let A := Complex.reCLM.compLpL 2 ν
  let J := A ∘ V
  refine ⟨J,A.comp_memLp' hV,?_⟩
  filter_upwards [eV] with t ht
  have a : ∀ᵐ z ∂rectangleMeasure Lx Ly, A (V t) z=(V t z).re := by
    have hc : ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹≠0 := by positivity
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact Complex.reCLM.coeFn_compLpL (V t)
  filter_upwards [a,ht] with z hz hz'
  change A (V t) z = _
  rw [hz,hz',Complex.ofReal_re]

private theorem normalized_real_L2_inner {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U V : PeriodicRectangleL2 Lx Ly) (u v : ℝ × ℝ → ℝ)
    (hU : (U : ℝ × ℝ → ℝ)=ᵐ[rectangleMeasure Lx Ly] u)
    (hV : (V : ℝ × ℝ → ℝ)=ᵐ[rectangleMeasure Lx Ly] v) :
    ⟪U,V⟫_ℝ=(Lx⁻¹*Ly⁻¹)*physicalPair Lx Ly u v := by
  let I := fun z : ℝ × ℝ => ⟪U z,V z⟫_ℝ
  rw [L2.inner_def]
  change (∫ z, I z ∂(cellMeasure Lx).prod (cellMeasure Ly))=_
  rw [congrArg (fun μ : Measure (ℝ × ℝ) => ∫ z, I z ∂μ) (normalized_rectangle_measure Lx Ly),
    integral_smul_measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hU,hV] with z hz hz'
  change ⟪U z,V z⟫_ℝ=u z*v z
  rw [hz,hz',Real.inner_apply]

/-- The weak time derivative, represented by a square-integrable curve
in periodic H⁻¹ and tested against smooth periodic spatial functions. -/
def HasPeriodicTimeDerivativeHminusOne (T Lx Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (p₀ : ℝ × ℝ → ℝ) : Prop :=
    ∃ D : ℝ → periodicSobolevHminusOne Lx Ly, MemLp D 2 (activeTimeMeasure T) ∧
      ∀ (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hper : PeriodicXY ψ Lx Ly),
        ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 T) ∧ m 0 = physicalPair Lx Ly p₀ ψ ∧
          (∀ᵐ t ∂activeTimeMeasure T, m t=physicalPair Lx Ly (fun z => p (t,z)) ψ) ∧
          ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
            -(∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T) =
              ∫ t, D t (smoothPeriodicSobolevTest ψ hψ hper)*β t ∂activeTimeMeasure T

set_option maxHeartbeats 2000000 in
/-- The distributional divergence of two L² currents has a Bochner
L² representative in periodic H⁻¹. The weak equation fixes its action
on periodic smooth spatial tests and gives the original initial trace. -/
theorem TestsRealDivergenceFrom.has_time_derivative_memLp_hminusOne {T Lx Ly : ℝ}
    (hx : 0 < Lx) (hy : 0 < Ly) {p J K : ℝ × (ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ → ℝ}
    (iJ : MemLp J 2 (activeRectMeasure T Lx Ly)) (iK : MemLp K 2 (activeRectMeasure T Lx Ly))
    (hw : TestsRealDivergenceFrom T Lx Ly p J K p₀) :
    HasPeriodicTimeDerivativeHminusOne T Lx Ly p p₀ := by
  obtain ⟨U,hU,eU⟩ := rectangle_real_representative hx hy J iJ
  obtain ⟨V,hV,eV⟩ := rectangle_real_representative hx hy K iK
  let F := periodicDivergenceCLM Lx Ly
  have hUV : MemLp (fun t => (U t,V t)) 2 (activeTimeMeasure T) := by
    refine (hU.norm.add hV.norm).mono' (hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable) ?_
    exact ae_of_all _ fun t => by
      change max ‖U t‖ ‖V t‖ ≤ ‖U t‖+‖V t‖
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  letI : NormedAddCommGroup (periodicSobolevHminusOne Lx Ly) :=
    inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  letI : NormedSpace ℝ (periodicSobolevHminusOne Lx Ly) :=
    inferInstanceAs (NormedSpace ℝ (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))
  have hD : MemLp (fun t => F (U t,V t)) 2 (activeTimeMeasure T) :=
    ContinuousLinearMap.comp_memLp' (𝕜 := ℝ) (𝕜' := ℝ)
      (F := periodicSobolevHminusOne Lx Ly) (σ := RingHom.id ℝ) F hUV
  refine ⟨fun t => F (U t,V t), hD,?_⟩
  intro ψ hψ hper
  let X := (continuous_memLp_rectangle Lx Ly (smooth_partialX ψ hψ).continuous).toLp (partialX ψ)
  let Y := (continuous_memLp_rectangle Lx Ly (smooth_partialY ψ hψ).continuous).toLp (partialY ψ)
  let b := smoothPeriodicSobolevTest ψ hψ hper
  have ex : (X : ℝ × ℝ → ℝ)=ᵐ[rectangleMeasure Lx Ly] partialX ψ := by
    have hc : ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹≠0 := by positivity
    change ∀ᵐ z ∂rectangleMeasure Lx Ly, _ = _
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact MemLp.coeFn_toLp _
  have ey : (Y : ℝ × ℝ → ℝ)=ᵐ[rectangleMeasure Lx Ly] partialY ψ := by
    have hc : ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹≠0 := by positivity
    change ∀ᵐ z ∂rectangleMeasure Lx Ly, _ = _
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact MemLp.coeFn_toLp _
  have he : ∀ᵐ t ∂activeTimeMeasure T, F (U t,V t) b =
      -(physicalPair Lx Ly (fun z => J (t,z)) (partialX ψ)+
        physicalPair Lx Ly (fun z => K (t,z)) (partialY ψ))/2 := by
    filter_upwards [eU,eV] with t ht ht'
    change (-(Lx*Ly)/2)*(⟪U t,X⟫_ℝ+⟪V t,Y⟫_ℝ) = _
    rw [normalized_real_L2_inner hx hy _ _ _ _ ht ex,normalized_real_L2_inner hx hy _ _ _ _ ht' ey]
    field_simp [hx.ne',hy.ne']
  obtain ⟨m,hm,hm₀,hm',hmD⟩ := hw ψ hψ hper
  refine ⟨m,hm,hm₀,hm',fun β hb => (hmD β hb).trans ?_⟩
  exact integral_congr_ae (he.mono (fun t ht => congrArg (·*β t) ht.symm))

end LSV
