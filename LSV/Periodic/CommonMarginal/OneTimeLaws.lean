/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.TorusBorelCoordinates
import LSV.PeriodicSpaceTimeTests
import LSV.StrongExistence.Proposition157FourierEnergy

/-! Fourier coordinates on the physical price-factor rectangle. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace LSV.CommonMarginal

/-- Each marginal of the auxiliary probability measure is normalized by its
period. Multiplying back by the area recovers rectangular Lebesgue measure. -/
def cellMeasure (L : ℝ) : Measure ℝ := ENNReal.ofReal L⁻¹ • volume.restrict (Icc 0 L)

private theorem normalize_axis {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (fun x : ℝ => ((x/L : ℝ) : UnitAddCircle)) (cellMeasure L)
      (AddCircle.haarAddCircle (T := 1)) := by
  let f := fun x : ℝ => L⁻¹*x
  have hf : Measurable f := measurable_const.mul measurable_id
  have hpre : f ⁻¹' Icc 0 1 = Icc 0 L := by
    ext x
    change 0 ≤ L⁻¹*x ∧ L⁻¹*x ≤ 1 ↔ 0 ≤ x ∧ x ≤ L
    rw [mul_comm,← div_eq_mul_inv, le_div_iff₀ hL, div_le_iff₀ hL,zero_mul,one_mul]
  have hscale : MeasurePreserving f (cellMeasure L) (volume.restrict (Icc 0 1)) := by
    refine ⟨hf, ?_⟩
    rw [cellMeasure,Measure.map_smul _ hf.aemeasurable,← hpre,← Measure.restrict_map hf measurableSet_Icc]
    dsimp only [f]
    rw [Real.map_volume_mul_left (inv_ne_zero hL.ne'),inv_inv,abs_of_pos hL,Measure.restrict_smul,
      smul_smul,← ENNReal.ofReal_mul (inv_pos.mpr hL).le,inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one,one_smul]
  have hquot : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Icc 0 1))
      (AddCircle.haarAddCircle (T := 1)) := by
    have hh := UnitAddCircle.measurePreserving_mk (0 : ℝ)
    rw [zero_add,restrict_Ioc_eq_restrict_Icc,AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one,one_smul] at hh
    exact hh
  simpa only [Function.comp_def, f, div_eq_mul_inv, mul_comm] using hquot.comp hscale

abbrev unitTorusVolume := Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

theorem normalize_rectangle {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) :
    MeasurePreserving (normalizedTorusPoint Lx Ly) ((cellMeasure Lx).prod (cellMeasure Ly))
      unitTorusVolume := by
  let (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure, Measure.smul_apply]; finiteness⟩
  have hh := (measurePreserving_finTwoArrow (AddCircle.haarAddCircle (T := 1))).symm
    MeasurableEquiv.finTwoArrow
  exact hh.comp ((normalize_axis hx).prod (normalize_axis hy))

theorem normalized_rectangle_measure (Lx Ly : ℝ) :
    (cellMeasure Lx).prod (cellMeasure Ly) =
      (ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹) • rectangleMeasure Lx Ly := by
  simp only [cellMeasure,rectangleMeasure,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul, mul_comm]


abbrev RectangleState (Lx Ly : ℝ) := Lp ℂ 2 ((cellMeasure Lx).prod (cellMeasure Ly))
abbrev TorusState := Lp ℂ 2 unitTorusVolume

private theorem representative_inverse {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) :
    torusRectangleRepresentative Lx Ly ∘ normalizedTorusPoint Lx Ly =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)] id := by
  rw [normalized_rectangle_measure]
  exact Measure.ae_smul_measure (torusRectangleRepresentative_inverse_ae Lx Ly hx hy) _

/-- All L² functions on the rectangle are covered by the Fourier isometry,
including densities defined only almost everywhere. -/
def rectangleIsometry {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) :
    TorusState ≃ₗᵢ[ℂ] RectangleState Lx Ly := by
  let f := normalizedTorusPoint Lx Ly
  let r := torusRectangleRepresentative Lx Ly
  have hf := normalize_rectangle hx hy
  have hr := torusRectangleRepresentative_measurable Lx Ly
  have hinv := representative_inverse hx hy
  have hm : MeasurePreserving r unitTorusVolume ((cellMeasure Lx).prod (cellMeasure Ly)) := by
    refine ⟨hr, ?_⟩
    rw [← hf.map_eq,Measure.map_map hr hf.measurable,Measure.map_congr hinv,Measure.map_id]
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ f hf) ?_
  intro z
  refine ⟨Lp.compMeasurePreserving r hm z, Lp.ext ?_⟩
  have he := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving r hm z) hf
  have he' := hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving z hm)
  filter_upwards [he, he', hinv] with x hx hx' h
  exact hx.trans (hx'.trans (congrArg (fun w => z w) h))

def rectangleFourierBasis {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) :
    HilbertBasis (Fin 2 → ℤ) ℂ (RectangleState Lx Ly) :=
  HilbertBasis.ofRepr ((rectangleIsometry hx hy).symm.trans UnitAddTorus.mFourierBasis.repr)

/-- The normalized Fourier coefficients appearing in the energy theorem
are exactly the integrals of the physical density against the characters. -/
theorem rectangle_fourier_coefficient {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (n : Fin 2 → ℤ) (z : RectangleState Lx Ly) :
    ⟪rectangleFourierBasis hx hy n,z⟫_ℂ =
      ∫ w, conj (UnitAddTorus.mFourier n (normalizedTorusPoint Lx Ly w)) * z w
        ∂(cellMeasure Lx).prod (cellMeasure Ly) := by
  have hb : rectangleFourierBasis hx hy n =
      rectangleIsometry hx hy (UnitAddTorus.mFourierBasis n) := by classical rfl
  rw [hb,L2.inner_def]
  apply integral_congr_ae
  have h := Lp.coeFn_compMeasurePreserving (UnitAddTorus.mFourierBasis n) (normalize_rectangle hx hy)
  have he := (normalize_rectangle hx hy).quasiMeasurePreserving.ae (UnitAddTorus.coeFn_mFourierLp 2 n)
  filter_upwards [h,he] with w hw hw'
  rw [RCLike.inner_apply']
  congr 2
  exact hw.trans (by simpa only [UnitAddTorus.coe_mFourierBasis,Function.comp_apply] using hw')


/-- Bochner L² sections of a joint L² function. A countable Hilbert basis makes
the choice of sections strongly measurable, even when the data are only a.e. measurable. -/
theorem exists_square_integrable_sections {S Z ι : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    [Countable ι] (μ : Measure S) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (f : S × Z → ℂ) (hf : MemLp f 2 (μ.prod ν)) :
    ∃ U : S → Lp ℂ 2 ν, MemLp U 2 μ ∧ ∀ᵐ s ∂μ, (U s : Z → ℂ) =ᵐ[ν] (fun z => f (s,z)) := by
  classical
  let U := fun s => if h : MemLp (fun z => f (s,z)) 2 ν then h.toLp _ else 0
  have hi := hf.integrable_norm_pow (by norm_num)
  have he : ∀ᵐ s ∂μ, (U s : Z → ℂ) =ᵐ[ν] (fun z => f (s,z)) := by
    filter_upwards [hi.prod_right_ae,hf.aestronglyMeasurable.prodMk_left] with s h hm
    have hh := (memLp_two_iff_integrable_sq_norm hm).mpr h
    simpa only [U,dite_eq_left hh] using hh.coeFn_toLp
  have hc (i : ι) : AEStronglyMeasurable (fun s => b.repr (U s) i) μ := by
    let V := fun w : S × Z => ⟪(b i) w.2, f w⟫_ℂ
    have hV : AEStronglyMeasurable V (μ.prod ν) :=
      (Lp.aestronglyMeasurable (b i)).comp_snd.inner hf.aestronglyMeasurable
    apply hV.integral_prod_right'.congr
    filter_upwards [he] with s hs
    rw [b.repr_apply_apply,L2.inner_def]
    exact integral_congr_ae (hs.symm.mono (fun z hz => congrArg (fun w => ⟪(b i) z,w⟫_ℂ) hz))
  have hm : AEStronglyMeasurable U μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun I s => ∑ i ∈ I, b.repr (U s) i • b i)
    · intro I
      exact I.aestronglyMeasurable_fun_sum (fun i _ =>
        (hc i).smul (aestronglyMeasurable_const (b := b i)))
    · exact ae_of_all _ (fun s => b.hasSum_repr (U s))
  refine ⟨U, (memLp_two_iff_integrable_sq_norm hm).mpr (hi.integral_prod_left.congr ?_), he⟩
  filter_upwards [he] with s hs
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner (𝕜 := ℂ) (U s) (U s))]
  apply integral_congr_ae
  filter_upwards [hs] with z hz
  change ‖f (s,z)‖^2 = RCLike.re ⟪(U s) z,(U s) z⟫_ℂ
  rw [hz,norm_sq_eq_re_inner (𝕜 := ℂ)]


/-- Equality of occupation densities implies equality of the one-time laws at
every time of the closed interval, for the actual pushforward to the torus. -/
theorem one_time_laws_of_density_equality {T Lx Ly : ℝ} (hT : 0 < T)
    (p₁ p₂ : ℝ × (ℝ × ℝ) → ℝ) (μ₁ μ₂ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (h₁ : ContinuousOn μ₁ (Icc 0 T)) (h₂ : ContinuousOn μ₂ (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (μ₁ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁ (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (μ₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂ (t,z)))).map (normalizedTorusPoint Lx Ly))
    (he : p₁ =ᵐ[activeRectMeasure T Lx Ly] p₂) :
    EqOn μ₁ μ₂ (Icc 0 T) := by
  apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ h₁ h₂
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hμ,Measure.ae_ae_of_ae_prod he] with t ht he
  apply ProbabilityMeasure.toMeasure_injective
  rw [ht.1,ht.2,withDensity_congr_ae (he.mono (fun z hz => congrArg ENNReal.ofReal hz))]

/-- Return a zero rectangle L² difference to the original physical densities
and to both narrow curves, including the endpoints of the time interval. -/
theorem density_and_law_equality_of_zero_difference {T Lx Ly : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (p₁ p₂ : ℝ × (ℝ × ℝ) → ℝ)
    (hp₁ : AEStronglyMeasurable p₁ (activeRectMeasure T Lx Ly))
    (hp₂ : AEStronglyMeasurable p₂ (activeRectMeasure T Lx Ly))
    (μ₁ μ₂ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (h₁ : ContinuousOn μ₁ (Icc 0 T)) (h₂ : ContinuousOn μ₂ (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (μ₁ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁ (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (μ₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂ (t,z)))).map (normalizedTorusPoint Lx Ly))
    (U : ℝ → RectangleState Lx Ly) (hz : ∀ᵐ t ∂activeTimeMeasure T, U t = 0)
    (hU : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly),
      U t z = ((p₁ (t,z)-p₂ (t,z) : ℝ) : ℂ)) :
    p₁ =ᵐ[activeRectMeasure T Lx Ly] p₂ ∧ EqOn μ₁ μ₂ (Icc 0 T) := by
  let c := ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hs : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, p₁ (t,z) = p₂ (t,z) := by
    filter_upwards [hz,hU] with t hz hU
    rw [hz] at hU
    have hh := hU.and (Lp.coeFn_zero ℂ 2 ((cellMeasure Lx).prod (cellMeasure Ly)))
    have hh' : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), p₁ (t,z) = p₂ (t,z) :=
      hh.mono (fun _ h => sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (h.1.symm.trans h.2)))
    rwa [normalized_rectangle_measure,Measure.ae_ennreal_smul_measure_iff hc] at hh'
  have he : p₁ =ᵐ[activeRectMeasure T Lx Ly] p₂ := by
    have hf := hp₁.ae_eq_mk
    have hg := hp₂.ae_eq_mk
    apply hf.trans (Filter.EventuallyEq.trans _ hg.symm)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      hp₁.stronglyMeasurable_mk.measurable hp₂.stronglyMeasurable_mk.measurable)).2
    filter_upwards [hs,Measure.ae_ae_of_ae_prod hf,Measure.ae_ae_of_ae_prod hg] with t hs hf hg
    filter_upwards [hs,hf,hg] with z hs hf hg
    exact hf.symm.trans (hs.trans hg)
  exact ⟨he,one_time_laws_of_density_equality hT p₁ p₂ μ₁ μ₂ h₁ h₂ hμ he⟩

end LSV.CommonMarginal
