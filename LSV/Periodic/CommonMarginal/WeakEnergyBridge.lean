/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Divergence
import LSV.PeriodicTestDescent
import LSV.ContinuousDensityProbability

/-! Transfer from physical periodic tests to the Hilbert-space energy equation. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace
noncomputable section
namespace LSV.CommonMarginal

def RepresentsRectangle {T Lx Ly : ℝ} (U : ℝ → RectangleState Lx Ly)
    (u : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z = (u (t,z) : ℂ)

theorem exists_rectangle_representative {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u : ℝ × (ℝ × ℝ) → ℝ) (hu : MemLp u 2 (activeRectMeasure T Lx Ly)) :
    ∃ U : ℝ → RectangleState Lx Ly, MemLp U 2 (activeTimeMeasure T) ∧ RepresentsRectangle (T := T) U u := by
  let c := ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hν : (cellMeasure Lx).prod (cellMeasure Ly) = c • rectangleMeasure Lx Ly :=
    normalized_rectangle_measure Lx Ly
  have hfinite : IsFiniteMeasure ((cellMeasure Lx).prod (cellMeasure Ly)) :=
    ⟨by rw [hν,Measure.smul_apply]; dsimp [c]; finiteness⟩
  have hl : MemLp (fun w => (u w : ℂ)) 2 ((activeTimeMeasure T).prod ((cellMeasure Lx).prod (cellMeasure Ly))) := by
    rw [hν,Measure.prod_smul_right]
    exact hu.ofReal.smul_measure (by dsimp [c]; finiteness)
  obtain ⟨U,hU,he⟩ := exists_square_integrable_sections _ _ (rectangleFourierBasis hx hy) _ hl
  refine ⟨U,hU,?_⟩
  filter_upwards [he] with t ht
  rw [← Measure.ae_ennreal_smul_measure_iff hc,hν.symm]
  exact ht

def physicalPair (Lx Ly : ℝ) (f ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z, f z * ψ z ∂rectangleMeasure Lx Ly

def TestsRealDivergence (T Lx Ly : ℝ) (u j k : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → PeriodicXY ψ Lx Ly →
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 T) ∧ m 0 = 0 ∧
      (∀ᵐ t ∂activeTimeMeasure T, m t = physicalPair Lx Ly (fun z => u (t,z)) ψ) ∧
      ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
        -(∫ t, m t * deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T) =
          ∫ t, (-(physicalPair Lx Ly (fun z => j (t,z)) (partialX ψ) +
            physicalPair Lx Ly (fun z => k (t,z)) (partialY ψ))/2)*β t ∂activeTimeMeasure T

/-- Real weak divergence tests with the original initial spatial
density. The time coefficient is the continuous moment of that density
curve. -/
def TestsRealDivergenceFrom (T Lx Ly : ℝ) (u j k : ℝ × (ℝ × ℝ) → ℝ)
    (u₀ : ℝ × ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → PeriodicXY ψ Lx Ly →
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 T) ∧ m 0=physicalPair Lx Ly u₀ ψ ∧
      (∀ᵐ t ∂activeTimeMeasure T, m t=physicalPair Lx Ly (fun z => u (t,z)) ψ) ∧
      ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
        -(∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)=
          ∫ t, (-(physicalPair Lx Ly (fun z => j (t,z)) (partialX ψ)+
            physicalPair Lx Ly (fun z => k (t,z)) (partialY ψ))/2)*β t ∂activeTimeMeasure T

private theorem pair_components {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U : RectangleState Lx Ly) (u : ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℂ) (hφ : Continuous φ)
    (hu : ∀ᵐ z ∂rectangleMeasure Lx Ly, U z = (u z : ℂ)) :
    (testPair φ U).re = (Lx⁻¹*Ly⁻¹)*physicalPair Lx Ly u (fun z => (φ z).re) ∧
    (testPair φ U).im = -(Lx⁻¹*Ly⁻¹)*physicalPair Lx Ly u (fun z => (φ z).im) := by
  let c := ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹
  have hν : (cellMeasure Lx).prod (cellMeasure Ly) = c • rectangleMeasure Lx Ly :=
    normalized_rectangle_measure Lx Ly
  have hmem : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), z ∈ Icc 0 Lx ×ˢ Icc 0 Ly :=
    hν ▸ Measure.ae_smul_measure (rectangleMeasure_ae_mem Lx Ly) c
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) hφ.continuousOn
  have hfinite : IsFiniteMeasure ((cellMeasure Lx).prod (cellMeasure Ly)) :=
    ⟨by rw [hν,Measure.smul_apply]; dsimp [c]; finiteness⟩
  have hi : Integrable (fun z => conj (φ z)*U z) ((cellMeasure Lx).prod (cellMeasure Ly)) :=
    (Lp.memLp U |>.integrable (by norm_num)).bdd_mul
      (Complex.continuous_conj.comp hφ).aestronglyMeasurable
      (hmem.mono (fun z hz => by simpa using hB z hz))
  have hs : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), U z = (u z : ℂ) :=
    (show ae ((cellMeasure Lx).prod (cellMeasure Ly)) ≤ ae (rectangleMeasure Lx Ly) by
      rw [hν]; exact Measure.ae_smul_measure_le c) hu
  have hreal : (fun z => RCLike.re (conj (φ z)*U z)) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      fun z => u z*(φ z).re := by
    filter_upwards [hs] with z hz
    simp [hz,mul_comm]
  have himag : (fun z => RCLike.im (conj (φ z)*U z)) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      fun z => -(u z*(φ z).im) := by
    filter_upwards [hs] with z hz
    simp [hz,mul_comm]
  constructor
  · rw [testPair, ← RCLike.re_eq_complex_re, ← integral_re hi, integral_congr_ae hreal,
      hν,integral_smul_measure, ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hx).le,
      ENNReal.toReal_ofReal (inv_pos.mpr hy).le]
    rfl
  · rw [testPair, ← RCLike.im_eq_complex_im, ← integral_im hi, integral_congr_ae himag,
      integral_neg,hν,integral_smul_measure, ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hx).le,
      ENNReal.toReal_ofReal (inv_pos.mpr hy).le]
    simp [physicalPair]

private theorem complex_test_components {Lx Ly : ℝ} {φ : ℝ × ℝ → ℂ} (h : IsPeriodicTest Lx Ly φ) :
    let r := fun z => (φ z).re
    let i := fun z => (φ z).im
    ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ i ∧ PeriodicXY r Lx Ly ∧ PeriodicXY i Lx Ly ∧
      (∀ z, (priceTestDerivative φ z).re = partialX r z ∧ (priceTestDerivative φ z).im = partialX i z) ∧
      ∀ z, (factorTestDerivative φ z).re = partialY r z ∧ (factorTestDerivative φ z).im = partialY i z := by
  intro r i
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp h.1
  have hi : ContDiff ℝ ∞ i := Complex.imCLM.contDiff.comp h.1
  refine ⟨hr,hi,⟨fun y x => congrArg Complex.re (h.2.1 y x),fun x y => congrArg Complex.re (h.2.2 x y)⟩,
    ⟨fun y x => congrArg Complex.im (h.2.1 y x),fun x y => congrArg Complex.im (h.2.2 x y)⟩,?_,?_⟩
  · intro z
    have d := ((h.1.comp (contDiff_id.prodMk (contDiff_const (c := z.2)))).differentiable (by simp) z.1).hasDerivAt
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1 d).unique
      (smooth_slice_derivative_x r hr z.1 z.2),
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.1 d).unique (smooth_slice_derivative_x i hi z.1 z.2)⟩
  · intro z
    have d := ((h.1.comp ((contDiff_const (c := z.1)).prodMk contDiff_id)).differentiable (by simp) z.2).hasDerivAt
    exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.2 d).unique
      (smooth_slice_derivative_y r hr z.1 z.2),
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.2 d).unique (smooth_slice_derivative_y i hi z.1 z.2)⟩

private theorem continuous_of_components (f : ℝ × ℝ → ℂ)
    (hr : Continuous (fun z => (f z).re)) (hi : Continuous (fun z => (f z).im)) : Continuous f := by
  have e : f = fun z => ((f z).re : ℂ) + ((f z).im : ℂ)*Complex.I := by
    funext z; apply Complex.ext <;> simp
  rw [e]
  exact (Complex.continuous_ofReal.comp hr).add ((Complex.continuous_ofReal.comp hi).mul continuous_const)

private theorem unrestricted_time_test {T : ℝ} (β : scalarCompactTests)
    (hβ : tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T) (m g : ℝ → ℝ) :
    (∫ t, m t * deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T) =
      (∫ t, m t * deriv (β : ℝ → ℝ) t) ∧
    (∫ t, g t * β t ∂activeTimeMeasure T) = ∫ t, g t * β t := by
  constructor
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [Function.notMem_support.mp (fun he => ht (Ioo_subset_Ioc_self (hβ (support_deriv_subset he)))),mul_zero]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [Function.notMem_support.mp (fun he => ht (Ioo_subset_Ioc_self (hβ (subset_tsupport _ he)))),mul_zero]

theorem real_divergence_to_rectangle_from {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U J K : ℝ → RectangleState Lx Ly) (u j k : ℝ × (ℝ × ℝ) → ℝ)
    (U₀ : RectangleState Lx Ly) (u₀ : ℝ × ℝ → ℝ)
    (htrace : ∀ᵐ z ∂rectangleMeasure Lx Ly, U₀ z=(u₀ z:ℂ))
    (hU : RepresentsRectangle (T := T) U u) (hJ : RepresentsRectangle (T := T) J j)
    (hK : RepresentsRectangle (T := T) K k) (hEq : TestsRealDivergenceFrom T Lx Ly u j k u₀)
    (hj : Integrable j (activeRectMeasure T Lx Ly)) (hk : Integrable k (activeRectMeasure T Lx Ly)) :
    HasTraceDivergence T U J K U₀ := by
  intro φ hφ
  let c := Lx⁻¹*Ly⁻¹
  let r := fun z => (φ z).re
  let i := fun z => (φ z).im
  obtain ⟨hr,hi,hpr,hpi,hx',hy'⟩ := complex_test_components hφ
  let D := fun ψ t => -(physicalPair Lx Ly (fun z => j (t,z)) (partialX ψ) +
                       physicalPair Lx Ly (fun z => k (t,z)) (partialY ψ))/2
  obtain ⟨mr,hcr,h0r,her,eR⟩ := hEq r hr hpr
  obtain ⟨mi,hci,h0i,hei,eI⟩ := hEq i hi hpi
  let m := fun t => (c*mr t : ℝ) - (c*mi t : ℝ)*Complex.I
  refine ⟨m,?_,?_,?_,?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hcr)).sub
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hci)).mul continuousOn_const)
  · have h := pair_components hx hy U₀ u₀ φ hφ.1.continuous htrace
    apply Complex.ext
    · simpa [m,h0r] using h.1.symm
    · simpa [m,h0i] using h.2.symm
  · filter_upwards [hU,her,hei] with t hU her hei
    have h := pair_components hx hy (U t) _ φ hφ.1.continuous hU
    apply Complex.ext
    · simpa [m,her] using h.1
    · simpa [m,hei] using h.2
  intro A β hβ
  let W := fun t => -(testPair (priceTestDerivative φ) (J t) + testPair (factorTestDerivative φ) (K t))/2
  have cx : Continuous (priceTestDerivative φ) := continuous_of_components _
    (by simpa only [funext fun z => (hx' z).1] using (smooth_partialX r hr).continuous)
    (by simpa only [funext fun z => (hx' z).2] using (smooth_partialX i hi).continuous)
  have cy : Continuous (factorTestDerivative φ) := continuous_of_components _
    (by simpa only [funext fun z => (hy' z).1] using (smooth_partialY r hr).continuous)
    (by simpa only [funext fun z => (hy' z).2] using (smooth_partialY i hi).continuous)
  let μ := activeTimeMeasure T
  have he : ∀ᵐ t ∂μ, (W t).re = c*D r t ∧ (W t).im = -c*D i t := by
    filter_upwards [hJ,hK] with t hJ hK
    have px := pair_components hx hy (J t) _ (priceTestDerivative φ) cx hJ
    have py := pair_components hx hy (K t) _ (factorTestDerivative φ) cy hK
    simp only [funext fun z => (hx' z).1,funext fun z => (hx' z).2] at px
    simp only [funext fun z => (hy' z).1,funext fun z => (hy' z).2] at py
    simp only [W,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.neg_re,Complex.neg_im,
      Complex.add_re,Complex.add_im,px.1,px.2,py.1,py.2,D,c]
    constructor <;> ring
  have mapA (z : ℂ) : A z = A 1*z.re + A Complex.I*z.im := by
    calc
      A z = A (z.re • (1 : ℂ) + z.im • Complex.I) := by congr 1; apply Complex.ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul]; simp [smul_eq_mul,mul_comm]
  rw [← (unrestricted_time_test β hβ (fun t => A (m t)) (fun t => A (W t))).1,
      ← (unrestricted_time_test β hβ (fun t => A (m t)) (fun t => A (W t))).2]
  change -(∫ t, A (m t) * deriv (β : ℝ → ℝ) t ∂μ) = ∫ t, A (W t)*β t ∂μ
  have hα : ∀ᵐ t ∂μ, A (W t)*β t = (A 1*c)*(D r t*β t) - (A Complex.I*c)*(D i t*β t) := by
    filter_upwards [he] with t ht
    rw [mapA,ht.1,ht.2]
    ring
  rw [integral_congr_ae hα]
  have ic (z : ℝ → ℝ) (hz : ContinuousOn z (Icc 0 T)) :
      Integrable (fun t => z t * deriv (β : ℝ → ℝ) t) μ :=
    ((hz.mul (β.property.1.continuous_deriv (by simp)).continuousOn).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have idg (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      Integrable (fun t => D ψ t * β t) μ := by
    have j' := periodicTimeTest_product_integrable _ _ _ j hj _
      ((smooth_partialX ψ hψ).continuous.comp continuous_snd)
    have k' := periodicTimeTest_product_integrable _ _ _ k hk _
      ((smooth_partialY ψ hψ).continuous.comp continuous_snd)
    have h := (j'.integral_prod_left.add k'.integral_prod_left).neg.div_const 2
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) β.property.1.continuous.continuousOn
    exact h.mul_bdd β.property.1.continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => hB t ⟨ht.1.le,ht.2⟩))
  have hm (t : ℝ) : A (m t)*deriv (β : ℝ → ℝ) t =
      (A 1*c)*(mr t*deriv (β : ℝ → ℝ) t)-(A Complex.I*c)*(mi t*deriv (β : ℝ → ℝ) t) := by
    rw [mapA]
    simp [m]
    ring
  simp_rw [hm]
  rw [integral_sub ((ic mr hcr).const_mul _) ((ic mi hci).const_mul _),
    integral_sub ((idg r hr).const_mul _) ((idg i hi).const_mul _)]
  simp_rw [integral_const_mul]
  have er := eR β hβ
  have ei := eI β hβ
  change _ = (∫ t, D r t * β t ∂μ) at er
  change _ = (∫ t, D i t * β t ∂μ) at ei
  rw [← er,← ei]
  ring

theorem torus_density_moment {Lx Ly : ℝ} (p : ℝ × ℝ → ℝ)
    (hp : AEMeasurable p (rectangleMeasure Lx Ly)) (hn : ∀ᵐ z ∂rectangleMeasure Lx Ly, 0 ≤ p z)
    (μ : Measure (UnitAddTorus (Fin 2)))
    (hμ : μ = ((rectangleMeasure Lx Ly).withDensity
      (fun z => ENNReal.ofReal (p z))).map (normalizedTorusPoint Lx Ly))
    (ψ : ℝ × ℝ → ℝ) (f : C(UnitAddTorus (Fin 2),ℝ))
    (hf : ∀ z, f (normalizedTorusPoint Lx Ly z) = ψ z) :
    (∫ z, f z ∂μ) = physicalPair Lx Ly p ψ := by
  rw [hμ,integral_map_of_stronglyMeasurable (normalizedTorusPoint_continuous Lx Ly).measurable
    f.continuous.stronglyMeasurable,integral_withDensity_ofReal _ p hp hn]
  simp only [physicalPair,hf]

/-- Transfer the same real tests in the zero-trace case. -/
theorem real_divergence_to_rectangle {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U J K : ℝ → RectangleState Lx Ly) (u j k : ℝ × (ℝ × ℝ) → ℝ)
    (hU : RepresentsRectangle (T := T) U u) (hJ : RepresentsRectangle (T := T) J j)
    (hK : RepresentsRectangle (T := T) K k) (hEq : TestsRealDivergence T Lx Ly u j k)
    (hj : Integrable j (activeRectMeasure T Lx Ly)) (hk : Integrable k (activeRectMeasure T Lx Ly)) :
    HasZeroTraceDivergence T U J K := by
  have hz : ∀ᵐ z ∂rectangleMeasure Lx Ly, (0 : RectangleState Lx Ly) z=(0:ℂ) := by
    have hc : ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹ ≠ 0 := by positivity
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact Lp.coeFn_zero ℂ 2 _
  have hh : TestsRealDivergenceFrom T Lx Ly u j k 0 := by
    intro ψ hψ hper
    obtain ⟨m,hm,h₀,he,h⟩ := hEq ψ hψ hper
    exact ⟨m,hm,by simpa [physicalPair] using h₀,he,h⟩
  have ht := real_divergence_to_rectangle_from hx hy U J K u j k 0 0 hz hU hJ hK hh hj hk
  intro φ hφ
  obtain ⟨z,hz,h₀,he,h⟩ := ht φ hφ
  refine ⟨z,hz,?_,he,h⟩
  rw [h₀]
  unfold testPair
  calc
    _ = ∫ _ : ℝ × ℝ, (0:ℂ) ∂(cellMeasure Lx).prod (cellMeasure Ly) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 ((cellMeasure Lx).prod (cellMeasure Ly))] with x hx
      rw [hx,Pi.zero_apply,mul_zero]
    _ = 0 := integral_zero _ _

/-- Passing the periodic weak spatial tests to the Hilbert-space representatives. -/
theorem sliced_gradients_to_rectangle {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U X Y : ℝ → RectangleState Lx Ly) (u x y : ℝ × (ℝ × ℝ) → ℝ)
    (hU : RepresentsRectangle (T := T) U u) (hX : RepresentsRectangle (T := T) X x)
    (hY : RepresentsRectangle (T := T) Y y)
    (sliceX : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ y ∂volume.restrict (Icc 0 Ly),
      HasPeriodicIntervalWeakDerivative Lx (fun z => u (t,(z,y))) (fun z => x (t,(z,y))))
    (sliceY : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ x ∂volume.restrict (Icc 0 Lx),
      HasPeriodicIntervalWeakDerivative Ly (fun z => u (t,(x,z))) (fun z => y (t,(x,z))))
    (hu : Integrable u (activeRectMeasure T Lx Ly))
    (ix : Integrable x (activeRectMeasure T Lx Ly)) (iy : Integrable y (activeRectMeasure T Lx Ly)) :
    ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (U t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (U t) := by
  intro φ hφ
  obtain ⟨hr,hi,hpr,hpi,hxx,hyy⟩ := complex_test_components hφ
  have cx : Continuous (priceTestDerivative φ) := continuous_of_components _
    (by simpa only [funext fun z => (hxx z).1] using (smooth_partialX _ hr).continuous)
    (by simpa only [funext fun z => (hxx z).2] using (smooth_partialX _ hi).continuous)
  have cy : Continuous (factorTestDerivative φ) := continuous_of_components _
    (by simpa only [funext fun z => (hyy z).1] using (smooth_partialY _ hr).continuous)
    (by simpa only [funext fun z => (hyy z).2] using (smooth_partialY _ hi).continuous)
  filter_upwards [hU,hX,hY,sliceX,sliceY,hu.prod_right_ae,ix.prod_right_ae,iy.prod_right_ae]
    with t tu tx ty sx sy iu ix iy
  have bound (w ψ : ℝ × ℝ → ℝ) (hw : Integrable w (rectangleMeasure Lx Ly)) (hψ : Continuous ψ) :
      Integrable (fun z => w z*ψ z) (rectangleMeasure Lx Ly) := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 Lx ×ˢ Icc 0 Ly) hψ.continuousOn
    exact hw.mul_bdd hψ.aestronglyMeasurable ((rectangleMeasure_ae_mem Lx Ly).mono hB)
  have gx (ψ : ℝ × ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (hp : PeriodicXY ψ Lx Ly) :
      physicalPair Lx Ly (fun z => x (t,z)) ψ = -physicalPair Lx Ly (fun z => u (t,z)) (partialX ψ) := by
    unfold physicalPair
    rw [rectangleMeasure,integral_prod_symm _ (bound _ _ ix hs.continuous),
      integral_prod_symm _ (bound _ _ iu (smooth_partialX _ hs).continuous),← integral_neg]
    apply integral_congr_ae
    filter_upwards [sx] with y hh
    have eq := hh.2.2 (fun x => ψ (x,y)) (hs.comp (contDiff_id.prodMk contDiff_const))
      (by simpa using hp.1 y 0)
    simpa only [fun x => (smooth_slice_derivative_x _ hs x y).deriv] using eq
  have gy (ψ : ℝ × ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (hp : PeriodicXY ψ Lx Ly) :
      physicalPair Lx Ly (fun z => y (t,z)) ψ = -physicalPair Lx Ly (fun z => u (t,z)) (partialY ψ) := by
    unfold physicalPair
    rw [rectangleMeasure,integral_prod _ (bound _ _ iy hs.continuous),
      integral_prod _ (bound _ _ iu (smooth_partialY _ hs).continuous),← integral_neg]
    apply integral_congr_ae
    filter_upwards [sy] with x hh
    have eq := hh.2.2 (fun y => ψ (x,y)) (hs.comp (contDiff_const.prodMk contDiff_id))
      (by simpa using hp.2 x 0)
    simpa only [fun y => (smooth_slice_derivative_y _ hs x y).deriv] using eq
  have rx := pair_components hx hy (X t) _ φ hφ.1.continuous tx
  have ry := pair_components hx hy (Y t) _ φ hφ.1.continuous ty
  have dx := pair_components hx hy (U t) _ (priceTestDerivative φ) cx tu
  have dy := pair_components hx hy (U t) _ (factorTestDerivative φ) cy tu
  simp only [funext fun z => (hxx z).1,funext fun z => (hxx z).2] at dx
  simp only [funext fun z => (hyy z).1,funext fun z => (hyy z).2] at dy
  constructor <;> apply Complex.ext
  · rw [Complex.neg_re,rx.1,dx.1,gx _ hr hpr,mul_neg]
  · rw [Complex.neg_im,rx.2,dx.2,gx _ hi hpi,mul_neg,neg_mul]
  · rw [Complex.neg_re,ry.1,dy.1,gy _ hr hpr,mul_neg]
  · rw [Complex.neg_im,ry.2,dy.2,gy _ hi hpi,mul_neg,neg_mul]

theorem real_gradients_to_rectangle {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (U X Y : ℝ → RectangleState Lx Ly) (u x y : ℝ × (ℝ × ℝ) → ℝ)
    (hU : RepresentsRectangle (T := T) U u) (hX : RepresentsRectangle (T := T) X x)
    (hY : RepresentsRectangle (T := T) Y y)
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u x (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly u y (0,1)) :
    ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (U t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (U t) := by
  exact sliced_gradients_to_rectangle hx hy U X Y u x y hU hX hY
    (Measure.ae_ae_of_ae_prod (periodic_price_full_weak_fibres T Lx Ly hx hy u x hwx))
    (Measure.ae_ae_of_ae_prod (periodic_factor_full_weak_fibres T Lx Ly hx hy u y hwy))
    hwx.1 hwx.2.1 hwy.2.1

theorem rectangle_real_inner {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (X Y : RectangleState Lx Ly) (x y : ℝ × ℝ → ℝ)
    (hX : ∀ᵐ z ∂rectangleMeasure Lx Ly, X z = (x z : ℂ))
    (hY : ∀ᵐ z ∂rectangleMeasure Lx Ly, Y z = (y z : ℂ)) :
    Integrable (fun z => x z*y z) (rectangleMeasure Lx Ly) ∧
      (⟪X,Y⟫_ℂ).re = (Lx⁻¹*Ly⁻¹)*∫ z, x z*y z ∂rectangleMeasure Lx Ly := by
  let c := ENNReal.ofReal Lx⁻¹ * ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hν : (cellMeasure Lx).prod (cellMeasure Ly) = c • rectangleMeasure Lx Ly :=
    normalized_rectangle_measure Lx Ly
  have hi := L2.integrable_inner (𝕜 := ℂ) X Y
  have he : (fun z => RCLike.re ⟪X z,Y z⟫_ℂ) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)] (fun z => x z*y z) := by
    have hh : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), X z = (x z : ℂ) ∧ Y z = (y z : ℂ) :=
      (show ae ((cellMeasure Lx).prod (cellMeasure Ly)) ≤ ae (rectangleMeasure Lx Ly) by
        rw [hν]; exact Measure.ae_smul_measure_le c) (hX.and hY)
    filter_upwards [hh] with z h
    simp [h.1,h.2,mul_comm]
  have hip := hi.re.congr he
  rw [hν] at hip
  refine ⟨(integrable_smul_measure hc (by dsimp [c]; finiteness)).mp hip,?_⟩
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re hi,integral_congr_ae he,hν,
    integral_smul_measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hx).le,
    ENNReal.toReal_ofReal (inv_pos.mpr hy).le,smul_eq_mul]

end LSV.CommonMarginal
