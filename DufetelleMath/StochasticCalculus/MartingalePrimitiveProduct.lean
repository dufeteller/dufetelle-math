import DufetelleMath.Probability.MartingalePastIncrement
import DufetelleMath.Probability.ProgressiveTimeIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! Martingale identities for the product with a Lebesgue time primitive. -/

open MeasureTheory ProbabilityTheory Set Filter
open DufetelleMath.Probability
open scoped Topology

namespace DufetelleMath.StochasticCalculus

noncomputable section

/-- A bounded progressive multiplier preserves integrability for the product of time and law. -/
theorem progressive_integrable_mul_bounded_process
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (M : Icc a b → Ω → ℝ) (hMp : IsStronglyProgressive ℱ M) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ)) :
    Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2 *
      progressiveRealExtension hab M w.1 w.2) ((volume.restrict (Ioc a b)).prod μ) := by
  apply hi.mul_bdd (progressiveRealExtension_measurable hab ℱ M hMp).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with w hw
  exact hw _

/-- A continuous bounded martingale preserves integrability for the product of time and law. -/
theorem progressive_integrable_mul_bounded_martingale
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (M : Icc a b → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ u, Continuous (M · u)) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ)) :
    Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2 *
      progressiveRealExtension hab M w.1 w.2) ((volume.restrict (Ioc a b)).prod μ) := by
  exact progressive_integrable_mul_bounded_process hab μ ℱ M
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) K hb U hi

/-- The correction in integration by parts of a process with a Lebesgue time primitive. -/
def martingalePrimitiveProduct {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (M U : Icc a b → Ω → ℝ) (t : Icc a b) (u : Ω) : ℝ :=
  (∫ s in Ioc a t.1, progressiveRealExtension hab U s u) * M t u -
    ∫ s in Ioc a t.1, progressiveRealExtension hab U s u * progressiveRealExtension hab M s u

/-- Fubini's identity for the correction restricted to an event. -/
theorem martingalePrimitiveProduct_integrable_setIntegral_of_progressive
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (M : Icc a b → Ω → ℝ) (hMp : IsStronglyProgressive ℱ M) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (t : Icc a b) (E : Set Ω) :
    Integrable (martingalePrimitiveProduct hab M U t) μ ∧
    (∫ u in E, martingalePrimitiveProduct hab M U t u ∂μ) =
      ∫ r in Ioc a t.1, ∫ u in E, progressiveRealExtension hab U r u *
        (M t u - progressiveRealExtension hab M r u) ∂μ := by
  let ν := volume.restrict (Ioc a t.1)
  let F := fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2
  let W := fun w : ℝ × Ω => progressiveRealExtension hab M w.1 w.2
  have hle : ν ≤ volume.restrict (Ioc a b) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.2.2) le_rfl
  have hFi : Integrable F (ν.prod μ) := hi.mono_measure (Measure.prod_mono hle le_rfl)
  have hFWi : Integrable (fun w => F w * W w) (ν.prod μ) :=
    (progressive_integrable_mul_bounded_process hab μ ℱ M hMp K hb U hi).mono_measure
      (Measure.prod_mono hle le_rfl)
  have hFti : Integrable (fun w : ℝ × Ω => F w * M t w.2) (ν.prod μ) :=
    hFi.mul_bdd (((hMp.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.comp_measurable measurable_snd)
      ((Measure.quasiMeasurePreserving_snd.ae hb).mono (fun w hw => hw t))
  have hAi : Integrable (fun u => (∫ r, F (r, u) ∂ν) * M t u) μ :=
    hFi.integral_prod_right.mul_bdd ((hMp.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (hb.mono (fun u hu => hu t))
  have hNi : Integrable (martingalePrimitiveProduct hab M U t) μ := hAi.sub hFWi.integral_prod_right
  let G := fun w : ℝ × Ω => F w * (M t w.2 - W w)
  have hGi : Integrable G (ν.prod μ) := by
    apply (hFti.sub hFWi).congr
    exact ae_of_all _ (fun w => by dsimp [G]; ring)
  have he : martingalePrimitiveProduct hab M U t =ᵐ[μ] (fun u => ∫ r, G (r, u) ∂ν) := by
    filter_upwards [hFi.prod_left_ae, hFWi.prod_left_ae] with u hu hwu
    change (∫ r, F (r, u) ∂ν) * M t u - (∫ r, F (r, u) * W (r, u) ∂ν) = _
    rw [← integral_mul_const, ← integral_sub (hu.mul_const (M t u)) hwu]
    apply integral_congr_ae
    exact ae_of_all _ (fun r => by dsimp [G]; ring)
  refine ⟨hNi, ?_⟩
  calc
    _ = ∫ u in E, ∫ r, G (r, u) ∂ν ∂μ := integral_congr_ae (ae_restrict_of_ae he)
    _ = ∫ r, ∫ u in E, G (r, u) ∂μ ∂ν :=
      (integral_prod_symm G (hGi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm.trans
        (integral_prod G (hGi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)))

/-- Fubini's identity for the correction when the driver is a continuous bounded martingale. -/
theorem martingalePrimitiveProduct_integrable_setIntegral
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (M : Icc a b → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ u, Continuous (M · u)) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (t : Icc a b) (E : Set Ω) :
    Integrable (martingalePrimitiveProduct hab M U t) μ ∧
    (∫ u in E, martingalePrimitiveProduct hab M U t u ∂μ) =
      ∫ r in Ioc a t.1, ∫ u in E, progressiveRealExtension hab U r u *
        (M t u - progressiveRealExtension hab M r u) ∂μ := by
  exact martingalePrimitiveProduct_integrable_setIntegral_of_progressive hab μ ℱ M
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) K hb U hi t E

/-- The correction is a martingale for a strongly progressive bounded martingale driver. -/
theorem martingalePrimitiveProduct_martingale_of_progressive
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    [SigmaFiniteFiltration μ ℱ] (M : Icc a b → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hMp : IsStronglyProgressive ℱ M) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ)) :
    Martingale (martingalePrimitiveProduct hab M U) ℱ μ := by
  let ν := volume.restrict (Ioc a b)
  let F := fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2
  let W := fun w : ℝ × Ω => progressiveRealExtension hab M w.1 w.2
  have hA := progressivePrimitive_adapted hab ℱ U hU
  have hB := progressivePrimitive_adapted hab ℱ (fun t u => U t u * M t u) (hU.mul hMp)
  have hNa : StronglyAdapted ℱ (martingalePrimitiveProduct hab M U) :=
    fun t => ((hA t).mul (hM.stronglyAdapted t)).sub (hB t)
  have hNi (t : Icc a b) :=
    (martingalePrimitiveProduct_integrable_setIntegral_of_progressive hab μ ℱ M hMp K hb U hi t univ).1
  have hWm : Measurable W := progressiveRealExtension_measurable hab ℱ M hMp
  have hG (v : Icc a b) : Integrable (fun w : ℝ × Ω => F w * (M v w.2 - W w)) (ν.prod μ) := by
    apply hi.mul_bdd
      ((((hM.stronglyAdapted v).mono (ℱ.le v)).measurable.comp measurable_snd).sub hWm).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with w hw
    exact (norm_sub_le _ _).trans (add_le_add (hw v) (hw _))
  refine ⟨hNa, ?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hNi t)
    (fun _ _ _ => (hNi s).integrableOn) _ (hNa s).aestronglyMeasurable
  intro E hE _
  let f := fun (v : Icc a b) r => ∫ u in E, F (r, u) * (M v u - W (r, u)) ∂μ
  have hfi (v : Icc a b) : Integrable (f v) ν := by
    exact ((hG v).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have hpast : (∫ r in Ioc a s.1, f t r) = (∫ r in Ioc a s.1, f s r) := by
    apply integral_congr_ae
    have hle : volume.restrict (Ioc a s.1) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl s.2.2) (le_refl volume)
    filter_upwards [hi.prod_right_ae.filter_mono (ae_mono hle), ae_restrict_mem measurableSet_Ioc] with r hir hr
    let v := projIcc a b hab r
    have hv : v.1 = r := congrArg Subtype.val (projIcc_of_mem hab ⟨hr.1.le, hr.2.trans s.2.2⟩)
    have hvs : v ≤ s := by change v.1 ≤ s.1; rw [hv]; exact hr.2
    have hvmeas := (hU.stronglyAdapted v).mono (ℱ.mono hvs)
    have hz := martingale_integrable_past_setIncrement_zero hM hst hE hvmeas hir
      (hb.mono fun u hu => (norm_sub_le _ _).trans (add_le_add (hu t) (hu s)))
    have hgv (j : Icc a b) : Integrable (fun u => U v u * (M j u - M v u)) μ :=
      hir.mul_bdd (((hM.stronglyAdapted j).mono (ℱ.le j)).sub
        ((hM.stronglyAdapted v).mono (ℱ.le v))).aestronglyMeasurable
        (hb.mono (fun u hu => (norm_sub_le _ _).trans (add_le_add (hu j) (hu v))))
    have heq : f t r - f s r = (∫ u in E, U v u * (M t u - M s u) ∂μ) := by
      dsimp only [f, F, W, progressiveRealExtension]
      rw [← integral_sub (hgv t).integrableOn (hgv s).integrableOn]
      apply integral_congr_ae
      exact ae_of_all _ (fun u => by dsimp [v]; ring)
    exact sub_eq_zero.mp (heq.trans hz)
  have hfuture : (∫ r in Ioc s.1 t.1, f t r) = 0 := by
    apply integral_eq_zero_of_ae
    have hle : volume.restrict (Ioc s.1 t.1) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) (le_refl volume)
    filter_upwards [hi.prod_right_ae.filter_mono (ae_mono hle), ae_restrict_mem measurableSet_Ioc] with r hir hr
    let v := projIcc a b hab r
    have hv : v.1 = r := congrArg Subtype.val (projIcc_of_mem hab ⟨s.2.1.trans hr.1.le, hr.2.trans t.2.2⟩)
    have hsv : s ≤ v := by change s.1 ≤ v.1; rw [hv]; exact hr.1.le
    have hvt : v ≤ t := by change v.1 ≤ t.1; rw [hv]; exact hr.2
    exact martingale_integrable_past_setIncrement_zero hM hvt
      (ℱ.mono hsv E hE) (hU.stronglyAdapted v) hir
      (hb.mono fun u hu => (norm_sub_le _ _).trans (add_le_add (hu t) (hu v)))
  have hsplit : (∫ r in Ioc a t.1, f t r) = (∫ r in Ioc a s.1, f t r) + (∫ r in Ioc s.1 t.1, f t r) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((show IntegrableOn (f t) (Ioc a b) volume from hfi t).mono_set (Ioc_subset_Ioc le_rfl s.2.2))
      ((show IntegrableOn (f t) (Ioc a b) volume from hfi t).mono_set (Ioc_subset_Ioc s.2.1 t.2.2)), Ioc_union_Ioc_eq_Ioc s.2.1 hst]
  rw [(martingalePrimitiveProduct_integrable_setIntegral_of_progressive hab μ ℱ M hMp K hb U hi t E).2,
    (martingalePrimitiveProduct_integrable_setIntegral_of_progressive hab μ ℱ M hMp K hb U hi s E).2]
  exact (hsplit.trans (by rw [hfuture, add_zero, hpast])).symm

/-- The correction is a martingale for a continuous bounded martingale driver. -/
theorem martingalePrimitiveProduct_martingale
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    [SigmaFiniteFiltration μ ℱ] (M : Icc a b → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hc : ∀ u, Continuous (M · u)) (K : ℝ) (hb : ∀ᵐ u ∂μ, ∀ t, ‖M t u‖ ≤ K)
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U)
    (hi : Integrable (fun w : ℝ × Ω => progressiveRealExtension hab U w.1 w.2)
      ((volume.restrict (Ioc a b)).prod μ)) :
    Martingale (martingalePrimitiveProduct hab M U) ℱ μ := by
  exact martingalePrimitiveProduct_martingale_of_progressive hab μ ℱ M hM
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) K hb U hU hi

end
end DufetelleMath.StochasticCalculus
