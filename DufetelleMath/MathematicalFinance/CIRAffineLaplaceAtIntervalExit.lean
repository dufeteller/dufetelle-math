/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBackwardAffineCoefficients
import LSV.StoppedAffineItoExponential
import LSV.StrongExistence.ScalarIntervalExitItoData

/-! The published CIR backward Laplace test is a martingale at actual factor exits. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open LSV LSV.HestonPreparation

/-- The actual local CIR equation supplies the stopped affine marginal test.
The anchor affects only exceptional paths whose entrance lies outside the interval. -/
theorem cirAffineLaplace_martingale_at_intervalExit
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) {W : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (X J : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    {κ θ ξ ν z l r a : ℝ} (hκ : 0 < κ) (hz : 0 ≤ z) (hν : ν*ξ^2/2 = κ*θ)
    (hl : 0 ≤ l) (ha : a ∈ Icc l r)
    (hX : ∀ᵐ w ∂μ, ∀ t, X w t = X w ⟨0,le_rfl,hT.le⟩+J w t+
      ∫ s in Ioc 0 t.val,κ*(θ-X w (scalarTimeClamp d.T hT.le s)))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t w => ξ*Real.sqrt (X w t))) J)
    (hInit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ ∈ Icc l r) :
    let σ (w : Ω) := scalarIntervalExit hT.le l r (X w)
    Martingale (fun t w => let s := min t (σ w); cirPhi κ ξ ν z (d.T-s.val) (X w s)) ℱ μ := by
  intro σ
  let I := Icc (0 : ℝ) d.T
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let cl := scalarTimeClamp d.T hT.le
  let k (w : Ω) := scalarIntervalAnchorShift l r a (X w t₀)
  let Y (w : Ω) := scalarIntervalAnchoredPath hT.le l r a (X w)
  let U (t : I) (w : Ω) := ξ*Real.sqrt (X w t)
  let b (s : ℝ) (w : Ω) := κ*(θ-X w (cl s))
  let R := |l|+|r|
  let D := |ξ| *Real.sqrt R
  let B := |κ| *(|θ|+R)
  have hσ := scalarIntervalExit_isStoppingTime ℱ X hXa l r
  have hUm : IsStronglyProgressive ℱ U := fun t =>
    (Real.continuous_sqrt.comp_stronglyMeasurable (hXa.isStronglyProgressive_of_continuous (fun w => (X w).continuous) t)).const_mul ξ
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((hXa t).mono (ℱ.le t)).measurable
  have hkm : StronglyMeasurable[ℱ t₀] k :=
    ((scalarIntervalAnchorShift_measurable l r a).comp (hXa t₀).measurable).stronglyMeasurable
  have hYa : StronglyAdapted ℱ (fun t w => Y w t) := fun t =>
    (hXa t).add (hkm.mono (ℱ.mono t.2.1))
  have hb : Measurable (Function.uncurry b) :=
    (measurable_const.sub (continuous_eval.measurable.comp ((hXm.comp measurable_snd).prodMk
      (cl.continuous.measurable.comp measurable_fst)))).const_mul κ
  have hY : ∀ᵐ w ∂μ, ∀ t, Y w t = Y w t₀+J w t+∫ s in Ioc 0 t.val,b s w := by
    filter_upwards [hX] with w hw t
    change X w t+k w = (X w t₀+k w)+J w t+∫ s in Ioc 0 t.val,b s w
    rw [hw t]
    dsimp only [b,cl]
    ring
  have hPath (w : Ω) := scalarIntervalExit_anchor_path hT.le ha (X w)
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAbs (y : ℝ) (hy : y ∈ Icc l r) : |y| ≤ R := abs_le.mpr
    ⟨by dsimp only [R]; linarith only [hy.1,neg_abs_le l,abs_nonneg r],
      by dsimp only [R]; linarith only [hy.2,le_abs_self r,abs_nonneg l]⟩
  have hS (w : Ω) (t : I) : |Y w (min t (σ w))| ≤ R := hAbs _ ((hPath w).2.1 t)
  have hLoc : ∀ᵐ v : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), v.2 ≤ (σ v.1).val →
      X v.1 (cl v.2) ∈ Icc l r ∧ Y v.1 (cl v.2) = X v.1 (cl v.2) := by
    have hTime : ∀ᵐ v : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), v.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with v ht hv
    have htσ : cl v.2 ≤ σ v.1 := by
      change (cl v.2).val ≤ _
      rw [scalarTimeClamp_value d.T hT.le _ (Ioc_subset_Icc_self ht)]
      exact hv
    have hk : k v.1 = 0 := (hPath v.1).1 (ht.1.trans_le hv)
    have he : Y v.1 (cl v.2) = X v.1 (cl v.2) := by
      change X v.1 (cl v.2)+k v.1 = _
      rw [hk,add_zero]
    have hRange := (hPath v.1).2.1 (cl v.2)
    rw [min_eq_left htσ] at hRange
    exact ⟨he ▸ hRange,he⟩
  have hBd : ∀ᵐ v : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), v.2 ≤ (σ v.1).val →
      |b v.2 v.1| ≤ B ∧ |d.progressiveRealExtension hT.le U v.2 v.1| ≤ D := by
    filter_upwards [hLoc] with v hv ht
    obtain ⟨hy,_⟩ := hv ht
    have hyB := hAbs _ hy
    constructor
    · change |κ*(θ-X v.1 (cl v.2))| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (le_refl |θ|) hyB)) (abs_nonneg _)
    · change |ξ*Real.sqrt (X v.1 (cl v.2))| ≤ _
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_abs_self _).trans hyB)) (abs_nonneg _)
  obtain ⟨p,p',c,c',hp,hp',hC,hC',hP,hCD,hΦ,hG⟩ := exists_cirBackwardAffineCoefficients hκ hz hT.le hν
  have hBounds (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 d.T)) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 d.T, |f t| ≤ K := by
    obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.exists_norm_le
    exact ⟨max K 0,le_max_right _ _,fun t ht => by
      rw [← Real.norm_eq_abs]
      exact (hK (f t) ⟨t,ht,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨P,_,hPb⟩ := hBounds p hp
  obtain ⟨K,_,hKb⟩ := hBounds c hC.continuousOn
  obtain ⟨L,hL,hLb⟩ := hBounds c' hC'.continuousOn
  have hZero : ∀ᵐ v : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), v.2 ≤ (σ v.1).val →
      p' v.2+c' v.2*Y v.1 (cl v.2)+c v.2*b v.2 v.1 =
        -(c v.2*d.progressiveRealExtension hT.le U v.2 v.1)^2/2 := by
    have hTime : ∀ᵐ v : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), v.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hLoc,hTime] with v hv hv' ht
    obtain ⟨hy,he⟩ := hv ht
    rw [he]
    exact hG _ (Ioc_subset_Icc_self hv') _ (hl.trans hy.1)
  have hM := d.stopped_affine_exponential_martingale (hT := hT) hc hW hWc hUm Y J hYa hJ b hb hY
    σ hσ p p' c c' hp hp' hC hC' hP hCD hR hL (by dsimp only [D]; positivity) (by dsimp only [B]; positivity)
    hPb hKb hLb hS hBd hZero
  have hState : StronglyAdapted ℱ (fun t w => (min t (σ w), X w (min t (σ w)))) := by
    let : Nonempty I := ⟨t₀⟩
    have hA : StronglyAdapted ℱ (fun t w => (t,X w t)) := fun t =>
      stronglyMeasurable_const.prodMk (hXa t)
    convert hA.stoppedProcess (fun w => continuous_id.prodMk (X w).continuous) hσ using 1
    funext t w
    unfold stoppedProcess
    rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hCb : Continuous (fun x : I × ℝ => Real.exp (p x.1.val+c x.1.val*x.2)) :=
    Real.continuous_exp.comp (((hp.comp_continuous continuous_subtype_val (fun t => t.2)).comp continuous_fst).add
      (((hC.comp continuous_subtype_val).comp continuous_fst).mul continuous_snd))
  have hTarget : StronglyAdapted ℱ (fun t w => cirPhi κ ξ ν z (d.T-(min t (σ w)).val) (X w (min t (σ w)))) := by
    intro t
    convert hCb.comp_stronglyMeasurable (hState t) using 1
    funext w
    exact (hΦ _ (min t (σ w)).2 _).symm
  apply hM.congr hTarget
  intro t
  filter_upwards [hInit] with w hw
  have hk : k w = 0 := ite_eq_left hw
  have hY_eq (s : I) : Y w s = X w s := by
    change X w s+k w = _
    rw [hk,add_zero]
  change Real.exp (p (min t (σ w)).val+c (min t (σ w)).val*Y w (min t (σ w))) = _
  rw [hY_eq]
  exact hΦ _ (min t (σ w)).2 _

end DufetelleMath.MathematicalFinance
