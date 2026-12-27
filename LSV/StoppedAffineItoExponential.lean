/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StoppedAffineItoWeightedNoise
import LSV.StoppedAffineItoStatePrimitive
import LSV.ActualBracketItoExponential

/-! True exponential martingales for affine state tests with zero generator at a bounded stop. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 5500000

namespace LSV.OriginalLSVCoefficientValues

/-- A time-varying affine test with zero exponential generator gives a true
martingale at a bounded localization of the original scalar Brownian state. -/
theorem stopped_affine_exponential_martingale
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ) {W U : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hU : IsStronglyProgressive ℱ U) (Y J : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hYa : StronglyAdapted ℱ (fun t w => Y w t))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le U) J)
    (b : ℝ → Ω → ℝ) (hbm : Measurable (Function.uncurry b))
    (hY : ∀ᵐ w ∂μ, ∀ t, Y w t = Y w ⟨0,le_rfl,hT.le⟩+J w t+∫ r in Ioc 0 t.val,b r w)
    (σ : Ω → Icc (0 : ℝ) d.T) (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop (Icc (0 : ℝ) d.T))))
    (a a' c c' : ℝ → ℝ) (ha : ContinuousOn a (Icc 0 d.T)) (ha' : ContinuousOn a' (Icc 0 d.T))
    (hC : Continuous c) (hC' : Continuous c')
    (haDer : ∀ t ∈ Icc 0 d.T, HasDerivAt a (a' t) t) (hcDer : ∀ t, HasDerivAt c (c' t) t)
    {H K R D A B : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : ∀ t ∈ Icc 0 d.T, |a t| ≤ H) (hK : ∀ t ∈ Icc 0 d.T, |c t| ≤ K)
    (hD' : ∀ t ∈ Icc 0 d.T, |c' t| ≤ D) (hS : ∀ w t, |Y w (min t (σ w))| ≤ R)
    (hBd : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), z.2 ≤ (σ z.1).val →
      |b z.2 z.1| ≤ B ∧ |d.progressiveRealExtension hT.le U z.2 z.1| ≤ A)
    (hZero : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), z.2 ≤ (σ z.1).val →
      a' z.2+c' z.2*Y z.1 (scalarTimeClamp d.T hT.le z.2)+c z.2*b z.2 z.1 =
        -(c z.2*d.progressiveRealExtension hT.le U z.2 z.1)^2/2) :
    Martingale (fun t w => let s := min t (σ w); Real.exp (a s.val+c s.val*Y w s)) ℱ μ := by
  let I := Icc (0 : ℝ) d.T
  let ν := μ.prod (volume.restrict (Ioc 0 d.T))
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let cl := scalarTimeClamp d.T hT.le
  let F := d.progressiveRealExtension hT.le U
  let P (t : I) (w : Ω) := c t.val*U t w
  let U₁ := d.progressiveRealExtension hT.le P
  let V (t : I) (w : Ω) := W (min t (σ w)) w
  let θ := d.stoppedBracketDensity (fun _ _ => 1) σ
  let F₁ := d.stoppedBracketDensity U₁ σ
  let b₀ := d.stoppedBracketDensity b σ
  let q (r : ℝ) (w : Ω) := (U₁ r w)^2*θ r w
  let b₁ (r : ℝ) (w : Ω) := -(q r w)/2
  let R₁ := H+K*R
  let D₁ := K*A
  let L₁ := D₁^2/2
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0 t₀.2)
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH 0 t₀.2)
  have hR₁ : 0 ≤ R₁ := add_nonneg hH₀ (mul_nonneg hK₀ hR)
  have hD₁ : 0 ≤ D₁ := mul_nonneg hK₀ hA
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hTime : ∀ᵐ z : Ω × ℝ ∂ν, z.2 ∈ Ioc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hCl (r : ℝ) (hr : r ∈ Icc 0 d.T) : (cl r).val = r := by
    change max 0 (min d.T r) = r
    rw [min_eq_right hr.2,max_eq_right hr.1]
  have hProd (r : ℝ) (hr : r ∈ Icc 0 d.T) (w : Ω) : U₁ r w = c r*F r w := by
    change c (cl r).val*F r w = _
    rw [hCl r hr]
  have hq (r : ℝ) (w : Ω) : q r w = (F₁ r w)^2 := by
    by_cases h : r ≤ (σ w).val <;> simp [q,F₁,θ,stoppedBracketDensity,h]
  have hU₀ : IsStronglyProgressive ℱ (fun t (_ : Ω) => c t.val) := by
    intro t
    letI : MeasurableSpace Ω := ℱ t
    change StronglyMeasurable (fun z : Iic t × Ω => c z.1.val.val)
    exact (hC.measurable.comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp measurable_fst))).stronglyMeasurable
  have hP : IsStronglyProgressive ℱ P := hU₀.mul hU
  have hσm := d.finite_stoppingTime_measurable ℱ σ hσ
  have hb₀m := (d.stoppedBracketDensity_measurable b hbm σ hσm).comp measurable_swap
  have hF₁m : Measurable (fun z : Ω × ℝ => F₁ z.2 z.1) := (d.stoppedBracketDensity_measurable U₁
    (d.progressiveRealExtension_measurable hT.le ℱ P hP) σ hσm).comp measurable_swap
  have hb₁m : Measurable (fun z : Ω × ℝ => b₁ z.2 z.1) := by
    simpa only [b₁,hq,Pi.neg_apply] using ((hF₁m.pow_const 2).neg.div_const (2 : ℝ))
  have hbF : ∀ᵐ z : Ω × ℝ ∂ν, |b₁ z.2 z.1| ≤ L₁ ∧ |F₁ z.2 z.1| ≤ D₁ := by
    filter_upwards [hBd,hTime] with z hz ht
    have hF : |F₁ z.2 z.1| ≤ D₁ := by
      by_cases h : z.2 ≤ (σ z.1).val
      · have hEq : F₁ z.2 z.1 = U₁ z.2 z.1 :=
          indicator_of_mem (show z.2 ∈ Iic (σ z.1).val from h) _
        rw [hEq,hProd _ (Ioc_subset_Icc_self ht),abs_mul]
        exact mul_le_mul (hK _ (Ioc_subset_Icc_self ht)) (hz h).2 (abs_nonneg _) hK₀
      · simpa only [F₁,stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (σ z.1).val from h),abs_zero] using hD₁
    refine ⟨?_,hF⟩
    rw [show b₁ z.2 z.1 = -(q z.2 z.1)/2 from rfl,hq,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right ((sq_abs (F₁ z.2 z.1)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hF 2) (by norm_num)
  have hb₀i : Integrable (fun z : Ω × ℝ => b₀ z.2 z.1) ν := by
    refine (integrable_const B).mono' hb₀m.aestronglyMeasurable ?_
    filter_upwards [hBd] with z hz
    by_cases h : z.2 ≤ (σ z.1).val
    · simpa only [b₀,stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (σ z.1).val from h),Real.norm_eq_abs] using (hz h).1
    · simpa only [b₀,stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (σ z.1).val from h),norm_zero] using hB
  obtain ⟨Q,_,hQM,_,_⟩ := d.exists_scalar_stopped_ito_data (hT := hT) hc W U hW hWc hU Y J hYa b
    hbm hY hJ σ hσ R B A hR hB hA (ae_of_all _ hS) hBd
  have hJb : ∀ᵐ w ∂μ, ∀ t, |J w (min t (σ w))| ≤ 2*R+B*d.T := by
    have hh := Q.bound
    rw [hQM] at hh
    exact hh.mono fun _ hw t => (hw t).2
  obtain ⟨N,_,hNM,hNI,hNq,hNf,hNIto⟩ := hJ.stopped_deterministic_multiplier (hT := hT) hc hW hWc hU
    σ hσ c c' hC hC' hcDer (by positivity) hD hA hK hD' (hBd.mono fun _ hz h => (hz h).2) hJb
  let X (w : Ω) : C(I,ℝ) := ⟨fun t => a t.val+c t.val*Y w t,
    (ha.comp_continuous continuous_subtype_val (fun t => t.2)).add ((hC.comp continuous_subtype_val).mul (Y w).continuous)⟩
  let Yₛ (w : Ω) : C(I,ℝ) := ⟨fun t => Y w (min t (σ w)),(Y w).continuous.comp (continuous_id.min continuous_const)⟩
  let Mₛ (w : Ω) : C(I,ℝ) := ⟨fun t => J w (min t (σ w)),(J w).continuous.comp (continuous_id.min continuous_const)⟩
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t =>
    stronglyMeasurable_const.add ((hYa t).const_mul (c t.val))
  have hS₁ (w : Ω) (t : I) : |X w (min t (σ w))| ≤ R₁ := by
    let r := min t (σ w)
    change |a r.val+c r.val*Y w r| ≤ H+K*R
    refine (abs_add_le ..).trans (add_le_add (hH _ r.2) ?_)
    rw [abs_mul]
    exact mul_le_mul (hK _ r.2) (hS w t) (abs_nonneg _) hK₀
  have hNq' : Martingale (fun t w => (N w t)^2-∫ r in Ioc 0 t.val,(F₁ r w)^2) ℱ μ := by
    simpa only [← hq,q] using hNq
  have hYₛ : ∀ᵐ w ∂μ, ∀ t, Yₛ w t = Yₛ w t₀+Mₛ w t+∫ r in Ioc 0 t.val,b₀ r w := by
    filter_upwards [hY] with w hw t
    rw [show Yₛ w t₀ = Y w t₀ from congrArg (Y w) (min_eq_left (σ w).2.1)]
    change Y w (min t (σ w)) = Y w t₀+J w (min t (σ w))+d.bracketDensityPrimitive b₀ t w
    rw [d.stoppedBracketDensity_primitive]
    exact hw _
  have hStopGen : ∀ᵐ z : Ω × ℝ ∂ν,
      (z.2 ≤ (σ z.1).val → a' z.2+c' z.2*Yₛ z.1 (cl z.2)+c z.2*b₀ z.2 z.1 = -(q z.2 z.1)/2) ∧
      ((σ z.1).val < z.2 → q z.2 z.1 = 0) := by
    filter_upwards [hZero,hTime] with z hz ht
    constructor
    · intro h
      have hcl : cl z.2 ≤ σ z.1 := by
        change (cl z.2).val ≤ _
        rwa [hCl _ (Ioc_subset_Icc_self ht)]
      have hB₀ : b₀ z.2 z.1 = b z.2 z.1 :=
        indicator_of_mem (show z.2 ∈ Iic (σ z.1).val from h) _
      have hθ : θ z.2 z.1 = 1 := indicator_of_mem (show z.2 ∈ Iic (σ z.1).val from h) _
      have hY₀ : Yₛ z.1 (cl z.2) = Y z.1 (cl z.2) := congrArg (Y z.1) (min_eq_left hcl)
      rw [hY₀,hB₀,show q z.2 z.1 = (U₁ z.2 z.1)^2*θ z.2 z.1 from rfl,hθ,mul_one,hProd _ (Ioc_subset_Icc_self ht)]
      exact hz h
    · intro h
      simp only [q,θ,stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (σ z.1).val from h.not_ge),mul_zero]
  have hEq : ∀ᵐ w ∂μ, ∀ t, X w (min t (σ w)) = X w t₀+N w t+∫ r in Ioc 0 t.val,b₁ r w := by
    filter_upwards [hYₛ,hJ.initial_zero,hNf,hNIto,hb₀i.prod_right_ae,Measure.ae_ae_of_ae_prod hStopGen]
      with w hy h₀ hf hn hbi hg t
    have hYₛ_eq (u : I) (hu : u ≤ σ w) : Yₛ w u = Y w u := congrArg (Y w) (min_eq_left hu)
    have hM₀ : Mₛ w t₀ = 0 := by
      change J w (min t₀ (σ w)) = 0
      have ht₀ : t₀ ≤ σ w := (σ w).2.1
      rw [min_eq_left ht₀]
      exact h₀
    have hh := stoppedAffineItoState_eq_primitive hT.le (Yₛ w) (Mₛ w) (N w) (fun r => b₀ r w)
      a a' c c' (σ w) hC.continuousOn ha' hC'.continuousOn haDer (fun r _ => hcDer r)
      hbi hM₀ hy hn hf (fun r => q r w) hg t
    have ht₀ : t₀ ≤ σ w := (σ w).2.1
    simpa only [X,ContinuousMap.coe_mk,t₀,b₁,hYₛ_eq _ (min_le_right t (σ w)),hYₛ_eq _ ht₀] using hh
  obtain ⟨Q₁,hQ₁S,hQ₁M,hQ₁B,hQ₁D⟩ := d.exists_stopped_expected_ito_data (hT := hT) X hXa σ hσ
    (fun t w => N w t) hNM (ae_of_all _ (fun w => (N w).continuous)) b₁ F₁ hb₁m hF₁m hNq' hEq
    R₁ L₁ D₁ hR₁ hL₁ (ae_of_all _ hS₁) hbF
  have hQ₁I : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ V θ U₁ Q₁.mart := by rw [hQ₁M]; exact hNI
  have hQ₁C (w : Ω) : Continuous (Q₁.state · w) := by
    rw [hQ₁S]
    exact (X w).continuous.comp (continuous_id.min continuous_const)
  have hClock : ∀ᵐ w ∂μ, ∀ t : I, |∫ r in Ioc 0 t.val,(Q₁.diff r w)^2| ≤ D₁^2*d.T := by
    filter_upwards [Measure.ae_ae_of_ae_prod hbF,Q₁.square_diff.integrable_sq.prod_right_ae] with w hb hi t
    rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    have hSub : Ioc (0 : ℝ) t.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc le_rfl t.2.2
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) t.val,D₁^2 := integral_mono_ae
        (hi.mono_measure (Measure.restrict_mono hSub le_rfl)) (integrable_const _)
        ((ae_restrict_of_ae_restrict_of_subset hSub hb).mono (fun r hr => by
          change (Q₁.diff r w)^2 ≤ _
          rw [hQ₁D,← sq_abs (F₁ r w)]
          exact pow_le_pow_left₀ (abs_nonneg _) hr.2 _))
      _ = t.val*D₁^2 := by simp [MeasureTheory.measureReal_def,Real.volume_Ioc,t.2.1]
      _ ≤ _ := by rw [mul_comm (D₁^2) d.T]; gcongr; exact t.2.2
  obtain ⟨hVM,hV₂,hθi,hVq⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
    hW.square_martingale hW.memLp_two hWc σ hσ
  have hVc (w : Ω) : Continuous (V · w) := (hWc w).comp (continuous_id.min continuous_const)
  have hθm : Measurable (Function.uncurry θ) := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const σ hσm
  have hθn : ∀ᵐ z : Ω × ℝ ∂ν, 0 ≤ θ z.2 z.1 :=
    ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  have hExp := hQ₁I.exponential_martingale (hT := hT) hc hVM hVc hV₂ hθm hθi hθn hVq hP
    (by positivity : 0 ≤ 2*R₁+L₁*d.T) hL₁ Q₁ hQ₁C
    (by rw [hQ₁S]; exact fun w t => (hS₁ w t).trans (by nlinarith [mul_nonneg hL₁ hT.le]))
    (by rw [hQ₁D]; exact hq) (by positivity : 0 ≤ D₁^2*d.T) hClock
    (by rw [hQ₁B,hQ₁D]; exact ae_of_all _ (fun z => by simp only [b₁,hq]))
  simpa only [hQ₁S,X,ContinuousMap.coe_mk] using hExp

end LSV.OriginalLSVCoefficientValues
