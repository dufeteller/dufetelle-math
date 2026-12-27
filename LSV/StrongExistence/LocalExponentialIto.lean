/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.BoundedExponentialIto
import LSV.StrongExistence.SmallerStopIntegral
import LSV.StrongExistence.AdaptedPlanarExit
import LSV.StrongExistence.JointFactorFirstEquations
import LSV.LocalizedFiniteCrossCompensator
import LSV.LocalizedWeightedEnergyStops

/-! The exponential Itô formula for a log-price with pathwise finite energy. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 4400000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The exponential of the log-price has the actual continuous local Itô
certificate on the arbitrary weak basis after relative completion.
The original local certificate supplies all pathwise energy needed here. -/
theorem IsContinuousLocalUnitClockItoIntegral.exponential_price
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W k : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ w, Continuous (W · w))
    (hk : IsStronglyProgressive ℱ k)
    {M : Ω → C(Icc (0 : ℝ) d.T, ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) M)
    (X : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hXa : StronglyAdapted ℱ (fun t w => X w t))
    (hE : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      X w t = X w ⟨0,le_rfl,hT.le⟩ + M w t -
        d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le k s z)^2) t w / 2) :
    let S (w : Ω) : C(Icc (0 : ℝ) d.T, ℝ) :=
      ⟨fun t => Real.exp (X w t)-Real.exp (X w ⟨0,le_rfl,hT.le⟩),
        (Real.continuous_exp.comp (X w).continuous).sub continuous_const⟩
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ (relativeCompletedFiltration μ ℱ) W
      (d.progressiveRealExtension hT.le (fun t w => Real.exp (X w t)*k t w)) S := by
  intro S
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let ℱc := relativeCompletedFiltration μ ℱ
  have hc : relativeCompletedFiltration μ ℱc = ℱc := relativeCompletedFiltration_idempotent μ ℱ
  have hI := hI.relativeCompleted (hT := hT) hW hWc hk
  have hW := hW.relativeCompleted
  have hk : IsStronglyProgressive ℱc k := fun t =>
    (hk t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hXa : StronglyAdapted ℱc (fun t w => X w t) :=
    fun t => (hXa t).mono (le_relativeCompletedFiltration μ ℱ t)
  let u := fun t w => Real.exp (X w t)*k t w
  have hu : IsStronglyProgressive ℱc u := by
    have hh := hXa.isStronglyProgressive_of_continuous (fun w => (X w).continuous)
    exact fun t => (Real.continuous_exp.comp_stronglyMeasurable (hh t)).mul (hk t)
  let F := d.progressiveRealExtension hT.le k
  let U := d.progressiveRealExtension hT.le u
  let q₀ := fun s w => (F s w)^2
  have hFm := d.progressiveRealExtension_measurable hT.le ℱc k hk
  have hUm := d.progressiveRealExtension_measurable hT.le ℱc u hu
  have hq₀m : Measurable (fun z : ℝ × Ω => q₀ z.1 z.2) := hFm.pow_const 2
  have hpath := hI.pathwise_energy (hT := hT)
  have hM₀ : ∀ᵐ w ∂μ, M w t₀ = 0 := hI.initial_zero
  have hMa := hI.stronglyAdapted
  obtain ⟨σ,hσ,hσmono,hσend,hM⟩ := hI
  let Z : Ω → VectorPath d.T := fun w => (X w).prodMk (M w)
  have hZa : StronglyAdapted ℱc (fun t w => Z w t) := fun t => (hXa t).prodMk (hMa t)
  let R (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)
  have hR (n : ℕ) : 0 ≤ R n := by dsimp [R]; positivity
  let χ (n : ℕ) (w : Ω) := planarPathExit d.T hT.le (R n) (Z w)
  let τ (n : ℕ) (w : Ω) := min (σ n w) (χ n w)
  have hτ (n : ℕ) : IsStoppingTime ℱc (fun w => (τ n w : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min] using (hσ n).min (planarPathExit_adapted ℱc Z hZa (R n))
  have hτmono : ∀ᵐ w ∂μ, Monotone (τ · w) := by
    filter_upwards [hσmono] with w hw m n hmn
    exact min_le_min (hw hmn) (energyLevelStop_mono_level
      (fun t w => ‖planarStoppedPath t (Z w)‖) w (by dsimp only [R]; exact_mod_cast Nat.succ_le_succ hmn))
  have hτend : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N,(τ n w).val = d.T := by
    filter_upwards [hσend] with w hw
    obtain ⟨N,hN⟩ := hw
    obtain ⟨K,hK⟩ := energyLevelStop_exhausts
      (fun t w => ‖planarStoppedPath t (Z w)‖) (fun w => planarStoppedPath_norm_monotone (Z w)) w
    refine ⟨max N K,fun n hn => ?_⟩
    change min (σ n w).val (χ n w).val = d.T
    rw [hN n ((le_max_left N K).trans hn)]
    have hh : (χ n w).val = d.T := by
      convert congrArg Subtype.val (hK n ((le_max_right N K).trans hn)) using 1
      simp only [χ,R,planarPathExit,Nat.cast_add,Nat.cast_one]
      rfl
    rw [hh,min_self]
  have hSm : Measurable S := ContinuousMap.measurable_iff_eval.2 (fun t =>
    (((hXa t).mono (ℱc.le t)).measurable.exp).sub (((hXa t₀).mono (ℱc.le t₀)).measurable.exp))
  have hSa : StronglyAdapted ℱc (fun t w => S w t) := fun t =>
    (Real.continuous_exp.comp_stronglyMeasurable (hXa t)).sub
      (Real.continuous_exp.comp_stronglyMeasurable ((hXa t₀).mono (ℱc.mono t.2.1)))
  suffices hh : ∀ n,
      Martingale (fun t w => S w (min t (τ n w))) ℱc μ ∧
      d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱc (fun t w => W (min t (τ n w)) w)
        (d.stoppedBracketDensity (fun _ _ => 1) (τ n)) U (fun t w => S w (min t (τ n w))) ∧
      Martingale (fun t w => (S w (min t (τ n w)))^2 -
        ∫ s in Ioc 0 t.val,(U s w)^2*d.stoppedBracketDensity (fun _ _ => 1) (τ n) s w) ℱc μ
    from ⟨τ,hτ,hτmono,hτend,hSm,hSa,fun n => (hh n).1,fun n => (hh n).2.1,fun n => (hh n).2.2⟩
  intro n
  let L := τ n
  let θ := d.stoppedBracketDensity (fun _ _ => 1) L
  let q := fun s w => q₀ s w*θ s w
  let Wl := fun t w => W (min t (L w)) w
  let Ml := fun t w => M w (min t (L w))
  let Sl := fun t w => S w (min t (L w))
  let Y := fun t w => clip (R n) (X w (min t (L w)))
  let A := fun t w => d.bracketDensityPrimitive q t w
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const L
    (d.finite_stoppingTime_measurable ℱc L (hτ n))
  have hθn (s w) : 0 ≤ θ s w := indicator_nonneg (fun _ _ => zero_le_one) _
  have hθae : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ z.2 z.1 :=
    ae_of_all _ (fun z => hθn z.2 z.1)
  have hqm : Measurable (fun z : ℝ × Ω => q z.1 z.2) := hq₀m.mul hθm
  have hAident (t w) : A t w = d.bracketDensityPrimitive q₀ (min t (L w)) w := by
    have he (s w) : q s w = d.stoppedBracketDensity q₀ L s w := by
      by_cases hs : s ∈ Iic (L w).val <;> simp [q,θ,stoppedBracketDensity,hs]
    simp only [A,bracketDensityPrimitive,he]
    exact d.stoppedBracketDensity_primitive q₀ L t w
  have hMl := hM.martingale_at_smaller_stop (hT := hT) n (hτ n) (fun _ => min_le_left _ _)
  have hMk := IsContinuousLocalUnitClockItoIntegral.finite_at_smaller_stop (hT := hT)
    (show d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc W F M from ⟨σ,hσ,hσmono,hσend,hM⟩)
    hc hW hWc hk hM n (hσ n) (hτ n) (fun _ => min_le_left _ _)
  obtain ⟨hWM,hW₂,hθi,hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱc W
    hW.martingale hW.square_martingale hW.memLp_two hWc L (hτ n)
  have hqi : Integrable (fun z : Ω × ℝ => q z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))) :=
    d.bracketEnergy_memLp_integrable_square μ θ F hθm hθae hMk.integrand_memLp
  have hMQ := hMk.martingaleCompensator (hT := hT) hc hWM hW₂
    (fun w => (hWc w).comp (continuous_id.min continuous_const)) hMl.stronglyAdapted
    (fun w => (M w).continuous.comp (continuous_id.min continuous_const)) hk hθm hθi hθae hWQ
  have hYeq (w) (h : ‖Z w t₀‖ < R n) (t : Icc (0 : ℝ) d.T) :
      Y t w = X w (min t (L w)) := by
    have hb := planarPathExit_stopped_norm_le d.T hT.le (R n) (Z w) h (min t (L w))
    rw [min_eq_left ((min_le_right _ _).trans (min_le_right _ _))] at hb
    have hx : |X w (min t (L w))| ≤ R n := (norm_fst_le _).trans hb
    change clip (R n) (X w (min t (L w))) = _
    exact clip_eq _ _ hx
  have hL₀ (w) (h : ¬ ‖Z w t₀‖ < R n) : L w = t₀ :=
    le_antisymm ((min_le_right _ _).trans_eq (planarPathExit_zero_of_initial_ge d.T hT.le
      (R n) (Z w) (le_of_not_gt h))) (L w).2.1
  have hMbound : ∀ᵐ w ∂μ, ∀ t, |Ml t w| ≤ R n := by
    filter_upwards [hM₀] with w hw t
    by_cases h : ‖Z w t₀‖ < R n
    · have hh := planarPathExit_stopped_norm_le d.T hT.le (R n) (Z w) h (min t (L w))
      rw [min_eq_left ((min_le_right _ _).trans (min_le_right _ _))] at hh
      exact (norm_snd_le _).trans hh
    · have hmin : min t (L w) = t₀ := by
        rw [hL₀ w h,min_eq_right (show t₀ ≤ t from t.2.1)]
      simpa only [Ml,hmin,hw,abs_zero] using hR n
  have hYa : StronglyAdapted ℱc Y := by
    have hs : StronglyAdapted ℱc (fun t w => X w (min t (L w))) := by
      convert hXa.stoppedProcess (fun w => (X w).continuous) (hτ n) using 1
      funext t w
      unfold stoppedProcess
      rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
    exact fun t => (continuous_clip (R n)).comp_stronglyMeasurable (hs t)
  have hYc (w) : Continuous (Y · w) :=
    (continuous_clip (R n)).comp ((X w).continuous.comp (continuous_id.min continuous_const))
  have hYp := hYa.isStronglyProgressive_of_continuous hYc
  have hYm : Measurable (fun z : Icc (0 : ℝ) d.T × Ω => Y z.1 z.2) := by
    have hm : Measurable (fun z : Icc (0 : ℝ) d.T × Ω => (z.1.val,z.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have he := (d.progressiveRealExtension_measurable hT.le ℱc Y hYp).comp hm
    convert he using 1
    funext z
    have hz : scalarTimeClamp d.T hT.le z.1.val = z.1 :=
      Subtype.ext (scalarTimeClamp_value d.T hT.le z.1.val z.1.2)
    simp only [Function.comp_apply,progressiveRealExtension,hz]
  have hClock := weighted_energy_primitive_continuous_monotone μ d.T hT.le F θ hqi hθae
  have hAY : ∀ᵐ w ∂μ, ∀ t, Y t w = Y t₀ w + Ml t w - A t w/2 := by
    filter_upwards [hE,hM₀] with w hw hw₀ t
    rw [hAident]
    have hmin : min t₀ (L w) = t₀ := min_eq_left (L w).2.1
    by_cases h : ‖Z w t₀‖ < R n
    · rw [hYeq w h t,hYeq w h t₀,hmin]
      exact hw (min t (L w))
    · have hzero : d.bracketDensityPrimitive q₀ t₀ w = 0 := by simp [bracketDensityPrimitive,t₀]
      dsimp only [Y,Ml]
      rw [hL₀ w h,min_eq_right (show t₀ ≤ t from t.2.1),min_self,hw₀,hzero]
      ring
  have hAbound : ∀ᵐ w ∂μ, ∀ t, |A t w| ≤ 6*R n := by
    filter_upwards [hAY,hMbound] with w hw hm t
    have he : A t w = 2*(Y t₀ w+Ml t w-Y t w) := by linarith [hw t]
    rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hb : |Y t₀ w+Ml t w-Y t w| ≤ |Y t₀ w|+|Ml t w|+|Y t w| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le ..) le_rfl)
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      linarith [clip_abs_le (R n) (X w (min t₀ (L w))) (hR n),
        clip_abs_le (R n) (X w (min t (L w))) (hR n),hm t])
  have hExpWeight (s w) (hs : s ∈ Ioc 0 d.T) :
      θ s w ≠ 0 → Real.exp (Y (scalarTimeClamp d.T hT.le s) w) =
        Real.exp (X w (scalarTimeClamp d.T hT.le s)) := by
    intro hn
    have ht : s ≤ (L w).val := by
      by_contra h
      exact hn (indicator_of_notMem (show s ∉ Iic (L w).val from h) _)
    have h := norm_le_of_positive_time_before_planar_exit hT.le ⟨hs.1.le,hs.2⟩ hs.1
      (Z w) (ht.trans (show (L w).val ≤ (χ n w).val from min_le_right _ _))
    have hr : scalarTimeClamp d.T hT.le s ≤ L w := by
      change (scalarTimeClamp d.T hT.le s).val ≤ _
      rwa [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2⟩]
    have hx : |X w (scalarTimeClamp d.T hT.le s)| ≤ R n := (norm_fst_le _).trans h
    simp only [Y,min_eq_left hr,clip_eq _ _ hx]
  have hUi : Integrable (fun z : Ω × ℝ => (U z.2 z.1)^2*θ z.2 z.1)
      (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    apply (hqi.const_mul ((Real.exp (R n))^2)).mono'
      (((hUm.pow_const 2).mul hθm).comp measurable_swap).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)]
      with z hz
    change ‖(U z.2 z.1)^2*θ z.2 z.1‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hθn _ _))]
    by_cases hs : θ z.2 z.1 = 0
    · simp [q,hs]
    · have he := hExpWeight _ _ hz hs
      have hb : Real.exp (X z.1 (scalarTimeClamp d.T hT.le z.2)) ≤ Real.exp (R n) := by
        rw [← he]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (clip_abs_le _ _ (hR n)))
      change (Real.exp (X z.1 (scalarTimeClamp d.T hT.le z.2))*F z.2 z.1)^2*θ z.2 z.1 ≤
        (Real.exp (R n))^2*q z.2 z.1
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hb 2)
        (mul_nonneg (sq_nonneg _) (hθn _ _))
  have hU₂ := d.bracketEnergy_memLp_of_integrable_square μ θ U hθm hUm hθae hUi
  obtain ⟨N,hNm,hNM,hNI,hNQ,_⟩ := d.progressive_exists_finiteBracketEnergy_integral_with_actual_energy
    hT μ ℱc Wl hWM θ hθm hθi hθae hWQ hW₂
    (ae_of_all _ (fun w => (hWc w).comp (continuous_id.min continuous_const))) u hu hU₂
  rw [hc] at hNM hNI hNQ
  have hcrossBase : Martingale (fun t w => Wl t w*Wl t w-d.bracketDensityPrimitive θ t w) ℱc μ := by
    simpa only [pow_two] using hWQ
  have hcross := (d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱc Wl Wl θ θ θ hWM hWM
    hθm hθm hθm hθi hθi (ae_of_all _ (fun z => ⟨hθn _ _,hθn _ _,by rw [pow_two]⟩))
    hWQ hWQ hcrossBase hW₂ hW₂ (fun w => (hWc w).comp (continuous_id.min continuous_const))
    (fun w => (hWc w).comp (continuous_id.min continuous_const)) k u Ml (fun t w => N w t)
    hk hu hMk hNI hMl hNM).2
  rw [hc] at hcross
  have eN (t : Icc (0 : ℝ) d.T) (w : Ω) :
      (∫ s in Ioc 0 t.val,(U s w)^2*θ s w) =
      ∫ s in Ioc 0 t.val,(Real.exp (Y (scalarTimeClamp d.T hT.le s) w))^2*q s w := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    by_cases h : θ s w = 0
    · simp [q,h]
    · rw [hExpWeight s w ⟨hs.1,hs.2.trans t.2.2⟩ h]
      change (Real.exp (X w (scalarTimeClamp d.T hT.le s))*F s w)^2*θ s w = _
      rw [mul_pow,mul_assoc]
  have eMN (t : Icc (0 : ℝ) d.T) (w : Ω) :
      (∫ s in Ioc 0 t.val,F s w*U s w*θ s w) =
      ∫ s in Ioc 0 t.val,Real.exp (Y (scalarTimeClamp d.T hT.le s) w)*q s w := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    by_cases h : θ s w = 0
    · simp [q,h]
    · rw [hExpWeight s w ⟨hs.1,hs.2.trans t.2.2⟩ h]
      change F s w*(Real.exp (X w (scalarTimeClamp d.T hT.le s))*F s w)*θ s w = _
      dsimp only [q,q₀]
      ring
  have hYN : ∀ t : Icc (0 : ℝ) d.T, ∀ᵐ w ∂μ,
      Real.exp (Y t w)-Real.exp (Y t₀ w) = N w t-N w t₀ := by
    intro t
    apply bounded_exponential_ito_eq_of_compensators hT.le μ ℱc Y Ml (fun t w => N w t) q
      hYa hYm (ae_of_all _ hYc)
      (ae_of_all _ (fun w => (M w).continuous.comp (continuous_id.min continuous_const))) hMl hNM
      hNI.integral_memLp hMQ
      (by
        change Martingale (fun t w => (N w t)^2 - ∫ s in Ioc 0 t.val,(U s w)^2*θ s w) ℱc μ at hNQ
        simpa only [eN] using hNQ)
      (by
        change Martingale (fun t w => Ml t w*N w t - ∫ s in Ioc 0 t.val,F s w*U s w*θ s w) ℱc μ at hcross
        simpa only [eMN] using hcross)
      (hqm.comp measurable_swap) hqi (6*R n) (by positivity) _ hClock _ t₀ t t.2.1
    · filter_upwards [hMbound,hAbound] with w hm ha t
      exact ⟨(clip_abs_le _ _ (hR n)).trans (by linarith [hR n]),
        (hm t).trans (by linarith [hR n]),ha t⟩
    · filter_upwards [hAY] with w hw u v
      change Y v w-Y u w = Ml v w-Ml u w-(A v w-A u w)/2
      linarith [hw u,hw v]
  have hEq : ∀ᵐ w ∂μ, ∀ t, N w t = Sl t w := by
    have he := ae_all_eq_of_continuous μ (fun w t => Real.exp (Y t w)-Real.exp (Y t₀ w))
      (fun w t => N w t-N w t₀)
      (ae_of_all _ (fun w => ⟨(Real.continuous_exp.comp (hYc w)).sub continuous_const,
        (N w).continuous.sub continuous_const⟩)) hYN
    filter_upwards [he,hNI.initial_zero] with w hw h₀ t
    have hVal := hw t
    rw [show N w t₀ = 0 from h₀,sub_zero] at hVal
    by_cases hi : ‖Z w t₀‖ < R n
    · rw [hYeq w hi t,hYeq w hi t₀,min_eq_left (show t₀ ≤ L w from (L w).2.1)] at hVal
      exact hVal.symm
    · have hmin : min t (L w) = t₀ := by rw [hL₀ w hi,min_eq_right (show t₀ ≤ t from t.2.1)]
      have hmin₀ : min t₀ (L w) = t₀ := min_eq_left (L w).2.1
      simp only [Y,hmin,hmin₀,sub_self] at hVal
      change N w t = Real.exp (X w (min t (L w)))-Real.exp (X w t₀)
      rw [hmin,sub_self]
      exact hVal.symm
  have hSl : StronglyAdapted ℱc Sl := by
    convert hSa.stoppedProcess (fun w => (S w).continuous) (hτ n) using 1
    funext t w
    unfold stoppedProcess
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hNtoS (t) : (fun w => N w t) =ᵐ[μ] Sl t := hEq.mono (fun _ h => h t)
  refine ⟨hNM.congr hSl hNtoS,hNI.congr_integral hNtoS,?_⟩
  have hClocka : StronglyAdapted ℱc (fun t w => ∫ s in Ioc 0 t.val,(U s w)^2*θ s w) := by
    intro t
    convert ((hNM.stronglyAdapted t).pow 2).sub (hNQ.stronglyAdapted t) using 1
    funext w
    dsimp only [Pi.sub_apply,Pi.pow_apply]
    ring
  exact hNQ.congr (fun t => ((hSl t).pow 2).sub (hClocka t)) (fun t =>
    (hNtoS t).mono (fun w hw => congrArg (fun x : ℝ => x^2-∫ s in Ioc 0 t.val,(U s w)^2*θ s w) hw))

end LSV.OriginalLSVCoefficientValues
