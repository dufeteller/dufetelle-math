/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalExponentialIto
import LSV.StrongExistence.StoppedPriceContraction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Compact log-price tests on arbitrary weak bases. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- A compact log-price test extends smoothly through zero in the price
coordinate. Its price curvature accounts for both log-price terms. -/
private theorem exists_exponential_test
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ x, ψ (Real.exp x) = φ x) ∧
      (∀ x, deriv (deriv ψ) (Real.exp x) * (Real.exp x)^2 =
        deriv (deriv φ) x - deriv φ x) ∧
      (∀ x, |ψ x| ≤ |φ (Real.log x)|) := by
  let ψ := fun x : ℝ => if 0 < x then φ (Real.log x) else 0
  have hψ (x : ℝ) (hx : 0 < x) :
      ψ =ᶠ[𝓝 x] fun y => φ (Real.log y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hψ' (x : ℝ) (hx : 0 < x) : deriv ψ x = deriv φ (Real.log x) / x := by
    have h := ((hφ.differentiable (by simp) _).hasDerivAt.comp x
      (Real.hasDerivAt_log hx.ne')).congr_of_eventuallyEq (hψ x hx)
    simpa only [div_eq_mul_inv] using h.deriv
  refine ⟨ψ,?_,fun x => by simp [ψ,Real.exp_pos,Real.log_exp],?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact ((hφ.of_le (by simp) : ContDiff ℝ 3 φ).contDiffAt.comp x
        (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq (hψ x hx)
    · obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
      have he : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ((le_of_not_gt hx).trans_lt (Real.exp_pos (-R)))] with y hy
        by_cases hy₀ : 0 < y
        · rw [show ψ y = φ (Real.log y) from ite_eq_left hy₀]
          apply image_eq_zero_of_notMem_tsupport
          intro h
          have hr := hR _ h
          have hlt : Real.log y < -R := Real.log_lt_iff_lt_exp hy₀ |>.2 hy
          rw [Real.norm_eq_abs] at hr
          exact (not_lt_of_ge (abs_le.mp hr).1) hlt
        · exact ite_eq_right hy₀
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x
    let s := Real.exp x
    have hp : 0 < s := Real.exp_pos x
    have hd₁ : ContDiff ℝ 1 (deriv φ) := (hφ.of_le (by simp) : ContDiff ℝ 2 φ).deriv'
    have hdφ := hd₁.differentiable (by norm_num)
    have hfun : deriv ψ =ᶠ[𝓝 s] fun y => deriv φ (Real.log y) / y := by
      filter_upwards [Ioi_mem_nhds hp] with y hy using hψ' y hy
    have he := (((hdφ (Real.log s)).hasDerivAt.comp s
      (Real.hasDerivAt_log hp.ne')).div (hasDerivAt_id s) hp.ne').congr_of_eventuallyEq hfun
    change deriv (deriv ψ) s * s^2 = _
    rw [he.deriv]
    simp only [id_eq,Function.comp_apply,mul_one]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'),mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
    simp only [s,Real.log_exp]
  · intro x
    by_cases hx : 0 < x <;> simp [ψ,hx]

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- A bounded initial, past-measurable shift preserves a continuous
martingale's quadratic compensator. -/
private theorem martingale_shift_and_square
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {N C : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hN : Martingale N ℱ μ) (hQ : Martingale (fun t w => (N t w)^2 - C t w) ℱ μ)
    (z : Ω → ℝ) (hz : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] z)
    (R : ℝ) (hb : ∀ w, |z w| ≤ R) :
    Martingale (fun t w => z w + N t w) ℱ μ ∧
      Martingale (fun t w => (z w + N t w)^2 - C t w) ℱ μ := by
  have ht (t : Icc (0 : ℝ) d.T) : StronglyMeasurable[ℱ t] z := hz.mono (ℱ.mono t.2.1)
  have hConst (f : Ω → ℝ) (hf : ∀ t, StronglyMeasurable[ℱ t] f) (hi : Integrable f μ) :
      Martingale (fun _ => f) ℱ μ :=
    ⟨hf,fun i j _ => by rw [condExp_of_stronglyMeasurable (ℱ.le i) (hf i) hi]⟩
  have hzM := hConst z ht (Integrable.of_bound (hz.mono (ℱ.le _)).aestronglyMeasurable R
    (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using hb w)))
  have hzSq := hConst (fun w => (z w)^2) (fun t => (ht t).pow 2)
    (Integrable.of_bound ((hz.mono (ℱ.le _)).pow 2).aestronglyMeasurable (R^2)
      (ae_of_all _ (fun w => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb w) 2)))
  have hCross : Martingale (fun t w => z w * N t w) ℱ μ := by
    refine ⟨fun t => (ht t).mul (hN.stronglyAdapted t),fun i j hij => ?_⟩
    have hi := (hN.integrable j).bdd_mul ((ht j).mono (ℱ.le j)).aestronglyMeasurable
      (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using hb w))
    exact (condExp_mul_of_stronglyMeasurable_left (ht i) hi (hN.integrable j)).trans
      ((hN.condExp_ae_eq hij).mono (fun w hw => congrArg (z w * ·) hw))
  refine ⟨hzM.add hN,?_⟩
  convert (hzSq.add (hCross.smul 2)).add hQ using 1
  funext t w
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Expected compact tests of a log-price with the original Itô equation.
Only the calibrated log variance needs finite expected energy. The
exponential price is localized, and its bracket is tested before taking
the limit of the stops. -/
theorem IsContinuousLocalUnitClockItoIntegral.expected_log_price_test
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
        d.bracketDensityPrimitive (fun s z => (d.progressiveRealExtension hT.le k s z)^2) t w / 2)
    (hki : Integrable (fun z : Ω × ℝ => (d.progressiveRealExtension hT.le k z.2 z.1)^2)
      (μ.prod (volume.restrict (Ioc 0 d.T))))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (t : Icc (0 : ℝ) d.T) :
    (∫ w, φ (X w t) ∂μ) - (∫ w, φ (X w ⟨0,le_rfl,hT.le⟩) ∂μ) =
      ∫ z : Ω × ℝ, (deriv (deriv φ) (X z.1 (scalarTimeClamp d.T hT.le z.2)) -
        deriv φ (X z.1 (scalarTimeClamp d.T hT.le z.2)))/2 *
        (d.progressiveRealExtension hT.le k z.2 z.1)^2 ∂μ.prod (volume.restrict (Ioc 0 t.val)) := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let ℱc := relativeCompletedFiltration μ ℱ
  have hc : relativeCompletedFiltration μ ℱc = ℱc := relativeCompletedFiltration_idempotent μ ℱ
  let P := fun t w => Real.exp (X w t)
  let S (w : Ω) : C(Icc (0 : ℝ) d.T,ℝ) :=
    ⟨fun t => P t w - P t₀ w, (Real.continuous_exp.comp (X w).continuous).sub continuous_const⟩
  let u := fun t w => P t w*k t w
  let U := d.progressiveRealExtension hT.le u
  let F := d.progressiveRealExtension hT.le k
  have hP (w : Ω) : Continuous (P · w) := Real.continuous_exp.comp (X w).continuous
  have hPa : StronglyAdapted ℱc P := fun t =>
    Real.continuous_exp.comp_stronglyMeasurable ((hXa t).mono (le_relativeCompletedFiltration μ ℱ t))
  have hk' : IsStronglyProgressive ℱc k := fun t =>
    (hk t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ ℱ t)))
  have hu : IsStronglyProgressive ℱc u := fun t =>
    ((hPa.isStronglyProgressive_of_continuous hP) t).mul (hk' t)
  have hU := d.progressiveRealExtension_measurable hT.le ℱc u hu
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ k hk
  have hS : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc W U S :=
    hI.exponential_price (hT := hT) hW hWc hk X hXa hE
  have hSq := hS.pathwise_energy (hT := hT)
  have hSa := hS.stronglyAdapted
  obtain ⟨σ,hσ,hσmono,hσend,hSI⟩ := hS
  let Z : Ω → VectorPath d.T := fun w => ⟨fun t => (P t w,0),(hP w).prodMk continuous_const⟩
  have hZa : StronglyAdapted ℱc (fun t w => Z w t) := fun t =>
    (hPa t).prodMk stronglyMeasurable_const
  let R (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)
  have hR (n : ℕ) : 0 ≤ R n := by dsimp [R]; positivity
  let χ (n : ℕ) (w : Ω) := planarPathExit d.T hT.le (R n) (Z w)
  let τ (n : ℕ) (w : Ω) := min (σ n w) (χ n w)
  have hτ (n : ℕ) : IsStoppingTime ℱc (fun w => (τ n w : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ,WithTop.coe_min] using (hσ n).min (planarPathExit_adapted ℱc Z hZa (R n))
  have hτend : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, τ n w = ⟨d.T,hT.le,le_rfl⟩ := by
    filter_upwards [hσend] with w hw
    obtain ⟨N,hN⟩ := hw
    obtain ⟨K,hK⟩ := energyLevelStop_exhausts
      (fun t w => ‖planarStoppedPath t (Z w)‖) (fun w => planarStoppedPath_norm_monotone (Z w)) w
    refine ⟨max N K,fun n hn => Subtype.ext ?_⟩
    change min (σ n w).val (χ n w).val = d.T
    rw [hN n ((le_max_left N K).trans hn)]
    have hh : (χ n w).val = d.T := by
      convert congrArg Subtype.val (hK n ((le_max_right N K).trans hn)) using 1
      simp only [χ,R,planarPathExit,Nat.cast_add,Nat.cast_one]
      rfl
    rw [hh,min_self]
  let θ (n : ℕ) := d.stoppedBracketDensity (fun _ _ => 1) (τ n)
  have hθm (n : ℕ) := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const
    (τ n) (d.finite_stoppingTime_measurable ℱc (τ n) (hτ n))
  have hθle (n : ℕ) (s : ℝ) (w : Ω) : θ n s w ∈ Icc (0 : ℝ) 1 := by
    by_cases h : s ≤ (τ n w).val <;> simp [θ,stoppedBracketDensity,h]
  let C := fun n w => clip (R n) (P t₀ w)
  let D := fun n t w => C n w + S w (min t (τ n w))
  have hNorm (t : Icc (0 : ℝ) d.T) (w : Ω) : ‖Z w t‖ = |P t w| := by
    simp [Z,Prod.norm_def,Real.norm_eq_abs]
  have hBefore (n : ℕ) (w : Ω) (h : ‖Z w t₀‖ < R n) (s : Icc (0 : ℝ) d.T) :
      D n s w = P (min s (τ n w)) w ∧ |P (min s (τ n w)) w| ≤ R n := by
    have hh := planarPathExit_stopped_norm_le d.T hT.le (R n) (Z w) h (min s (τ n w))
    rw [min_eq_left ((min_le_right _ _).trans (min_le_right _ _)),hNorm] at hh
    have hz : |P t₀ w| ≤ R n := ((hNorm _ _).symm.trans_lt h).le
    exact ⟨by change clip (R n) (P t₀ w) + (P (min s (τ n w)) w-P t₀ w) = _
              rw [clip_eq _ _ hz]; ring, hh⟩
  have hZero (n : ℕ) (w : Ω) (h : ¬ ‖Z w t₀‖ < R n) : τ n w = t₀ :=
    le_antisymm ((min_le_right _ _).trans_eq (planarPathExit_zero_of_initial_ge d.T hT.le
      (R n) (Z w) (le_of_not_gt h))) (τ n w).2.1
  have hDc (n : ℕ) (w : Ω) : Continuous (D n · w) :=
    continuous_const.add ((S w).continuous.comp (continuous_id.min continuous_const))
  have hDb (n : ℕ) (w : Ω) (s : Icc (0 : ℝ) d.T) : |D n s w| ≤ R n := by
    by_cases h : ‖Z w t₀‖ < R n
    · rw [(hBefore n w h s).1]
      exact (hBefore n w h s).2
    · change |C n w + S w (min s (τ n w))| ≤ _
      rw [hZero n w h,min_eq_right (show t₀ ≤ s from s.2.1)]
      change |C n w + (P t₀ w-P t₀ w)| ≤ _
      rw [sub_self,add_zero]
      exact clip_abs_le _ _ (hR n)
  let q := fun n s w => (U s w)^2 * θ n s w
  have hqm n : Measurable (fun z : Ω × ℝ => q n z.2 z.1) :=
    ((hU.pow_const 2).mul (hθm n)).comp measurable_swap
  have hEqQ (n : ℕ) : d.stoppedBracketDensity (fun s w => (U s w)^2) (τ n) = q n := by
    funext s w
    by_cases h : s ≤ (τ n w).val <;> simp [q,θ,stoppedBracketDensity,h]
  have hData (n : ℕ) :
      Martingale (D n) ℱc μ ∧
      Martingale (fun s w => (D n s w)^2 - d.bracketDensityPrimitive (q n) s w) ℱc μ ∧
      Integrable (fun z : Ω × ℝ => q n z.2 z.1) (μ.prod (volume.restrict (Ioc 0 d.T))) := by
    have hSm := hSI.martingale_at_smaller_stop (hT := hT) n (hτ n) (fun _ => min_le_left _ _)
    have hSQ := d.continuous_cross_compensator_smaller_stop hT μ ℱc hc (fun s w => S w s) (fun s w => S w s)
      (fun s w => (U s w)^2) hSa hSa (fun w => (S w).continuous) (fun w => (S w).continuous)
      (hU.pow_const 2) hSq (σ n) (τ n) (hτ n) (fun _ => min_le_left _ _)
      (by
        have he (s : Icc (0 : ℝ) d.T) (w : Ω) :
            (∫ r in Ioc 0 s.val,(U r w)^2*d.stoppedBracketDensity (fun _ _ => 1) (σ n) r w) =
              d.bracketDensityPrimitive (fun r w => (U r w)^2) (min s (σ n w)) w := by
          rw [← d.stoppedBracketDensity_primitive]
          unfold bracketDensityPrimitive
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r _
          by_cases hr : r ≤ (σ n w).val <;> simp [stoppedBracketDensity,hr,pow_two]
        simpa only [← pow_two,he] using hSI.integral_compensator n)
    rw [hEqQ] at hSQ
    have hSQ' : Martingale (fun s w => (S w (min s (τ n w)))^2 -
      d.bracketDensityPrimitive (q n) s w) ℱc μ := by simpa only [pow_two] using hSQ
    have hShift := martingale_shift_and_square (hT := hT) hSm hSQ' (C n)
      ((continuous_clip (R n)).comp_stronglyMeasurable (hPa t₀)) (R n)
      (fun _ => clip_abs_le _ _ (hR n))
    refine ⟨hShift.1,hShift.2,?_⟩
    have hStop := IsContinuousLocalUnitClockItoIntegral.finite_at_smaller_stop (hT := hT)
      (show d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱc W U S from
        ⟨σ,hσ,hσmono,hσend,hSI⟩)
      hc hW.relativeCompleted hWc hu hSI n (hσ n) (hτ n) (fun _ => min_le_left _ _)
    exact d.bracketEnergy_memLp_integrable_square μ (θ n) U (hθm n)
      (ae_of_all _ (fun z => (hθle n z.2 z.1).1)) hStop.integrand_memLp
  obtain ⟨ψ,hψ,hEval,hDer,hBound⟩ := exists_exponential_test φ hφ hK
  let ν := μ.prod (volume.restrict (Ioc 0 t.val))
  let G := fun z : Ω × ℝ =>
    (deriv (deriv φ) (X z.1 (scalarTimeClamp d.T hT.le z.2)) -
      deriv φ (X z.1 (scalarTimeClamp d.T hT.le z.2)))/2 * (F z.2 z.1)^2
  have hTest (n : ℕ) : (∫ w, ψ (D n t w) ∂μ) - (∫ w, ψ (D n t₀ w) ∂μ) =
      ∫ z, G z * θ n z.2 z.1 ∂ν := by
    have hh := d.bounded_martingale_ito_expectation hT.le μ ℱc (D n) (q n) (hData n).1
      (hData n).2.1 (hqm n) (hData n).2.2 (hDc n) (R n) (hR n)
      (ae_of_all _ (hDb n)) t₀ t t.2.1 ψ hψ
    rw [hh,← integral_div]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with z hz
    let s := scalarTimeClamp d.T hT.le z.2
    by_cases ha : z.2 ≤ (τ n z.1).val
    · have hpos : ‖Z z.1 t₀‖ < R n := by
        by_contra hn
        rw [hZero n z.1 hn] at ha
        exact hz.1.not_ge ha
      have hs : s ≤ τ n z.1 := by
        change (scalarTimeClamp d.T hT.le z.2).val ≤ _
        rwa [scalarTimeClamp_value d.T hT.le z.2 ⟨hz.1.le,hz.2.trans t.2.2⟩]
      rw [show D n s z.1 = P s z.1 from (hBefore n z.1 hpos s).1.trans
        (congrArg (fun r => P r z.1) (min_eq_left hs))]
      have hθ : θ n z.2 z.1 = 1 := by simp [θ,stoppedBracketDensity,ha]
      change deriv (deriv ψ) (P s z.1) * ((P s z.1*F z.2 z.1)^2 * θ n z.2 z.1) / 2 = _
      rw [hθ,mul_one,mul_pow,← mul_assoc,hDer (X z.1 s)]
      dsimp only [G,s]
      ring
    · have hθ : θ n z.2 z.1 = 0 := by simp [θ,stoppedBracketDensity,ha]
      simp only [q,hθ,mul_zero,zero_div]
  have hφc := hφ.continuous
  have hφ' := ((hφ.of_le (by simp) : ContDiff ℝ 2 φ).deriv' : ContDiff ℝ 1 (deriv φ))
  have hg : Continuous (fun x => (deriv (deriv φ) x-deriv φ x)/2) :=
    ((hφ'.continuous_deriv (by simp)).sub hφ'.continuous).div_const _
  obtain ⟨B,hB⟩ := hφc.bounded_above_of_compact_support hK
  have hK' : HasCompactSupport (fun y => (deriv (deriv φ) y - deriv φ y)/2) := by
    simp only [div_eq_mul_inv]
    exact (hK.deriv.deriv.sub hK.deriv).mul_right
  obtain ⟨B',hB'⟩ := hg.bounded_above_of_compact_support hK'
  have hXm : Measurable (fun z : Ω × ℝ => X z.1 (scalarTimeClamp d.T hT.le z.2)) :=
    (d.progressiveRealExtension_measurable hT.le ℱ _ (hXa.isStronglyProgressive_of_continuous
      (fun w => (X w).continuous))).comp measurable_swap
  have hGm : Measurable G := (hg.measurable.comp hXm).mul ((hFm.pow_const 2).comp measurable_swap)
  have hLeft (s : Icc (0 : ℝ) d.T) :
      Tendsto (fun n => ∫ w, ψ (D n s w) ∂μ) atTop (𝓝 (∫ w, φ (X w s) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · exact fun n => (hψ.continuous.measurable.comp
        (((hData n).1.stronglyAdapted s).mono (ℱc.le s)).measurable).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ (fun w => (hBound _).trans (hB _))
    · filter_upwards [hτend] with w hw
      obtain ⟨N,hN⟩ := hw
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max N (⌈‖Z w t₀‖⌉₊+1))] with n hn
      have ht₀ : ‖Z w t₀‖ < R n := by
        have hle : (⌈‖Z w t₀‖⌉₊+1 : ℕ) ≤ n := (le_max_right _ _).trans hn
        have hc' : ((⌈‖Z w t₀‖⌉₊+1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
        have hce := Nat.le_ceil ‖Z w t₀‖
        dsimp only [R]
        push_cast at hc' ⊢
        linarith
      rw [(hBefore n w ht₀ s).1,hN n ((le_max_left _ _).trans hn),min_eq_left (show s ≤ (⟨d.T,hT.le,le_rfl⟩ : Icc (0 : ℝ) d.T) from s.2.2)]
      exact (hEval _).symm
  have hRight : Tendsto (fun n => ∫ z, G z * θ n z.2 z.1 ∂ν) atTop (𝓝 (∫ z, G z ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun z : Ω × ℝ => B'*(F z.2 z.1)^2)
    · exact fun n => (hGm.mul ((hθm n).comp measurable_swap)).aestronglyMeasurable
    · exact (hki.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioc_subset_Ioc_right t.2.2) le_rfl))).const_mul _
    · intro n
      apply ae_of_all
      intro z
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hθle n z.2 z.1).1]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hθle n z.2 z.1).2).trans ?_
      let y := X z.1 (scalarTimeClamp d.T hT.le z.2)
      change |((deriv (deriv φ) y-deriv φ y)/2)*(F z.2 z.1)^2| ≤ _
      rw [abs_mul ((deriv (deriv φ) y-deriv φ y)/2),abs_of_nonneg (sq_nonneg (F z.2 z.1))]
      exact mul_le_mul_of_nonneg_right (hB' y) (sq_nonneg _)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hτend,
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with z hEnd hz
      obtain ⟨N,hN⟩ := hEnd
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have he : z.2 ≤ (τ n z.1).val := by rw [hN n hn]; exact hz.2.trans t.2.2
      simp [θ,stoppedBracketDensity,he]
  exact tendsto_nhds_unique ((hLeft t).sub (hLeft t₀)) (hRight.congr' (.of_forall (fun n => (hTest n).symm)))

end OriginalLSVCoefficientValues
end LSV
