/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockTransformedFlow
import DufetelleMath.MathematicalFinance.VarianceClockLamperti
import LSV.StrongExistence.AdaptedPlanarExit
import LSV.StrongExistence.FiniteScalarItoTransform

open LSV MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

/-- The inverse coordinate of a variance-clock Lamperti solution
with bounded initial log-spot solves the original log-spot equation.
The noise certificate uses the same unit-clock driver and the
physical coefficient `h(X) * u * √V`. -/
theorem varianceClock_inverse_solves_logSpot
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (V Z J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hZa : StronglyAdapted ℱ (fun t ω => Z ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ)
    (hJI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    {h h' h'' : ℝ → ℝ} (hD : ∀ x, HasDerivAt h (h' x) x)
    (hD' : ∀ x, HasDerivAt h' (h'' x) x) (hC'' : Continuous h'') (hp : ∀ x, 0 < h x)
    {upper bound : ℝ} (hUpper : ∀ x, h x ≤ upper) (hBound : ∀ x, |(h x+h' x)/2| ≤ bound)
    (F : ℝ ≃o ℝ) (hF : (F : ℝ → ℝ) = lampertiWindowCoordinate (fun z => (h z)^2-1))
    (x₀ : Ω → ℝ) {R₀ : ℝ} (hx₀ : ∀ᵐ ω ∂μ, |F (x₀ ω)| ≤ R₀)
    (hEq : ∀ᵐ ω ∂μ, ∀ t, Z ω t = F (x₀ ω)+J ω t-
      ∫ s in (0 : ℝ)..(t : ℝ),
        let r := scalarTimeClamp d.T hT.le s
        let x := F.symm (Z ω r)
        (u r)^2*V ω r*((h x+h' x)/2)) :
    let X := fun t ω => F.symm (Z ω t)
    ∃ N : Ω → C(Icc (0 : ℝ) d.T, ℝ), Measurable N ∧ Martingale (fun t ω => N ω t) ℱ μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ω => h (X t ω)*(u t*Real.sqrt (V ω t))))
        (fun t ω => N ω t) ∧
      ∀ᵐ ω ∂μ, ∀ t, X t ω = x₀ ω+N ω t-
        ∫ s in (0 : ℝ)..(t : ℝ),
          let r := scalarTimeClamp d.T hT.le s
          (u r*h (X r ω))^2*V ω r/2 := by
  intro X
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let cl := scalarTimeClamp d.T hT.le
  let a := fun z => (h (F.symm z)+h' (F.symm z))/2
  let P := fun r ω => (u (cl r))^2*V ω (cl r)
  let A := fun t ω => u t*Real.sqrt (V ω t)
  let G := fun t ω => h (X t ω)
  let b := fun r ω => -(P r ω*a (Z ω (cl r)))
  let eA := d.progressiveRealExtension hT.le A
  have hu (t : Icc (0 : ℝ) d.T) : |u t| ≤ ‖u‖ := u.norm_coe_le_norm t
  have hCb : 0 ≤ bound := (abs_nonneg _).trans (hBound 0)
  have hCh : Continuous h := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hCh' : Continuous h' := continuous_iff_continuousAt.mpr (fun x => (hD' x).continuousAt)
  have ha : Continuous a := ((hCh.add hCh').div_const 2).comp F.symm.continuous
  have hWgh : ∀ ω t, |G t ω| ≤ upper := by
    intro ω t
    rw [show G t ω = h (X t ω) from rfl,abs_of_pos (hp _)]
    exact hUpper _
  have hVp := hVa.isStronglyProgressive_of_continuous (fun ω => (V ω).continuous)
  have hZp := hZa.isStronglyProgressive_of_continuous (fun ω => (Z ω).continuous)
  have hAp : IsStronglyProgressive ℱ A := by
    have hh : IsStronglyProgressive ℱ (fun t (_ : Ω) => u t) := fun _ =>
      (u.continuous.measurable.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
    exact hh.mul (fun t => Real.continuous_sqrt.comp_stronglyMeasurable (hVp t))
  have hGp : IsStronglyProgressive ℱ G := fun t =>
    (hCh.comp F.symm.continuous).comp_stronglyMeasurable (hZp t)
  obtain ⟨N,hNm,hNM,hNI⟩ := d.exists_continuous_finiteEnergyItoIntegral_mul_of_bounded
    hT μ ℱ W hW hWsq hW₂ hWc A G hAp hGp hJI.integrand_memLp hWgh
  rw [hc] at hNM hNI
  refine ⟨N,hNm,hNM,hNI,?_⟩
  have hZ₀ : ∀ᵐ ω ∂μ, Z ω t₀ = F (x₀ ω) := by
    filter_upwards [hEq,hJI.ae_eq_zero_initial (hT := hT) hW hWsq hW₂] with ω h h₀
    simpa [t₀,h₀] using h t₀
  have hb : Measurable (Function.uncurry b) :=
    ((((u.continuous.comp cl.continuous).measurable.comp measurable_fst).pow_const 2).mul
      (d.progressiveRealExtension_measurable hT.le ℱ _ hVp)).mul
      (ha.measurable.comp (d.progressiveRealExtension_measurable hT.le ℱ _ hZp)) |>.neg
  have hEA (r : ℝ) (ω : Ω) : (eA r ω)^2 = P r ω := by
    simp only [eA,P,A,cl,OriginalLSVCoefficientValues.progressiveRealExtension,mul_pow,Real.sq_sqrt (hV₀ ω _)]
  have hb_eq (r : ℝ) (ω : Ω) : b r ω = - (eA r ω)^2*a (Z ω (cl r)) := by
    rw [hEA]
    simp only [b,neg_mul]
  have hbi : Integrable (fun w : Ω × ℝ => b w.2 w.1)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) d.T))) := by
    apply (hJI.integrand_memLp.integrable_sq.const_mul bound).mono'
      (hb.comp measurable_swap).aestronglyMeasurable
    apply ae_of_all _
    intro w
    change ‖b w.2 w.1‖ ≤ bound*(eA w.2 w.1)^2
    rw [hb_eq,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),mul_comm bound]
    exact mul_le_mul_of_nonneg_left (hBound _) (sq_nonneg _)
  have hEqb : ∀ᵐ ω ∂μ, ∀ t, Z ω t = Z ω t₀+J ω t+∫ s in Ioc 0 t.val,b s ω := by
    filter_upwards [hEq,hZ₀] with ω he h₀ t
    rw [h₀,he t]
    simp only [b,intervalIntegral.integral_of_le t.2.1,integral_neg,sub_eq_add_neg,P,a,cl]
  let Y : Ω → VectorPath d.T := fun ω => (Z ω).prodMk (V ω)
  let R : ℕ → ℝ := fun n => max 0 R₀+(n+1)
  let τ : ℕ → Ω → Icc (0 : ℝ) d.T := fun n ω => planarPathExit d.T hT.le (R n) (Y ω)
  have hR (n : ℕ) : 0 ≤ R n := by dsimp only [R]; positivity
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop (Icc (0 : ℝ) d.T))) :=
    planarPathExit_adapted ℱ Y (fun t => (hZa t).prodMk (hVa t)) (R n)
  have hEnd : ∀ᵐ ω ∂μ, ∃ n, (τ n ω).val = d.T := by
    refine ae_of_all _ (fun ω => ?_)
    obtain ⟨n,hn⟩ := energyLevelStop_exhausts
      (fun t ω => ‖planarStoppedPath t (Y ω)‖) (fun ω => planarStoppedPath_norm_monotone (Y ω)) ω
    have hl : ((n : ℝ)+1) ≤ R n := by dsimp [R]; linarith [le_max_left (0 : ℝ) R₀]
    have hm := energyLevelStop_mono_level (fun t ω => ‖planarStoppedPath t (Y ω)‖) ω hl
    have ht : (⊤ : Icc (0 : ℝ) d.T) ≤ τ n ω := (hn n le_rfl).symm.le.trans hm
    exact ⟨n,congrArg Subtype.val (le_antisymm le_top ht)⟩
  have hStopZ (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, |Z ω (min t (τ n ω))| ≤ R n := by
    filter_upwards [hZ₀,hx₀] with ω hz hx t
    by_cases hy : ‖Y ω t₀‖ < R n
    · exact (norm_fst_le _).trans (planarPathExit_stopped_norm_le d.T hT.le (R n) (Y ω) hy t)
    · have hh : τ n ω = t₀ :=
        planarPathExit_zero_of_initial_ge d.T hT.le (R n) (Y ω) (le_of_not_gt hy)
      have ht : t₀ ≤ t := t.2.1
      rw [hh,min_eq_right ht,hz]
      exact hx.trans (by dsimp [R]; linarith [le_max_right (0 : ℝ) R₀])
  let L := fun n => ‖u‖^2*R n*bound
  let B := fun n => ‖u‖*Real.sqrt (R n)
  have hL (n : ℕ) : 0 ≤ L n := by dsimp only [L]; positivity
  have hB (n : ℕ) : 0 ≤ B n := by dsimp only [B]; positivity
  have hBoundStop (n : ℕ) : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      w.2 ≤ (τ n w.1).val → |b w.2 w.1| ≤ L n ∧ |eA w.2 w.1| ≤ B n := by
    have hTime : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), w.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with w hw hl
    have hY : ‖Y w.1 (cl w.2)‖ ≤ R n :=
      norm_le_of_positive_time_before_planar_exit hT.le ⟨hw.1.le,hw.2⟩ hw.1 (Y w.1) hl
    have hVb : V w.1 (cl w.2) ≤ R n :=
      (le_abs_self _).trans ((norm_snd_le _).trans hY)
    have hSum : P w.2 w.1 ≤ ‖u‖^2*R n :=
      mul_le_mul (by
        rw [← sq_abs (u (cl w.2))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu _) 2) hVb (hV₀ _ _) (sq_nonneg _)
    constructor
    · change |-(P w.2 w.1*a (Z w.1 (cl w.2)))| ≤ L n
      rw [abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hV₀ _ _))]
      exact mul_le_mul hSum (hBound _) (abs_nonneg _) (by positivity)
    · simp only [eA,A,OriginalLSVCoefficientValues.progressiveRealExtension,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul (hu _) (Real.sqrt_le_sqrt hVb) (Real.sqrt_nonneg _) (norm_nonneg _)
  have hF' (z : ℝ) : deriv (F.symm : ℝ → ℝ) z = h (F.symm z) :=
    (hasDerivAt_varianceClockLamperti_inverse hCh hp F hF z).deriv
  have hNi : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (fun r ω => deriv (F.symm : ℝ → ℝ) (Z ω (cl r))*eA r ω) (fun t ω => N ω t) := by
    have hField : (fun r ω => deriv (F.symm : ℝ → ℝ) (Z ω (cl r))*eA r ω) =
        d.progressiveRealExtension hT.le (fun t ω => G t ω*A t ω) := by
      funext r ω
      rw [hF']
      rfl
    rw [hField]
    exact hNI
  have hSmooth := contDiff_varianceClockLamperti_inverse hD hD' hC'' hp F hF
  have hTrans := d.finiteEnergy_scalar_transform_eq_of_stops hT μ ℱ hc W hW hWsq hW₂
    Z J N hZa hJM hNM eA b F.symm hSmooth hb hbi hJI hNi hEqb τ hτ hEnd R L B hR hL hB hStopZ hBoundStop
  filter_upwards [hTrans,hZ₀] with ω hpath hstart t
  have hIntegrand (r : ℝ) :
      deriv (F.symm : ℝ → ℝ) (Z ω (cl r))*b r ω+
        deriv (deriv (F.symm : ℝ → ℝ)) (Z ω (cl r))/2*(eA r ω)^2 =
      -((u (cl r)*h (X (cl r) ω))^2*V ω (cl r)/2) := by
    rw [hEA]
    calc
      _ = (-P r ω)*a (Z ω (cl r))*deriv (F.symm : ℝ → ℝ) (Z ω (cl r))+
          P r ω*deriv (deriv (F.symm : ℝ → ℝ)) (Z ω (cl r))/2 := by dsimp only [b]; ring
      _ = (-P r ω)*(h (X (cl r) ω))^2/2 :=
        varianceClockLamperti_inverse_drift hD hp F hF (Z ω (cl r)) (P r ω)
      _ = _ := by dsimp only [P]; ring
  have h := hpath t
  have hPeriod : F.symm (Z ω ⟨0,le_rfl,hT.le⟩) = x₀ ω := by
    change F.symm (Z ω t₀) = _
    rw [hstart,F.symm_apply_apply]
  simpa only [hPeriod,hIntegrand,integral_neg,intervalIntegral.integral_of_le t.2.1,
    X,cl,sub_eq_add_neg] using h

end DufetelleMath.MathematicalFinance
