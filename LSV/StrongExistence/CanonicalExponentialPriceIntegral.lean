import LSV.StrongExistence.CanonicalExponentialPriceCross
import LSV.StrongExistence.ExponentiatedIntegralIdentification
import LSV.StrongExistence.SmallerStopIntegral

/-! The continuous local Itô certificate of the centered exponential price,
against the original price Brownian motion. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- The exact centered exponential price is a genuine continuous local
Itô integral against the original price Brownian motion on the same law. -/
theorem OriginalSDEPathLaw.exponential_price_ito (P : C.OriginalSDEPathLaw H) :
    let μ : Measure (VectorPath d.T) := P.covarianceLaw.pathLaw
    let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
    ∃ S : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u => P.W u t)
        (d.progressiveRealExtension hT.le (fun t (u : VectorPath d.T) =>
          Real.exp (u t).1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t)))) S ∧
      ∀ u t, S u t = Real.exp (u t).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1 := by
  intro μ ℱ
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let : Nonempty (Icc (0 : ℝ) d.T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (P.covarianceLaw.pathLaw : Measure (VectorPath d.T)))
  let t₀ : Icc (0 : ℝ) d.T := ⟨0, le_rfl, hT.le⟩
  let e := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) => Real.exp (u t).1
  let k := fun (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) =>
    Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, u t))
  let p := fun t u => e t u * k t u
  let S : VectorPath d.T → C(Icc (0 : ℝ) d.T, ℝ) := fun u =>
    ⟨fun t => e t u - e t₀ u,
      (Real.continuous_exp.comp (continuous_fst.comp u.continuous)).sub continuous_const⟩
  let V := fun t u => P.covarianceLaw.coordinate 0 t u
  let M := fun t u => P.priceIntegral u t
  let W := fun t u => P.W u t
  let X := fun t u => S u t
  have hcomplete : relativeCompletedFiltration μ ℱ = ℱ := relativeCompletedFiltration_idempotent μ _
  have hva (u : VectorPath d.T) : Continuous (V · u) := P.covarianceLaw.coordinate_continuous 0 u
  have hWa (u : VectorPath d.T) : Continuous (W · u) := (P.W u).continuous
  have hXa (u : VectorPath d.T) : Continuous (X · u) := (S u).continuous
  have hX0 (u : VectorPath d.T) : X ⊥ u = 0 := sub_self _
  have hSa : StronglyAdapted ℱ X := by
    intro t
    have hn := Real.continuous_exp.comp_stronglyMeasurable (P.stateAdapted t).fst
    have h₀ := Real.continuous_exp.comp_stronglyMeasurable
      ((P.stateAdapted t₀).mono (ℱ.mono t.property.1)).fst
    exact hn.sub h₀
  have hSm : Measurable S := ContinuousMap.measurable_iff_eval.2
    (fun t => ((hSa t).mono (ℱ.le t)).measurable)
  have hea : StronglyAdapted ℱ e := fun t =>
    Real.continuous_exp.comp_stronglyMeasurable (P.stateAdapted t).fst
  have he : IsStronglyProgressive ℱ e :=
    hea.isStronglyProgressive_of_continuous
      (fun u => Real.continuous_exp.comp (continuous_fst.comp u.continuous))
  have hk : IsStronglyProgressive ℱ k := by
    intro t
    have hh := planarPathCoefficient_progressive d.T _ (C.effectiveVariance_measurable H).sqrt
    exact (hh t).mono (sup_le_sup le_rfl
      (MeasurableSpace.comap_mono (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hp : IsStronglyProgressive ℱ p := fun t => (he t).mul (hk t)
  have hkn (t u) : k t u ≠ 0 :=
    (Real.sqrt_pos.mpr (C.effectiveVariance_positive H (t.val, u t) t.property)).ne'
  let F := d.progressiveRealExtension hT.le k
  let G := d.progressiveRealExtension hT.le e
  let E := d.progressiveRealExtension hT.le p
  let α := fun r u => (E r u)^2
  let γ := fun r u => G r u * (F r u)^2
  let Q := fun w : ℝ × (ℝ × ℝ) => (Real.exp w.2.1)^2 * d.wholeSpaceEffectiveVariance C.density w
  let R := fun w : ℝ × (ℝ × ℝ) => Real.exp w.2.1 * d.wholeSpaceEffectiveVariance C.density w
  have hEm := d.progressiveRealExtension_measurable hT.le ℱ p hp
  have hFm := d.progressiveRealExtension_measurable hT.le ℱ k hk
  have hGm := d.progressiveRealExtension_measurable hT.le ℱ e he
  have hαm : Measurable (fun w : ℝ × VectorPath d.T => α w.1 w.2) := hEm.pow_const 2
  have hγm : Measurable (fun w : ℝ × VectorPath d.T => γ w.1 w.2) := hGm.mul (hFm.pow_const 2)
  have hF2 (r : ℝ) (u : VectorPath d.T) :
      (F r u)^2 = d.wholeSpaceEffectiveVariance C.density
        ((scalarTimeClamp d.T hT.le r).val, u (scalarTimeClamp d.T hT.le r)) :=
    Real.sq_sqrt (C.effectiveVariance_positive H _ (scalarTimeClamp d.T hT.le r).property).le
  have hαeq (u : VectorPath d.T) (t : Icc (0 : ℝ) d.T) :
      d.bracketDensityPrimitive α t u = planarPathCoefficientIntegral Q d.T hT.le t.val u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change (G r u * F r u)^2 = Q (r, u (scalarTimeClamp d.T hT.le r))
    rw [mul_pow, hF2]
    dsimp only [G, e, progressiveRealExtension, Q]
    rw [scalarTimeClamp_value d.T hT.le r ⟨hr.1.le, hr.2.trans t.property.2⟩]
  have hγeq (u : VectorPath d.T) (t : Icc (0 : ℝ) d.T) :
      d.bracketDensityPrimitive γ t u = planarPathCoefficientIntegral R d.T hT.le t.val u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change G r u * (F r u)^2 = R (r, u (scalarTimeClamp d.T hT.le r))
    rw [hF2]
    dsimp only [G, e, progressiveRealExtension, R]
    rw [scalarTimeClamp_value d.T hT.le r ⟨hr.1.le, hr.2.trans t.property.2⟩]
  have hFpath : ∀ᵐ u ∂μ, IntegrableOn (fun r => (F r u)^2) (Ioc 0 d.T) := by
    have hh := C.originalCovarianceDensity_path_integrable H P.covarianceLaw 0
    filter_upwards [hh] with u hu
    apply hu.congr
    exact ae_of_all _ (fun r => (hF2 r u).symm)
  have hαi : ∀ᵐ u ∂μ, IntegrableOn (α · u) (Ioc 0 d.T) := by
    filter_upwards [hFpath] with u hu
    have hcont : Continuous fun r => G r u :=
      Real.continuous_exp.comp (continuous_fst.comp
        (u.continuous.comp (scalarTimeClamp d.T hT.le).continuous))
    apply (hu.continuousOn_mul_of_subset (hcont.pow 2).continuousOn isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).congr
    exact ae_of_all _ (fun r => (mul_pow (G r u) (F r u) 2).symm)
  have hγi : ∀ᵐ u ∂μ, IntegrableOn (γ · u) (Ioc 0 d.T) := by
    filter_upwards [hFpath] with u hu
    have hcont : Continuous fun r => G r u :=
      Real.continuous_exp.comp (continuous_fst.comp
        (u.continuous.comp (scalarTimeClamp d.T hT.le).continuous))
    exact hu.continuousOn_mul_of_subset hcont.continuousOn isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hVM : ∀ᵐ u ∂μ, ∀ t, V t u = M t u := by
    filter_upwards [P.covarianceLaw.coordinate_original, P.equations] with u hu heq t
    rw [show V t u = P.covarianceLaw.coordinate 0 t u from rfl, hu 0 t,
      C.original_price_compensated_eq H t u]
    linarith only [(heq t).1]
  obtain ⟨σ, hσ, hσmono, hσend, hMs⟩ := P.priceIto
  let χ := fun (n : ℕ) => planarPathExit d.T hT.le ((n + 1 : ℕ) : ℝ)
  let τ := fun (n : ℕ) u => min (σ n u) (χ n u)
  have hχ (n : ℕ) : IsStoppingTime ℱ (fun u => (χ n u : WithTop (Icc (0 : ℝ) d.T))) :=
    fun t => le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le ((n + 1 : ℕ) : ℝ) t)
  have hτ (n : ℕ) : IsStoppingTime ℱ (fun u => (τ n u : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [τ, WithTop.coe_min] using (hσ n).min (hχ n)
  have hτmono : ∀ᵐ u ∂μ, Monotone (τ · u) := by
    filter_upwards [hσmono] with u hu m n hmn
    exact min_le_min (hu hmn) (energyLevelStop_mono_level
      (fun t (u : VectorPath d.T) => ‖planarStoppedPath t u‖) u (by exact_mod_cast Nat.succ_le_succ hmn))
  have hτend : ∀ᵐ u ∂μ, ∃ N : ℕ, ∀ n ≥ N, (τ n u).val = d.T := by
    filter_upwards [hσend] with u hu
    obtain ⟨N, hN⟩ := hu
    obtain ⟨K, hK⟩ := energyLevelStop_exhausts
      (fun t (u : VectorPath d.T) => ‖planarStoppedPath t u‖) planarStoppedPath_norm_monotone u
    refine ⟨max N K, fun n hn => ?_⟩
    change min (σ n u).val (χ n u).val = d.T
    rw [hN n ((le_max_left N K).trans hn)]
    have hh : (χ n u).val = d.T := by
      convert congrArg Subtype.val (hK n (le_max_right N K |>.trans hn)) using 1
      simp only [χ, planarPathExit, Nat.cast_add, Nat.cast_one]
    rw [hh, min_self]
  refine ⟨S, ⟨τ, hτ, hτmono, hτend, ⟨hSm, hSa, ?_, ?_, ?_⟩⟩, fun _ _ => rfl⟩
  all_goals
    intro n
    let L := τ n
    let Xs := fun t u => X (min t (L u)) u
    let Ms := fun t u => M (min t (L u)) u
    let Ws := fun t u => W (min t (L u)) u
    let θ := d.stoppedBracketDensity (fun _ _ => 1) L
    have hθm := d.stoppedBracketDensity_measurable (fun _ _ => (1 : ℝ)) measurable_const L
      (d.finite_stoppingTime_measurable ℱ L (hτ n))
    have hθn : ∀ r u, 0 ≤ θ r u := fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
    have hSmχ := (P.covarianceLaw.stopped_exponential_price_bracket (n+1)).1
    have hSM : Martingale Xs ℱ μ := by
      have hh := d.continuous_martingale_stopped hT μ ℱ _ hSmχ
        (fun u => (hXa u).comp (continuous_id.min continuous_const)) L (hτ n)
      have hh₁ (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) :
          min (min t (L u)) (χ n u) = min t (L u) :=
        min_eq_left ((min_le_right _ _).trans (min_le_right _ _))
      change Martingale (fun t u => X (min (min t (L u)) (χ n u)) u) ℱ μ at hh
      simpa only [Xs, hh₁] using hh
  · exact hSM
  · have hMI := IsContinuousLocalUnitClockItoIntegral.finite_at_smaller_stop (hT := hT)
      P.priceIto hcomplete P.priceBrownian hWa hk hMs n (hσ n) (hτ n) (fun _ => min_le_left _ _)
    obtain ⟨hWM, hW2, hθi, hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W P.priceBrownian.martingale
      P.priceBrownian.square_martingale P.priceBrownian.memLp_two hWa L (hτ n)
    have hMM : Martingale Ms ℱ μ := by
      have hh := d.continuous_martingale_stopped hT μ ℱ _ (hMs.integral_martingale n)
        (fun u => (P.priceIntegral u).continuous.comp (continuous_id.min continuous_const)) L (hτ n)
      have hs (t : Icc (0 : ℝ) d.T) (u : VectorPath d.T) :
          min (min t (L u)) (σ n u) = min t (L u) := min_eq_left ((min_le_right _ _).trans (min_le_left _ _))
      simpa only [hs] using hh
    have hS2 (t) : MemLp (Xs t) 2 μ := by
      apply MemLp.of_bound (hSM.integrable t).aestronglyMeasurable (2 * Real.exp ((n+1 : ℕ) : ℝ))
      apply ae_of_all
      intro u
      rw [Real.norm_eq_abs]
      change |e (min t (L u)) u - e t₀ u| ≤ _
      by_cases hu : ‖u t₀‖ < ((n+1 : ℕ) : ℝ)
      · have hb : ‖u (min t (L u))‖ ≤ ((n+1 : ℕ) : ℝ) := by
          have hh := planarPathExit_stopped_norm_le d.T hT.le _ u hu (min t (L u))
          rwa [min_eq_left ((min_le_right _ _).trans (min_le_right _ _))] at hh
        have h₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le
          (u (min t (L u)))).trans hb))
        have h₂ := Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le (u t₀)).trans hu.le))
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]; linarith)
      · have heq : χ n u = t₀ :=
          planarPathExit_zero_of_initial_ge d.T hT.le _ u (le_of_not_gt hu)
        have hL : L u = t₀ := le_antisymm ((min_le_right _ _).trans_eq heq) (L u).property.1
        rw [hL, min_eq_right (show t₀ ≤ t from t.property.1), sub_self, abs_zero]
        positivity
    have hEi := d.bracketEnergy_memLp_integrable_square μ θ F hθm
      (ae_of_all _ (fun w : VectorPath d.T × ℝ => hθn w.2 w.1)) hMI.integrand_memLp
    have hEi' : Integrable (fun w : VectorPath d.T × ℝ => (E w.2 w.1)^2 * θ w.2 w.1)
        (μ.prod (volume.restrict (Ioc 0 d.T))) := by
      apply (hEi.const_mul ((Real.exp ((n+1 : ℕ) : ℝ))^2)).mono'
        (((hEm.pow_const 2).mul hθm).comp measurable_swap).aestronglyMeasurable
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)]
        with w hw
      change ‖(E w.2 w.1)^2 * θ w.2 w.1‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hθn _ _))]
      by_cases hs : w.2 ≤ (L w.1).val
      · have hsc := scalarTimeClamp_value d.T hT.le w.2 ⟨hw.1.le, hw.2⟩
        have hu : ‖w.1 t₀‖ < ((n+1 : ℕ) : ℝ) := by
          by_contra! h
          have heq : χ n w.1 = t₀ := planarPathExit_zero_of_initial_ge d.T hT.le _ w.1 h
          have hx := hs.trans (show (L w.1).val ≤ (χ n w.1).val from min_le_right _ _)
          rw [heq] at hx
          exact (not_le_of_gt hw.1) hx
        have hb := planarPathExit_stopped_norm_le d.T hT.le _ w.1 hu (scalarTimeClamp d.T hT.le w.2)
        have hle : scalarTimeClamp d.T hT.le w.2 ≤ χ n w.1 := by
          change (scalarTimeClamp d.T hT.le w.2).val ≤ _
          rw [hsc]
          exact hs.trans (show (L w.1).val ≤ (χ n w.1).val from min_le_right _ _)
        rw [min_eq_left hle] at hb
        have hh : G w.2 w.1 ≤ Real.exp ((n+1 : ℕ) : ℝ) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans ((norm_fst_le _).trans hb))
        change (G w.2 w.1 * F w.2 w.1)^2 * θ w.2 w.1 ≤ _
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hh 2)
          (mul_nonneg (sq_nonneg _) (hθn _ _))
      · have hz : θ w.2 w.1 = 0 := indicator_of_notMem (show w.2 ∉ Iic (L w.1).val from hs) _
        simp [hz]
    have hSQχ : Martingale (fun t u => X (min t (χ n u)) u * X (min t (χ n u)) u -
        d.bracketDensityPrimitive α (min t (χ n u)) u) ℱ μ := by
      simpa only [χ, X, S, e, ContinuousMap.coe_mk, hαeq, Q, pow_two] using
        (P.covarianceLaw.stopped_exponential_price_bracket (n+1)).2
    have hSMχ : Martingale (fun t u => X (min t (χ n u)) u * V (min t (χ n u)) u -
        d.bracketDensityPrimitive γ (min t (χ n u)) u) ℱ μ := by
      simpa only [χ, X, S, e, V, ContinuousMap.coe_mk, hγeq] using
        P.covarianceLaw.stopped_exponential_price_cross (n+1)
    have hατ (r u) : d.stoppedBracketDensity α L r u = (E r u)^2 * θ r u := by
      by_cases hr : r ∈ Iic (L u).val <;> simp [α, θ, stoppedBracketDensity, hr]
    have hγτ (r u) : d.stoppedBracketDensity γ L r u = G r u * (F r u)^2 * θ r u := by
      by_cases hr : r ∈ Iic (L u).val <;> simp [γ, θ, stoppedBracketDensity, hr]
    have hSq := d.continuous_cross_compensator_smaller_stop hT μ ℱ hcomplete X X α hSa hSa
      hXa hXa hαm hαi (χ n) L (hτ n) (fun _ => min_le_right _ _) hSQχ
    have hCross0 := d.continuous_cross_compensator_smaller_stop hT μ ℱ hcomplete X V γ
      hSa (P.covarianceLaw.coordinate_adapted 0) hXa hva hγm hγi (χ n) L (hτ n)
      (fun _ => min_le_right _ _) hSMχ
    have hSq' : Martingale (fun t u => (Xs t u)^2 -
        d.bracketDensityPrimitive (fun r u => (E r u)^2 * θ r u) t u) ℱ μ := by
      simpa only [Xs, pow_two, bracketDensityPrimitive, hατ] using hSq
    have hCross : Martingale (fun t u => Xs t u * Ms t u -
        d.bracketDensityPrimitive (fun r u => G r u * (F r u)^2 * θ r u) t u) ℱ μ := by
      have hCross₁ : Martingale (fun t u => Xs t u * V (min t (L u)) u -
          d.bracketDensityPrimitive (fun r u => G r u * (F r u)^2 * θ r u) t u) ℱ μ := by
        simpa only [Xs, bracketDensityPrimitive, hγτ] using hCross0
      have hVa : StronglyAdapted ℱ (fun t u => V (min t (L u)) u) := by
        convert (P.covarianceLaw.coordinate_adapted 0).stoppedProcess hva (hτ n) using 1
        funext t u
        unfold stoppedProcess
        rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      have hCa (t) : StronglyMeasurable[ℱ t] (d.bracketDensityPrimitive
          (fun r u => G r u * (F r u)^2 * θ r u) t) := by
        convert ((hSM.stronglyAdapted t).mul (hVa t)).sub (hCross₁.stronglyAdapted t) using 1
        funext u
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        ring
      apply hCross₁.congr (fun t => ((hSM.stronglyAdapted t).mul (hMM.stronglyAdapted t)).sub (hCa t))
      exact fun t => hVM.mono (fun u hu => by
        dsimp only [Pi.mul_apply, Pi.sub_apply, Ms]
        exact congrArg (fun y => Xs t u * y -
          d.bracketDensityPrimitive (fun r u => G r u * (F r u)^2 * θ r u) t u) (hu (min t (L u))))
    exact d.finiteBracketIntegral_of_scaled_compensators hT μ ℱ hcomplete Ws Ms Xs k e θ
      hWM hMM hSM (fun u => (hWa u).comp (continuous_id.min continuous_const))
      (fun u => (P.priceIntegral u).continuous.comp (continuous_id.min continuous_const))
      (fun u => (hXa u).comp (continuous_id.min continuous_const))
      (P.priceBrownian.zero_ae.mono (fun u hu => by
        change W (min ⊥ (L u)) u = 0
        rw [min_eq_left bot_le]; exact hu))
      (ae_of_all _ (fun u => by change X (min ⊥ (L u)) u = 0; rw [min_eq_left bot_le]; exact hX0 u))
      hW2 hS2 hk he hkn hθm hθi (ae_of_all _ (fun _ => hθn _ _)) hWQ hMI hEi' hSq' hCross
  · have hSqχ : Martingale (fun t u => X (min t (χ n u)) u * X (min t (χ n u)) u -
        d.bracketDensityPrimitive α (min t (χ n u)) u) ℱ μ := by
      simpa only [χ, X, S, e, ContinuousMap.coe_mk, hαeq, Q, pow_two] using
        (P.covarianceLaw.stopped_exponential_price_bracket (n+1)).2
    have hSq := d.continuous_cross_compensator_smaller_stop hT μ ℱ hcomplete X X α hSa hSa
      hXa hXa hαm hαi (χ n) L (hτ n) (fun _ => min_le_right _ _) hSqχ
    have hατ (r u) : d.stoppedBracketDensity α L r u = (E r u)^2 * θ r u := by
      by_cases hr : r ∈ Iic (L u).val <;> simp [α, θ, stoppedBracketDensity, hr]
    simpa only [pow_two, bracketDensityPrimitive, hατ] using hSq

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
