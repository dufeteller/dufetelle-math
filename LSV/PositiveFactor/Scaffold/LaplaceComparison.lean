/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentEvolution
import LSV.PositiveFactor.Scaffold.ACComparison
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

private def nextProfile (p : ℝ[X]) : ℝ[X] := X * (p.derivative - p)

private def profile (p : ℝ[X]) (a d z : ℝ) : ℝ :=
  a * p.eval (d * Real.exp z) * Real.exp (-(d * Real.exp z))

private theorem profile_shift_linear (p q : ℝ[X]) (a b : ℝ) :
    nextProfile (C a * p + C b * q) =
      C a * nextProfile p + C b * nextProfile q := by
  simp only [nextProfile, derivative_add, derivative_mul, derivative_C, zero_mul,
    zero_add]
  ring

private theorem profile_value_linear (p q : ℝ[X]) (a b c d z : ℝ) :
    profile (C a * p + C b * q) c d z =
      a * profile p c d z + b * profile q c d z := by
  simp only [profile, eval_add, eval_mul, eval_C]
  ring

private theorem profile_spatial_derivative (p : ℝ[X]) (a d z : ℝ) :
    HasDerivAt (profile p a d) (profile (nextProfile p) a d z) z := by
  have hu := (Real.hasDerivAt_exp z).const_mul d
  convert (((p.hasDerivAt _).comp z hu).const_mul a).mul hu.neg.exp using 1
  · rfl
  · simp only [profile, nextProfile, eval_mul, eval_X, eval_sub, Function.comp_apply, Pi.neg_apply]
    ring

private theorem profile_time_derivative (p : ℝ[X]) (a d : ℝ → ℝ)
    (s z A B : ℝ) (ha : HasDerivAt a (A * a s) s) (hd : HasDerivAt d (B * d s) s) :
    HasDerivAt (fun t => profile p (a t) (d t) z)
      (A * profile p (a s) (d s) z + B * profile (nextProfile p) (a s) (d s) z) s := by
  have hu := hd.mul_const (Real.exp z)
  convert (ha.mul ((p.hasDerivAt _).comp s hu)).mul hu.neg.exp using 1
  · rfl
  · simp only [profile, nextProfile, eval_mul, eval_X, eval_sub, Function.comp_apply, Pi.neg_apply, Pi.mul_apply]
    ring

private theorem profile_smooth (p : ℝ[X]) (a d : ℝ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℝ => profile p a d w.2) := by
  have hp : ContDiff ℝ ∞ (fun x : ℝ => p.eval x) := by
    simpa [Polynomial.aeval_def] using (p.contDiff_aeval (𝕜 := ℝ) ∞)
  have he : ContDiff ℝ ∞ (fun w : ℝ × ℝ => d * Real.exp w.2) := by fun_prop
  exact (contDiff_const.mul (hp.comp he)).mul he.neg.exp

private theorem lifted_factor_partials (f g : ℝ → ℝ)
    (h : ∀ z, HasDerivAt f (g z) z) :
    partialX (fun w : ℝ × ℝ => f w.2) = 0 ∧
    partialY (fun w : ℝ × ℝ => f w.2) = fun w => g w.2 := by
  have hd (w : ℝ × ℝ) :=
    ((h w.2).hasFDerivAt.comp w hasFDerivAt_snd).fderiv
  constructor
  · funext w
    change fderiv ℝ (f ∘ Prod.snd) w (1, 0) = 0
    rw [hd]
    simp
  · funext w
    change fderiv ℝ (f ∘ Prod.snd) w (0, 1) = _
    rw [hd]
    simp

private theorem profile_jet (p : ℝ[X]) (a d : ℝ) (i : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w : ℝ × ℝ => profile p a d w.2) i z =
      (![profile p a d z.2, 0, profile (nextProfile p) a d z.2, 0, 0,
        profile (nextProfile (nextProfile p)) a d z.2] : Fin 6 → ℝ) i := by
  obtain ⟨hX, hY⟩ := lifted_factor_partials _ _ (profile_spatial_derivative p a d)
  have hYY := (lifted_factor_partials _ _ (profile_spatial_derivative (nextProfile p) a d)).2
  fin_cases i <;> simp [spatialTestJet, hX, hY, hYY, partialX, partialY]

private theorem profile_polynomial_bound (p : ℝ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → |p.eval x * Real.exp (-x)| ≤ B := by
  have h : Tendsto (fun x : ℝ => p.eval x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using p.tendsto_div_exp_atTop
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h) 1 zero_lt_one
  have hc : Continuous (fun x : ℝ => |p.eval x * Real.exp (-x)|) := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) R) hc.continuousOn
  refine ⟨max 1 K, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro x hx
  by_cases hxR : R ≤ x
  · have hh := hR x hxR
    rw [Real.dist_eq, sub_zero] at hh
    exact hh.le.trans (le_max_left _ _)
  · exact (hK ⟨x, ⟨hx, le_of_not_ge hxR⟩, rfl⟩).trans (le_max_right _ _)

private def jetPolynomial (p : ℝ[X]) (i : Fin 6) : ℝ[X] :=
  ![p, 0, nextProfile p, 0, 0, nextProfile (nextProfile p)] i

private theorem profile_jet_polynomial (p : ℝ[X]) (a d : ℝ) (i : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w : ℝ × ℝ => profile p a d w.2) i z =
      profile (jetPolynomial p i) a d z.2 := by
  rw [profile_jet]
  fin_cases i <;> simp [jetPolynomial, profile]

private theorem profile_rate_jet (p : ℝ[X]) (a d L R : ℝ) (i : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w : ℝ × ℝ => profile (C L * p + C R * nextProfile p) a d w.2) i z =
      L * profile (jetPolynomial p i) a d z.2 +
      R * profile (nextProfile (jetPolynomial p i)) a d z.2 := by
  rw [profile_jet_polynomial]
  have h : jetPolynomial (C L * p + C R * nextProfile p) i =
      C L * jetPolynomial p i + C R * nextProfile (jetPolynomial p i) := by
    have hzero : nextProfile (0 : ℝ[X]) = 0 := by simp [nextProfile]
    fin_cases i <;> simp [jetPolynomial, profile_shift_linear, hzero]
  rw [h, profile_value_linear]

private theorem profile_joint_measurable (p : ℝ[X]) {a d : ℝ → ℝ}
    (ha : Measurable a) (hd : Measurable d) :
    Measurable (fun w : ℝ × (ℝ × ℝ) => profile p (a w.1) (d w.1) w.2.2) := by
  have hu : Measurable (fun w : ℝ × (ℝ × ℝ) => d w.1 * Real.exp w.2.2) :=
    (hd.comp measurable_fst).mul measurable_snd.snd.exp
  exact ((ha.comp measurable_fst).mul (p.continuous.measurable.comp hu)).mul hu.neg.exp

private theorem profile_bound_of (p : ℝ[X]) {B a d : ℝ}
    (hB : ∀ x : ℝ, 0 ≤ x → |p.eval x * Real.exp (-x)| ≤ B)
    (ha : |a| ≤ 1) (hd : 0 ≤ d) (z : ℝ) : |profile p a d z| ≤ B := by
  rw [profile, mul_assoc, abs_mul]
  exact ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)).trans
    (hB _ (mul_nonneg hd (Real.exp_pos _).le))

/-- The temporal primitive of a profile and all its spatial jets. -/
private def profileAC (T : ℝ) (p : ℝ[X]) (a d L R : ℝ → ℝ)
    (haM : Measurable a) (hdM : Measurable d) (hLM : Measurable L) (hRM : Measurable R)
    (K : ℝ) (hK : 0 ≤ K) (hLR : ∀ s ∈ Icc 0 T, |L s| + |R s| ≤ K)
    (ha : ∀ s ∈ Icc 0 T, |a s| ≤ 1) (hd : ∀ s ∈ Icc 0 T, 0 ≤ d s)
    (haD : ∀ s ∈ Icc 0 T, HasDerivAt a (L s * a s) s)
    (hdD : ∀ s ∈ Icc 0 T, HasDerivAt d (R s * d s) s) :
    SpatialACFluxTest T := by
  classical
  let test := fun w : ℝ × (ℝ × ℝ) => profile p (a w.1) (d w.1) w.2.2
  let rate := fun w : ℝ × (ℝ × ℝ) =>
    profile (C (L w.1) * p + C (R w.1) * nextProfile p) (a w.1) (d w.1) w.2.2
  let testJet := fun (i : Fin 6) (w : ℝ × (ℝ × ℝ)) => spatialTestJet (fun z => test (w.1,z)) i w.2
  let rateJet := fun (i : Fin 6) (w : ℝ × (ℝ × ℝ)) => spatialTestJet (fun z => rate (w.1,z)) i w.2
  have eT (i : Fin 6) (w : ℝ × (ℝ × ℝ)) :
      testJet i w = profile (jetPolynomial p i) (a w.1) (d w.1) w.2.2 :=
    profile_jet_polynomial p (a w.1) (d w.1) i w.2
  have eR (i : Fin 6) (w : ℝ × (ℝ × ℝ)) :
      rateJet i w = L w.1 * profile (jetPolynomial p i) (a w.1) (d w.1) w.2.2 +
        R w.1 * profile (nextProfile (jetPolynomial p i)) (a w.1) (d w.1) w.2.2 :=
    profile_rate_jet p (a w.1) (d w.1) (L w.1) (R w.1) i w.2
  have htM (i : Fin 6) : Measurable (testJet i) := by
    rw [show testJet i = _ from funext (eT i)]
    exact profile_joint_measurable (jetPolynomial p i) haM hdM
  have hrM (i : Fin 6) : Measurable (rateJet i) := by
    rw [show rateJet i = _ from funext (eR i)]
    exact ((hLM.comp measurable_fst).mul (profile_joint_measurable _ haM hdM)).add
      ((hRM.comp measurable_fst).mul (profile_joint_measurable _ haM hdM))
  choose B hB hb using fun i : Fin 6 => profile_polynomial_bound (jetPolynomial p i)
  choose D hD hd' using fun i : Fin 6 => profile_polynomial_bound (nextProfile (jetPolynomial p i))
  let M := ∑ i : Fin 6, (B i + D i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => add_nonneg (hB i) (hD i)
  have hBD (i : Fin 6) : B i + D i ≤ M :=
    Finset.single_le_sum (fun j _ => add_nonneg (hB j) (hD j)) (Finset.mem_univ i)
  have hb₀ (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin 6) (z : ℝ × ℝ) :
      |testJet i (s,z)| ≤ M := by
    rw [eT]
    exact (profile_bound_of _ (hb i) (ha s hs) (hd s hs) z.2).trans
      ((le_add_of_nonneg_right (hD i)).trans (hBD i))
  have hb₁ (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin 6) (z : ℝ × ℝ) :
      |rateJet i (s,z)| ≤ K * M := by
    rw [eR]
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    have hL : |L s| ≤ K := (le_add_of_nonneg_right (abs_nonneg _)).trans (hLR s hs)
    have hR : |R s| ≤ K := (le_add_of_nonneg_left (abs_nonneg _)).trans (hLR s hs)
    calc
      _ ≤ K * B i + K * D i := add_le_add
        (mul_le_mul hL (profile_bound_of _ (hb i) (ha s hs) (hd s hs) z.2) (abs_nonneg _) hK)
        (mul_le_mul hR (profile_bound_of _ (hd' i) (ha s hs) (hd s hs) z.2) (abs_nonneg _) hK)
      _ = K * (B i + D i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBD i) hK
  refine {
    test := test
    rate := rate
    test_smooth := fun s _ => profile_smooth p (a s) (d s)
    rate_smooth := fun s _ => profile_smooth (C (L s) * p + C (R s) * nextProfile p) (a s) (d s)
    test_jet_measurable := htM
    rate_jet_measurable := hrM
    bound := M + K * M
    bound_nonnegative := add_nonneg hM (mul_nonneg hK hM)
    test_bound := fun s hs i z => (hb₀ s hs i z).trans (le_add_of_nonneg_right (mul_nonneg hK hM))
    rate_bound := fun s hs i z => (hb₁ s hs i z).trans (le_add_of_nonneg_left hM)
    primitive := ?_
  }
  intro t ht i z
  change testJet i (t,z) = testJet i (0,z) + ∫ s in 0..t, rateJet i (s,z)
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => testJet i (u,z)) (rateJet i (s,z)) s := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [eT, eR]
    exact profile_time_derivative (jetPolynomial p i) a d s z.2 (L s) (R s)
      (haD s hsT) (hdD s hsT)
  have hi : IntervalIntegrable (fun s => rateJet i (s,z)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine (integrable_const (K * M)).mono' (((hrM i).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs] using
      hb₁ s ⟨hs.1.le, hs.2.trans ht.2⟩ i z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s ⟨hs.1.le, hs.2.le⟩) hi]
  ring


private def backwardScale (P : CIRParameters) (T freq s : ℝ) : ℝ :=
  cirD P.kappa P.xi freq (T - s)

private def backwardAmplitude (P : CIRParameters) (T freq s : ℝ) : ℝ :=
  Real.exp (-P.nu * Real.log (cirQ P.kappa P.xi freq (T - s)))

private def amplitudeRate (P : CIRParameters) (T freq s : ℝ) : ℝ :=
  P.nu * P.xi ^ 2 * backwardScale P T freq s / 2

private def scaleRate (P : CIRParameters) (T freq s : ℝ) : ℝ :=
  P.kappa + P.xi ^ 2 * backwardScale P T freq s / 2

private theorem backward_scale_bounds (P : CIRParameters) (T freq s : ℝ)
    (hf : 0 ≤ freq) (hs : s ∈ Icc 0 T) :
    0 ≤ backwardScale P T freq s ∧ backwardScale P T freq s ≤ freq := by
  have ht := sub_nonneg.mpr hs.2
  have hQ : 1 ≤ cirQ P.kappa P.xi freq (T - s) := by
    unfold cirQ
    exact le_add_of_nonneg_right
      (mul_nonneg (cirC_nonnegative P.kappa P.xi _ P.kappa_pos ht) hf)
  have he : Real.exp (-P.kappa * (T - s)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.kappa_pos.le) ht)
  unfold backwardScale cirD cirN
  have hN : 0 ≤ freq * Real.exp (-P.kappa * (T - s)) :=
    mul_nonneg hf (Real.exp_pos _).le
  exact ⟨div_nonneg hN (zero_le_one.trans hQ),
    (div_le_self hN hQ).trans (mul_le_of_le_one_right hf he)⟩

private theorem backward_amplitude_bound (P : CIRParameters) (T freq s : ℝ)
    (hf : 0 ≤ freq) (hs : s ∈ Icc 0 T) :
    |backwardAmplitude P T freq s| ≤ 1 := by
  unfold backwardAmplitude
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (zero_lt_one.trans P.one_lt_nu).le
  · apply Real.log_nonneg
    unfold cirQ
    exact le_add_of_nonneg_right
      (mul_nonneg (cirC_nonnegative P.kappa P.xi _ P.kappa_pos (sub_nonneg.mpr hs.2)) hf)

private theorem backward_derivatives (P : CIRParameters) (T freq s : ℝ)
    (hf : 0 ≤ freq) (hs : s ∈ Icc 0 T) :
    HasDerivAt (backwardAmplitude P T freq)
      (amplitudeRate P T freq s * backwardAmplitude P T freq s) s ∧
    HasDerivAt (backwardScale P T freq)
      (scaleRate P T freq s * backwardScale P T freq s) s := by
  have ht := sub_nonneg.mpr hs.2
  have hQ := cirQ_positive P.kappa P.xi freq (T - s) P.kappa_pos hf ht
  have hrev : HasDerivAt (fun u : ℝ => T - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub T
  have hD := (cirD_derivative P.kappa P.xi freq (T - s) P.kappa_pos hf ht).comp s hrev
  have hQlog := (cirQ_derivative P.kappa P.xi freq (T - s) P.kappa_pos).log hQ.ne'
  have hA := (hQlog.const_mul (-P.nu)).exp.comp s hrev
  constructor
  · convert hA using 1
    · rfl
    change amplitudeRate P T freq s * backwardAmplitude P T freq s =
      (backwardAmplitude P T freq s *
        (-P.nu * (P.xi ^ 2 * cirN P.kappa freq (T - s) / 2 /
          cirQ P.kappa P.xi freq (T - s)))) * -1
    unfold amplitudeRate backwardScale cirD
    ring
  · convert hD using 1
    · rfl
    unfold scaleRate backwardScale
    ring

private def backwardTest (P : CIRParameters) (T freq : ℝ) (hf : 0 ≤ freq) :
    SpatialACFluxTest T := by
  have ha : Measurable (backwardAmplitude P T freq) := by
    unfold backwardAmplitude cirQ cirC
    fun_prop
  have hd : Measurable (backwardScale P T freq) := by
    unfold backwardScale cirD cirQ cirC cirN
    fun_prop
  have hL : Measurable (amplitudeRate P T freq) := by unfold amplitudeRate; fun_prop
  have hR : Measurable (scaleRate P T freq) := by unfold scaleRate; fun_prop
  have hν := (zero_lt_one.trans P.one_lt_nu).le
  let K := P.kappa + (P.nu + 1) * (P.xi ^ 2 * freq / 2)
  have hk := P.kappa_pos
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      |amplitudeRate P T freq s| + |scaleRate P T freq s| ≤ K := by
    obtain ⟨hpos, hle⟩ := backward_scale_bounds P T freq s hf hs
    unfold amplitudeRate scaleRate
    rw [abs_of_nonneg (show 0 ≤ P.nu * P.xi ^ 2 * backwardScale P T freq s / 2 by positivity),
      abs_of_nonneg (show 0 ≤ P.kappa + P.xi ^ 2 * backwardScale P T freq s / 2 by positivity)]
    dsimp [K]
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (P.nu + 1) * P.xi ^ 2 / 2 by positivity)
    linarith only [hmul]
  exact profileAC T 1 (backwardAmplitude P T freq) (backwardScale P T freq)
    (amplitudeRate P T freq) (scaleRate P T freq) ha hd hL hR K hK hb
    (fun s hs => backward_amplitude_bound P T freq s hf hs)
    (fun s hs => (backward_scale_bounds P T freq s hf hs).1)
    (fun s hs => (backward_derivatives P T freq s hf hs).1)
    (fun s hs => (backward_derivatives P T freq s hf hs).2)

private theorem backward_test_value (P : CIRParameters) (T freq s : ℝ) (hf : 0 ≤ freq)
    (z : ℝ × ℝ) :
    (backwardTest P T freq hf).test (s,z) =
      cirPhi P.kappa P.xi P.nu freq (T - s) (Real.exp z.2) := by
  change profile 1 (backwardAmplitude P T freq s) (backwardScale P T freq s) z.2 = _
  simp [profile, backwardAmplitude, backwardScale, cirPhi, sub_eq_add_neg, Real.exp_add]

private theorem backward_test_rate (P : CIRParameters) (T freq s : ℝ) (hf : 0 ≤ freq)
    (hs : s ∈ Icc 0 T) (z : ℝ × ℝ) :
    let y := Real.exp z.2
    let D := cirD P.kappa P.xi freq (T - s)
    let F := cirPhi P.kappa P.xi P.nu freq (T - s) y
    (backwardTest P T freq hf).rate (s,z) =
      -(P.kappa * (P.theta - y) * (-D * F) + P.xi ^ 2 * y / 2 * (D ^ 2 * F)) := by
  intro y D F
  let Φ := backwardTest P T freq hf
  obtain ⟨ha, hd⟩ := backward_derivatives P T freq s hf hs
  have hrate : HasDerivAt (fun u => Φ.test (u,z)) (Φ.rate (s,z)) s := by
    change HasDerivAt (fun u =>
      profile 1 (backwardAmplitude P T freq u) (backwardScale P T freq u) z.2)
      (profile (C (amplitudeRate P T freq s) * 1 + C (scaleRate P T freq s) * nextProfile 1)
        (backwardAmplitude P T freq s) (backwardScale P T freq s) z.2) s
    rw [profile_value_linear]
    exact profile_time_derivative 1 _ _ s z.2 _ _ ha hd
  have hrev : HasDerivAt (fun u : ℝ => T - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub T
  have hφ := (cirPhi_derivative_time P.kappa P.theta P.xi P.nu freq (T-s) y
    P.kappa_pos hf (sub_nonneg.mpr hs.2) P.nu_scale).comp s hrev
  have hEq : (fun u => Φ.test (u,z)) =
      (fun r => cirPhi P.kappa P.xi P.nu freq r y) ∘ (fun u : ℝ => T - u) := by
    funext u
    exact backward_test_value P T freq u hf z
  rw [hEq] at hrate
  simpa only [mul_neg_one] using hrate.unique hφ

/-- For factor-only tests the physical drift and variance are those induced
by the original log coefficients; no assumptions on price or rho. -/
theorem physical_factor_generator (d : OriginalLSVCoefficientValues)
    (p : ℝ × (ℝ × ℝ) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) (t x z : ℝ) :
    d.wholeSpaceGenerator p (fun w : ℝ × ℝ => f (Real.exp w.2)) (t,(x,z)) =
      (Real.exp z * (d.b (t,z) + d.eta (t,z)^2/2)) * deriv f (Real.exp z) +
      (Real.exp z)^2 * d.eta (t,z)^2/2 * deriv (deriv f) (Real.exp z) :=
  LSV.physical_factor_generator d p f hf hf' t x z

/-- P here is ONLY an auxiliary affine test. The two inequalities follow
from P1/P2 for the actual regularized coefficients. No CIR law is assumed. -/
theorem curve_laplace_comparison
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (C : d.WholeSpaceDensityCurve hT lam hlam μ)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C)
    (P : CIRParameters)
    (hb : ∀ t ∈ Icc 0 d.T, ∀ z : ℝ,
      P.kappa * (P.theta - Real.exp z) ≤ Real.exp z * (d.b (t,z) + d.eta (t,z)^2/2))
    (hv : ∀ t ∈ Icc 0 d.T, ∀ z : ℝ,
      (Real.exp z)^2 * d.eta (t,z)^2 ≤ P.xi^2 * Real.exp z)
    (R freq : ℝ) (hR : R ∈ Icc 0 d.T) (hf : 0 ≤ freq) :
    (∫ z, Real.exp (-freq * Real.exp z.2) ∂(C.law R : Measure (ℝ × ℝ))) ≤
      ∫ z, cirPhi P.kappa P.xi P.nu freq R (Real.exp z.2) ∂(μ : Measure (ℝ × ℝ)) := by
  let Φ := backwardTest P R freq hf
  have hres (t : ℝ) (ht : t ∈ Icc 0 R) (z : ℝ × ℝ) :
      Φ.rate (t,z) + d.wholeSpaceGenerator C.density (fun w => Φ.test (t,w)) (t,z) ≤ 0 := by
    let f := cirPhi P.kappa P.xi P.nu freq (R-t)
    let D := cirD P.kappa P.xi freq (R-t)
    have hD : 0 ≤ D := (backward_scale_bounds P R freq t hf ht).1
    have hF : 0 ≤ f (Real.exp z.2) := cirPhi_nonnegative _ _ _ _ _ _
    have h1 : deriv f = fun y => -D * f y :=
      funext fun y => (cirPhi_derivative_y P.kappa P.xi P.nu freq (R-t) y).deriv
    have h2 (y : ℝ) : HasDerivAt (deriv f) (D^2*f y) y := by
      rw [h1]
      exact cirPhi_second_y P.kappa P.xi P.nu freq (R-t) y
    have htest : (fun w => Φ.test (t,w)) = (fun w : ℝ × ℝ => f (Real.exp w.2)) :=
      funext (backward_test_value P R freq t hf)
    rw [htest]
    have hg := physical_factor_generator d C.density f
      (fun y _ => (cirPhi_derivative_y P.kappa P.xi P.nu freq (R-t) y).differentiableAt)
      (fun y _ => (h2 y).differentiableAt) t z.1 z.2
    rw [Prod.mk.eta] at hg
    rw [hg, (h2 (Real.exp z.2)).deriv, h1]
    have htT : t ∈ Icc 0 d.T := ⟨ht.1,ht.2.trans hR.2⟩
    have hlow := mul_le_mul_of_nonpos_right (hb t htT z.2)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) hF)
    have hhigh := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hv t htT z.2) (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (sq_nonneg D) hF)
    have hr := backward_test_rate P R freq t hf ht z
    change Φ.rate (t,z) = -(P.kappa*(P.theta-Real.exp z.2)*(-D*f (Real.exp z.2))+
      P.xi^2*Real.exp z.2/2*(D^2*f (Real.exp z.2))) at hr
    rw [hr]
    linarith only [hlow,hhigh]
  have h := curve_AC_subsolution C H R hR Φ hres
  have hEnd : (fun z : ℝ × ℝ => Φ.test (R,z)) = fun z => Real.exp (-freq * Real.exp z.2) := by
    funext z
    change (backwardTest P R freq hf).test (R,z) = _
    rw [backward_test_value P R freq R hf, sub_self, cirPhi_initial]
  have hStart : (fun z : ℝ × ℝ => Φ.test (0,z)) =
      fun z => cirPhi P.kappa P.xi P.nu freq R (Real.exp z.2) := by
    funext z
    change (backwardTest P R freq hf).test (0,z) = _
    rw [backward_test_value P R freq 0 hf, sub_zero]
  rw [hEnd,hStart] at h
  exact h

end
end LSV.PositiveFactor.Scaffold
