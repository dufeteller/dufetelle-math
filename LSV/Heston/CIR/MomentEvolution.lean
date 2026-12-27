/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.CalibratedLaws
import LSV.Heston.CIR.Generator
import LSV.Heston.CIR.LaplaceEvolution
import LSV.Classical.WholeSpaceUniformGaussianMoment
import LSV.Classical.WholeSpaceACTestEquation
import LSV.ScalarBoundedTestApproximation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! Factor moment evolution for the selected fixed-index G0 law. -/

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators

set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

/-- Dimension parameter in the affine CIR transform. -/
def CIRParameters.nu (P : CIRParameters) : ℝ :=
  2 * P.kappa * P.theta / P.xi ^ 2

theorem CIRParameters.one_lt_nu (P : CIRParameters) : 1 < P.nu := by
  unfold CIRParameters.nu
  exact (lt_div_iff₀ (sq_pos_of_pos P.xi_pos)).2 (by simpa only [one_mul] using P.feller)

theorem CIRParameters.nu_scale (P : CIRParameters) :
    P.nu * P.xi ^ 2 / 2 = P.kappa * P.theta := by
  unfold CIRParameters.nu
  field_simp [P.xi_pos.ne']

/-- Exponential moments of the log factor for a fixed approximation.
The constant may depend on the outer approximation index. -/
theorem fixed_approximation_factor_exponential_moment
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (c * z.2)) (G.curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (c * z.2) ∂(G.curve.law t : Measure (ℝ × ℝ))) ≤ B := by
  let I := initial_log_approximation μ hpos
  have hi := I.gaussian n 2 (by norm_num)
  rw [I.actual n] at hi
  obtain ⟨k, B, hk, hB, h⟩ :=
    G.curve.uniform_factor_gaussian_moment (by norm_num) (by
      simpa only [mul_one] using hi)
  let C := Real.exp (c ^ 2 / (4 * k))
  refine ⟨C * B, mul_nonneg (Real.exp_pos _).le hB, ?_⟩
  intro t ht
  obtain ⟨hGi, hGB⟩ := h t ht
  have hdom (z : ℝ × ℝ) : Real.exp (c * z.2) ≤ C * Real.exp (k * z.2 ^ 2) := by
    rw [show C * Real.exp (k * z.2 ^ 2) = Real.exp (k * z.2 ^ 2 + c ^ 2 / (4 * k)) by
      simp [C, Real.exp_add, mul_comm]]
    exact Real.exp_le_exp.mpr (linear_gaussian_exponent c z.2 k hk)
  have hc : Integrable (fun z : ℝ × ℝ => C * Real.exp (k * z.2 ^ 2))
      (G.curve.law t : Measure (ℝ × ℝ)) := hGi.const_mul C
  have hci : Integrable (fun z : ℝ × ℝ => Real.exp (c * z.2)) (G.curve.law t : Measure (ℝ × ℝ)) := by
    apply hc.mono' (by fun_prop)
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hdom z)
  refine ⟨hci, (integral_mono hci hc hdom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hGB (Real.exp_pos _).le

/-- The same fixed-index envelope on the exact occupation measure. -/
theorem fixed_approximation_factor_exponential_occupation
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c : ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2))
      ((compactTimeMeasure A.T) ⊗ₘ narrowContinuousKernel G.curve.law G.curve.continuous) := by
  obtain ⟨B, hB, h⟩ := fixed_approximation_factor_exponential_moment G hpos c
  let K := narrowContinuousKernel G.curve.law G.curve.continuous
  let F := fun w : ℝ × (ℝ × ℝ) => Real.exp (c * w.2.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine (Measure.integrable_compProd_iff hF.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
      with t ht
    exact (h t ht).1
  · have hm : Measurable (fun t => ∫ z, ‖F (t,z)‖ ∂(K t)) :=
      hF.norm.stronglyMeasurable.integral_kernel_prod_right'.measurable
    refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))]
      with t ht
    change ‖∫ z, ‖Real.exp (c * z.2)‖ ∂(G.curve.law t : Measure (ℝ × ℝ))‖ ≤ B
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
    exact (h t ht).2


/-- Polynomial accompanying a logarithmic derivative of the damped kernel. -/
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

private def backwardDefect (P : CIRParameters) (n : ℕ) (T freq s z : ℝ) : ℝ :=
  let y := Real.exp z
  let D := backwardScale P T freq s
  P.xi ^ 2 * epsilon n * y / (2 * (y + epsilon n)) * (D ^ 2 *
    cirPhi P.kappa P.xi P.nu freq (T - s) y)

private theorem backward_defect_bounds (P : CIRParameters) (n : ℕ) (T freq s z : ℝ)
    (hf : 0 ≤ freq) (hs : s ∈ Icc 0 T) :
    0 ≤ backwardDefect P n T freq s z ∧
    backwardDefect P n T freq s z ≤ P.xi ^ 2 * epsilon n * freq ^ 2 / 2 := by
  let y := Real.exp z
  let D := backwardScale P T freq s
  let F := cirPhi P.kappa P.xi P.nu freq (T - s) y
  have he := epsilon_pos n
  have hy : 0 < y := Real.exp_pos _
  obtain ⟨hD, hDf⟩ := backward_scale_bounds P T freq s hf hs
  have hb : 0 ≤ F ∧ F ≤ 1 := by
    have hq : 1 ≤ cirQ P.kappa P.xi freq (T - s) := by
      unfold cirQ
      exact le_add_of_nonneg_right
        (mul_nonneg (cirC_nonnegative P.kappa P.xi _ P.kappa_pos (sub_nonneg.mpr hs.2)) hf)
    refine ⟨Real.exp_nonneg _, ?_⟩
    change Real.exp (-P.nu * Real.log (cirQ P.kappa P.xi freq (T - s)) - D*y) ≤ 1
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hν := (zero_lt_one.trans P.one_lt_nu).le
    linarith only [mul_nonneg hν (Real.log_nonneg hq), mul_nonneg hD hy.le]
  have hK : 0 ≤ P.xi ^ 2 * epsilon n / 2 := by positivity
  have hfrac : y / (y + epsilon n) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right he.le)
    (by positivity)
  have hc : P.xi ^ 2 * epsilon n * y / (2 * (y + epsilon n)) ≤ P.xi ^ 2 * epsilon n / 2 := by
    calc
      _ = (P.xi ^ 2 * epsilon n / 2) * (y / (y + epsilon n)) := by
        field_simp [(add_pos hy he).ne']
      _ ≤ _ := mul_le_of_le_one_right hK hfrac
  change 0 ≤ (P.xi ^ 2 * epsilon n * y / (2 * (y + epsilon n))) * (D ^ 2 * F) ∧
    (P.xi ^ 2 * epsilon n * y / (2 * (y + epsilon n))) * (D ^ 2 * F) ≤ _
  have hDF : 0 ≤ D ^ 2 * F := mul_nonneg (sq_nonneg D) hb.1
  refine ⟨mul_nonneg (by positivity) hDF, ?_⟩
  have hDf2 : D ^ 2 ≤ freq ^ 2 := pow_le_pow_left₀ hD hDf 2
  calc
    _ ≤ (P.xi ^ 2 * epsilon n / 2) * freq ^ 2 :=
      mul_le_mul hc ((mul_le_of_le_one_right (sq_nonneg D) hb.2).trans hDf2) hDF hK
    _ = _ := by ring

private theorem backward_residual (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (T freq s : ℝ) (hf : 0 ≤ freq)
    (hs : s ∈ Icc 0 T) (z : ℝ × ℝ) :
    let Φ := backwardTest P T freq hf
    Φ.rate (s,z) + (regularized_coefficients A P n).wholeSpaceGenerator p
      (fun w => Φ.test (s,w)) (s,z) = -backwardDefect P n T freq s z.2 := by
  intro Φ
  let f := cirPhi P.kappa P.xi P.nu freq (T - s)
  let D := backwardScale P T freq s
  have h1 : deriv f = fun y => -D * f y :=
    funext fun y => (cirPhi_derivative_y P.kappa P.xi P.nu freq (T - s) y).deriv
  have h2 (y : ℝ) : HasDerivAt (deriv f) (D ^ 2 * f y) y := by
    rw [h1]
    exact cirPhi_second_y P.kappa P.xi P.nu freq (T - s) y
  have hf1 (y : ℝ) (_ : 0 < y) : DifferentiableAt ℝ f y :=
    (cirPhi_derivative_y P.kappa P.xi P.nu freq (T - s) y).differentiableAt
  have htest : (fun w => Φ.test (s,w)) = (fun w : ℝ × ℝ => f (Real.exp w.2)) :=
    funext (backward_test_value P T freq s hf)
  rw [htest]
  have hg := regularized_cir_generator A P n p f hf1
    (fun y _ => (h2 y).differentiableAt) s z.1 z.2
  rw [Prod.mk.eta] at hg
  rw [hg, (h2 (Real.exp z.2)).deriv, h1]
  rw [backward_test_rate P T freq s hf hs z]
  simp only [backwardDefect, D, backwardScale, f]
  have he : Real.exp z.2 + epsilon n ≠ 0 := (add_pos (Real.exp_pos _) (epsilon_pos n)).ne'
  field_simp [he]
  ring

/-- The selected regularized law is dominated in Laplace order by the affine
CIR transform of its actual initial factor law. -/
theorem cir_laplace_evolution
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (R freq : ℝ) (hR : R ∈ Icc 0 A.T) (hf : 0 ≤ freq) :
    (∫ z, Real.exp (-freq * Real.exp z.2) ∂(G.curve.law R : Measure (ℝ × ℝ))) ≤
      ∫ z, cirPhi P.kappa P.xi P.nu freq R (Real.exp z.2)
        ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ)) := by
  let d := regularized_coefficients A P n
  let C := G.curve
  let H := G.fluxes
  let Φ := backwardTest P R freq hf
  let Tm := volume.restrict (Ioc 0 R)
  let rate := fun s : ℝ => ∫ z, Φ.rate (s,z) ∂(C.law s : Measure (ℝ × ℝ))
  let source := Φ.generatorSource (d.wholeSpaceGeneratorFluxVector C.density)
  have htime : Tm ≤ compactTimeMeasure d.T := by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le, hs.2.trans hR.2⟩
  have hΦm : Measurable Φ.rate := Φ.rate_jet_measurable 0
  have hRateM : Measurable rate :=
    (hΦm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := narrowContinuousKernel C.law C.continuous)).measurable
  have hRateBound (s : ℝ) (hs : s ∈ Icc 0 R) (z : ℝ × ℝ) :
      ‖Φ.rate (s,z)‖ ≤ Φ.bound := by
    rw [Real.norm_eq_abs]
    exact Φ.rate_bound s hs 0 z
  have hRateInt : Integrable rate Tm := by
    refine (integrable_const Φ.bound).mono' hRateM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := (C.law s : Measure (ℝ × ℝ)))
      (ae_of_all _ (hRateBound s ⟨hs.1.le, hs.2⟩))
    simpa [rate] using hnorm
  have hSourceInt : Integrable source Tm := by
    apply Φ.generatorSource_integrable
    intro i
    exact ((C.centered_generatorFluxes_tendsto H i).1).mono_measure
      (Measure.prod_mono htime le_rfl)
  have hRateIntAt (s : ℝ) (hs : s ∈ Icc 0 R) :
      Integrable (fun z => Φ.rate (s,z)) (C.law s : Measure (ℝ × ℝ)) :=
    (integrable_const Φ.bound).mono'
      (hΦm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hRateBound s hs))
  have hDefIntAt (s : ℝ) (hs : s ∈ Icc 0 R) :
      Integrable (fun z : ℝ × ℝ => backwardDefect P n R freq s z.2)
        (C.law s : Measure (ℝ × ℝ)) := by
    have hm : Measurable (fun z : ℝ × ℝ => backwardDefect P n R freq s z.2) := by
      unfold backwardDefect cirPhi
      fun_prop
    refine (integrable_const (P.xi ^ 2 * epsilon n * freq ^ 2 / 2)).mono'
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by
      obtain ⟨h0, hb⟩ := backward_defect_bounds P n R freq s z.2 hf hs
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using hb)
  have hSum : (fun s => rate s + source s) ≤ᵐ[Tm] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      (C.density_slices).filter_mono (ae_mono htime)] with s hs hrep
    have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2⟩
    have hsT : s ∈ Icc 0 d.T := ⟨hs.1.le, hs.2.trans hR.2⟩
    have hGen :
        source s = ∫ z, d.wholeSpaceGenerator C.density (fun w => Φ.test (s,w)) (s,z)
          ∂(C.law s : Measure (ℝ × ℝ)) := by
      rw [hrep, integral_withDensity_ofReal volume (fun z => C.density (s,z))
        (C.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ (fun z => C.nonnegative (s,z)))]
      change (∫ z, spatialFluxGeneratorPairing
        (d.wholeSpaceGeneratorFluxVector C.density) (fun w => Φ.test (s,w)) (s,z)) = _
      simp_rw [← d.wholeSpaceWeakGeneratorKernel_one]
      exact integral_congr_ae (ae_of_all _ (fun z => C.generatorKernel_eq_density H _ (s,z) hsT))
    have hE : (fun z => d.wholeSpaceGenerator C.density (fun w => Φ.test (s,w)) (s,z)) =
        (fun z => -(Φ.rate (s,z) + backwardDefect P n R freq s z.2)) := by
      funext z
      have hh := backward_residual A P n C.density R freq s hf hsR z
      change Φ.rate (s,z) + d.wholeSpaceGenerator C.density
        (fun w => Φ.test (s,w)) (s,z) = -backwardDefect P n R freq s z.2 at hh
      linarith only [hh]
    rw [hE, integral_neg, integral_add (hRateIntAt s hsR) (hDefIntAt s hsR)] at hGen
    change rate s + source s ≤ 0
    rw [hGen]
    have hn : 0 ≤ ∫ z, backwardDefect P n R freq s z.2 ∂(C.law s : Measure (ℝ × ℝ)) :=
      integral_nonneg (fun z => (backward_defect_bounds P n R freq s z.2 hf hsR).1)
    dsimp [rate]
    linarith only [hn]
  have hI : (∫ s, rate s ∂Tm) + (∫ s, source s ∂Tm) ≤ 0 := by
    rw [← integral_add hRateInt hSourceInt]
    exact integral_nonpos_of_ae hSum
  have he := C.law_equation_AC_within H R hR Φ
  simp only [intervalIntegral.integral_of_le hR.1] at he
  have he' : (∫ z, Φ.test (R,z) ∂(C.law R : Measure (ℝ × ℝ))) =
      (∫ z, Φ.test (0,z) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
      (∫ s, rate s ∂Tm) + (∫ s, source s ∂Tm) := he
  have hEnd : (fun z : ℝ × ℝ => Φ.test (R,z)) = fun z => Real.exp (-freq * Real.exp z.2) := by
    funext z
    change (backwardTest P R freq hf).test (R,z) = _
    rw [backward_test_value P R freq R hf, sub_self, cirPhi_initial]
  have hStart : (fun z : ℝ × ℝ => Φ.test (0,z)) =
      fun z => cirPhi P.kappa P.xi P.nu freq R (Real.exp z.2) := by
    funext z
    change (backwardTest P R freq hf).test (0,z) = _
    rw [backward_test_value P R freq 0 hf, sub_zero]
  rw [hEnd, hStart] at he'
  change (∫ z, Real.exp (-freq * Real.exp z.2) ∂(C.law R : Measure (ℝ × ℝ))) ≤ _
  linarith only [he', hI]

private theorem scalar_jet_lift (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin 6) (z : ℝ × ℝ) :
    spatialTestJet (fun w : ℝ × ℝ => f w.2) i z =
      (![f z.2, 0, deriv f z.2, 0, 0, deriv (deriv f) z.2] : Fin 6 → ℝ) i := by
  obtain ⟨hX, hY⟩ := lifted_factor_partials _ _
    (fun z => (hf.differentiable (by simp) z).hasDerivAt)
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hYY := (lifted_factor_partials _ _
    (fun z => (hf'.differentiable (by simp) z).hasDerivAt)).2
  fin_cases i <;> simp [spatialTestJet, hX, hY, hYY, partialX, partialY]

private def logFactorGenerator (d : OriginalLSVCoefficientValues)
    (f : ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  d.b (w.1,w.2.2) * deriv f w.2.2 +
    d.eta (w.1,w.2.2) ^ 2 / 2 * deriv (deriv f) w.2.2

private theorem logFactorGenerator_measurable (d : OriginalLSVCoefficientValues)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Measurable (logFactorGenerator d f) := by
  have h : Measurable (fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.deriv'
  exact ((d.b_measurable.comp h).mul (hf'.continuous.measurable.comp measurable_snd.snd)).add
    ((((d.eta_measurable.comp h).pow_const 2).div_const 2).mul
      (hf''.continuous.measurable.comp measurable_snd.snd))

private theorem logFactorGenerator_eq (d : OriginalLSVCoefficientValues) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) :
    d.wholeSpaceGenerator p (fun z => f z.2) w = logFactorGenerator d f w := by
  obtain ⟨hX, hY⟩ := lifted_factor_partials _ _
    (fun z => (hf.differentiable (by simp) z).hasDerivAt)
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hYY := (lifted_factor_partials _ _
    (fun z => (hf'.differentiable (by simp) z).hasDerivAt)).2
  unfold OriginalLSVCoefficientValues.wholeSpaceGenerator logFactorGenerator
  rw [hX, hY, hYY]
  simp [partialX, partialY]
  ring

private theorem factor_compact_test_evolution
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (t : ℝ) (ht : t ∈ Icc 0 A.T) :
    (∫ z, f z.2 ∂(G.curve.law t : Measure (ℝ × ℝ))) =
      (∫ z, f z.2 ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
      ∫ s in 0..t, ∫ z,
        logFactorGenerator (regularized_coefficients A P n) f (s,z)
        ∂(G.curve.law s : Measure (ℝ × ℝ)) := by
  let d := regularized_coefficients A P n
  let C := G.curve
  let φ := fun z : ℝ × ℝ => f z.2
  have hφ : ContDiff ℝ ∞ φ := hf.comp contDiff_snd
  have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hf'' : ContDiff ℝ ∞ (deriv (deriv f)) := hf'.deriv'
  obtain ⟨B₀, hB₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B₁, hB₁⟩ := hf'.continuous.bounded_above_of_compact_support hfc.deriv
  obtain ⟨B₂, hB₂⟩ := hf''.continuous.bounded_above_of_compact_support hfc.deriv.deriv
  let B := |B₀| + |B₁| + |B₂|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hj (i : Fin 6) (z : ℝ × ℝ) : |spatialTestJet φ i z| ≤ B := by
    change |spatialTestJet (fun w : ℝ × ℝ => f w.2) i z| ≤ B
    rw [scalar_jet_lift f hf]
    have h0 := (hB₀ z.2).trans (le_abs_self B₀)
    simp only [Real.norm_eq_abs] at h0
    have h1 := (hB₁ z.2).trans (le_abs_self B₁)
    simp only [Real.norm_eq_abs] at h1
    have h2 := (hB₂ z.2).trans (le_abs_self B₂)
    simp only [Real.norm_eq_abs] at h2
    fin_cases i <;> simp [B] <;> linarith [abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₂]
  have he := C.law_equation_bounded G.fluxes φ hφ B hB hj t ht
  change _ = _ + ∫ s in 0..t, ∫ z, d.wholeSpaceGenerator C.density (fun w => f w.2) (s,z)
      ∂(C.law s : Measure (ℝ × ℝ)) at he
  simp_rw [logFactorGenerator_eq d f hf] at he
  exact he

private theorem log_exp_derivatives (c : ℝ) :
    deriv (fun z : ℝ => Real.exp (c * z)) = (fun z => c * Real.exp (c * z)) ∧
    deriv (deriv (fun z : ℝ => Real.exp (c * z))) = (fun z => c ^ 2 * Real.exp (c * z)) := by
  have h (z : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (c * u))
      (Real.exp (c * z) * c) z := by
    simpa using ((hasDerivAt_id z).const_mul c).exp
  have h1 : deriv (fun z : ℝ => Real.exp (c * z)) = fun z => c * Real.exp (c * z) :=
    funext fun z => (h z).deriv.trans (mul_comm _ _)
  refine ⟨h1, ?_⟩
  rw [h1]
  funext z
  rw [((h z).const_mul c).deriv]
  ring

private theorem exponential_cutoff_jets (c : ℝ) :
    let f := fun z : ℝ => Real.exp (c * z)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j z,
      |scalarCutoffTest j f z| ≤ f z ∧
      |deriv (scalarCutoffTest j f) z| ≤ B * f z ∧
      |deriv (deriv (scalarCutoffTest j f)) z| ≤ B * f z := by
  intro f
  obtain ⟨h1,h2⟩ := log_exp_derivatives c
  obtain ⟨B₁, B₂, hB₁, hB₂, hχ⟩ := scalarTightnessCutoff_derivative_budgets
  let B := B₁ + |c| + B₂ + 2 * B₁ * |c| + c ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  refine ⟨B, hB, ?_⟩
  intro j z
  have h0 : |coefficientFactorCutoff j z| ≤ 1 := by
    rw [abs_of_nonneg (coefficientFactorCutoff j).nonneg]
    exact (coefficientFactorCutoff j).le_one
  have hj₁ : |deriv (coefficientFactorCutoff j) z| ≤ B₁ :=
    (hχ j z).1.trans (div_le_self hB₁ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hj₂ : |deriv (deriv (coefficientFactorCutoff j)) z| ≤ B₂ :=
    (hχ j z).2.trans (div_le_self hB₂ (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  have he : 0 ≤ f z := (Real.exp_pos _).le
  have ha₁ : |deriv f z| = |c| * f z := by
    change |deriv (fun z : ℝ => Real.exp (c*z)) z| = _
    rw [h1]
    simp only [abs_mul, f, abs_of_nonneg (Real.exp_pos _).le]
  have ha₂ : |deriv (deriv f) z| = c ^ 2 * f z := by
    change |deriv (deriv (fun z : ℝ => Real.exp (c*z))) z| = _
    rw [h2]
    simp only [abs_mul, f, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (Real.exp_pos _).le]
  refine ⟨?_, ?_, ?_⟩
  · change |coefficientFactorCutoff j z * f z| ≤ f z
    rw [abs_mul, abs_of_nonneg he]
    exact mul_le_of_le_one_left he h0
  · rw [scalarCutoffTest_deriv j f hf]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg he, ha₁]
    have hh := add_le_add (mul_le_mul_of_nonneg_right hj₁ he)
      (mul_le_of_le_one_left (mul_nonneg (abs_nonneg c) he) h0)
    apply hh.trans
    have hle : B₁ + |c| ≤ B := by dsimp [B]; nlinarith [mul_nonneg hB₁ (abs_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_right hle he]
  · rw [scalarCutoffTest_second_deriv j f hf]
    apply (abs_add_le ..).trans
    have hj₁' : 2 * |deriv (coefficientFactorCutoff j) z| ≤ 2 * B₁ :=
      mul_le_mul_of_nonneg_left hj₁ (by norm_num)
    calc
      _ ≤ (B₂ * f z + 2 * B₁ * (|c| * f z)) + c ^ 2 * f z := by
        apply add_le_add
        · apply (abs_add_le ..).trans
          simp only [abs_mul, abs_of_nonneg he, ha₁, show |(2 : ℝ)| = 2 by norm_num]
          exact add_le_add (mul_le_mul_of_nonneg_right hj₂ he)
            (mul_le_mul_of_nonneg_right hj₁' (mul_nonneg (abs_nonneg c) he))
        · rw [abs_mul, ha₂]
          exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) he) h0
      _ ≤ B * f z := by
        have hle : B₂ + 2 * B₁ * |c| + c ^ 2 ≤ B := by
          dsimp [B]
          linarith [abs_nonneg c]
        linarith only [mul_le_mul_of_nonneg_right hle he]

/-- The selected fixed-index law satisfies the integrated equation for every
real power of the physical factor, including negative powers. -/
theorem cir_log_power_evolution
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (c t : ℝ) (ht : t ∈ Icc 0 A.T) :
    let d := regularized_coefficients A P n
    let source := fun w : ℝ × (ℝ × ℝ) =>
      (d.b (w.1,w.2.2) * c + d.eta (w.1,w.2.2) ^ 2 / 2 * c ^ 2) *
        Real.exp (c * w.2.2)
    Integrable source ((volume.restrict (Ioc 0 t)) ⊗ₘ
      narrowContinuousKernel G.curve.law G.curve.continuous) ∧
    (∫ z, Real.exp (c * z.2) ∂(G.curve.law t : Measure (ℝ × ℝ))) =
      (∫ z, Real.exp (c * z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
      ∫ s in 0..t, ∫ z, source (s,z) ∂(G.curve.law s : Measure (ℝ × ℝ)) := by
  intro d source
  let C := G.curve
  let f := fun z : ℝ => Real.exp (c * z)
  let g := fun j : ℕ => scalarCutoffTest j f
  let K := narrowContinuousKernel C.law C.continuous
  let Ω := (volume.restrict (Ioc 0 t)) ⊗ₘ K
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hg (j : ℕ) := scalarCutoffTest_smooth_compact j f hf
  obtain ⟨B, hB, hcut⟩ := exponential_cutoff_jets c
  obtain ⟨h₁, h₂⟩ := log_exp_derivatives c
  have h₁' : deriv f = fun z => c * f z := h₁
  have h₂' : deriv (deriv f) = fun z => c ^ 2 * f z := h₂
  let M := B + |c| + c ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf0 : ∀ z, 0 ≤ f z := fun _ => (Real.exp_pos _).le
  have hBM : B ≤ M := by dsimp [M]; linarith [abs_nonneg c, sq_nonneg c]
  have hfj (j : ℕ) (z : ℝ) :
      |deriv (g j) z| ≤ M * f z ∧ |deriv (deriv (g j)) z| ≤ M * f z :=
    ⟨((hcut j z).2.1).trans (mul_le_mul_of_nonneg_right hBM (hf0 z)),
     ((hcut j z).2.2).trans (mul_le_mul_of_nonneg_right hBM (hf0 z))⟩
  have hfLim (z : ℝ) : |deriv f z| ≤ M * f z ∧ |deriv (deriv f) z| ≤ M * f z := by
    rw [h₂', h₁', abs_mul, abs_mul, abs_of_nonneg (hf0 z), abs_of_nonneg (sq_nonneg c)]
    exact ⟨mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [sq_nonneg c]) (hf0 z),
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [abs_nonneg c]) (hf0 z)⟩
  have hκ := P.kappa_pos
  have hθ := P.theta_pos
  have hε := epsilon_pos n
  let E := (P.xi / Real.sqrt (epsilon n)) ^ 2
  have hdom (v : ℝ → ℝ)
      (hv : ∀ z, |deriv v z| ≤ M * f z ∧ |deriv (deriv v) z| ≤ M * f z)
      (w : ℝ × (ℝ × ℝ)) :
      ‖logFactorGenerator d v w‖ ≤
        (P.kappa + E / 2) * M * f w.2.2 +
          P.kappa * P.theta * M * Real.exp ((c - 1) * w.2.2) := by
    let z := w.2.2
    let b := d.b (w.1,z)
    let e := d.eta (w.1,z)
    have hν : P.xi ^ 2 / 2 ≤ P.kappa * P.theta := by linarith [P.feller]
    have hb₀ : -P.kappa ≤ b :=
      regularized_drift_lower P.kappa P.theta P.xi (epsilon n) (Real.exp z) hν (Real.exp_pos _) hε
    have hb₁ : b ≤ P.kappa * P.theta * Real.exp (-z) := by
      have hh := regularized_drift_upper P.kappa P.theta P.xi (epsilon n)
        (Real.exp z) hκ.le (Real.exp_pos _) hε
      change regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z) ≤
        P.kappa * P.theta * Real.exp (-z)
      simpa only [Real.exp_neg, div_eq_mul_inv] using hh
    have hBnd : |b| ≤ P.kappa + P.kappa * P.theta * Real.exp (-z) := by
      apply abs_le.2
      have h := mul_nonneg (mul_nonneg hκ.le hθ.le) (Real.exp_nonneg (-z))
      exact ⟨by linarith, by linarith⟩
    have he : e ^ 2 ≤ E := pow_le_pow_left₀
      (regularized_eta_positive P.xi (epsilon n) (Real.exp z) P.xi_pos hε (Real.exp_pos _)).le
      (regularized_eta_upper P.xi (epsilon n) (Real.exp z) P.xi_pos hε (Real.exp_pos _)) 2
    change ‖b * deriv v z + e ^ 2 / 2 * deriv (deriv v) z‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ e ^ 2 / 2 by positivity)]
    calc
      _ ≤ (P.kappa + P.kappa * P.theta * Real.exp (-z)) * (M * f z) +
          E / 2 * (M * f z) :=
        add_le_add (mul_le_mul hBnd (hv z).1 (abs_nonneg _) (by positivity))
          (mul_le_mul (div_le_div_of_nonneg_right he (by norm_num)) (hv z).2
            (abs_nonneg _) (by dsimp [E]; positivity))
      _ = _ := by
        change _ = (P.kappa + E / 2) * M * f z +
          P.kappa * P.theta * M * Real.exp ((c - 1) * z)
        have hprod : Real.exp ((c - 1) * z) = f z * Real.exp (-z) := by
          rw [show (c - 1) * z = c * z + -z by ring, Real.exp_add]
        rw [hprod]
        ring
  have htime : volume.restrict (Ioc 0 t) ≤ compactTimeMeasure A.T := by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hΩ : Ω ≤ (compactTimeMeasure A.T) ⊗ₘ K := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
    exact lintegral_mono' htime le_rfl
  let D := fun w : ℝ × (ℝ × ℝ) =>
    (P.kappa + E / 2) * M * f w.2.2 + P.kappa * P.theta * M * Real.exp ((c - 1) * w.2.2)
  have hD : Integrable D Ω := by
    have i₁ := (fixed_approximation_factor_exponential_occupation G hpos c).mono_measure hΩ
    have i₂ := (fixed_approximation_factor_exponential_occupation G hpos (c - 1)).mono_measure hΩ
    exact (i₁.const_mul ((P.kappa + E / 2) * M)).add (i₂.const_mul (P.kappa * P.theta * M))
  have hm (j : ℕ) : AEStronglyMeasurable (logFactorGenerator d (g j)) Ω :=
    (logFactorGenerator_measurable d (g j) (hg j).1).aestronglyMeasurable
  have hi (j : ℕ) : Integrable (logFactorGenerator d (g j)) Ω :=
    hD.mono' (hm j) (ae_of_all _ (hdom (g j) (hfj j)))
  have hiLimit : Integrable (logFactorGenerator d f) Ω :=
    hD.mono' (logFactorGenerator_measurable d f hf).aestronglyMeasurable
      (ae_of_all _ (hdom f hfLim))
  have hGen : Tendsto (fun j => ∫ w, logFactorGenerator d (g j) w ∂Ω) atTop
      (𝓝 (∫ w, logFactorGenerator d f w ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence D hm hD
    · exact fun j => ae_of_all _ (hdom (g j) (hfj j))
    · refine ae_of_all _ (fun w => ?_)
      obtain ⟨_, hj₁, hj₂⟩ := scalarCutoffTest_jet_tendsto f w.2.2
      exact (tendsto_const_nhds.mul hj₁).add (tendsto_const_nhds.mul hj₂)
  obtain ⟨_, _, hMoment⟩ := fixed_approximation_factor_exponential_moment G hpos c
  have hVal (s : ℝ) (hs : s ∈ Icc 0 A.T) :
      Tendsto (fun j => ∫ z, g j z.2 ∂(C.law s : Measure (ℝ × ℝ))) atTop
        (𝓝 (∫ z, f z.2 ∂(C.law s : Measure (ℝ × ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun z : ℝ × ℝ => f z.2)
      (fun j => ((hg j).1.continuous.comp continuous_snd).aestronglyMeasurable)
      (hMoment s hs).1
    · refine fun j => ae_of_all _ (fun z => ?_)
      simpa only [Real.norm_eq_abs, Function.comp_apply, g, f] using (hcut j z.2).1
    · exact ae_of_all _ (fun z => (scalarCutoffTest_jet_tendsto f z.2).1)
  have hId (j : ℕ) :
      (∫ z, g j z.2 ∂(C.law t : Measure (ℝ × ℝ))) =
        (∫ z, g j z.2 ∂(C.law 0 : Measure (ℝ × ℝ))) +
        ∫ w, logFactorGenerator d (g j) w ∂Ω := by
    have hh := factor_compact_test_evolution G (g j) (hg j).1 (hg j).2 t ht
    rw [intervalIntegral.integral_of_le ht.1] at hh
    rw [C.initial, Measure.integral_compProd (hi j)]
    exact hh
  have hLim := tendsto_nhds_unique (hVal t ht)
    (((hVal 0 ⟨le_rfl, A.T_pos.le⟩).add hGen).congr (fun j => (hId j).symm))
  have hGeneratorValue : logFactorGenerator d f = source := by
    funext w
    unfold logFactorGenerator
    rw [h₂', h₁']
    change _ = (d.b (w.1,w.2.2) * c + d.eta (w.1,w.2.2) ^ 2 / 2 * c ^ 2) * f w.2.2
    ring
  rw [← hGeneratorValue]
  refine ⟨hiLimit, ?_⟩
  rw [C.initial, Measure.integral_compProd hiLimit] at hLim
  rw [intervalIntegral.integral_of_le ht.1]
  exact hLim

end
end LSV.Heston
