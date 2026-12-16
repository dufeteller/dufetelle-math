import Foundations.Analysis.SchwartzQuadraticExponential
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Holomorphic weighted Gaussian traces and their spatial jets. -/

open Complex Filter MeasureTheory Metric Set Polynomial
open scoped NNReal ENNReal SchwartzMap

set_option autoImplicit false

namespace DufetelleMath.Analysis

set_option maxHeartbeats 2000000 in
/-- A common Cauchy disc and a pointwise Lᵖ envelope for the sections
give a holomorphic Lᵖ-valued density. The series is represented almost
everywhere by the original sections. -/
theorem exists_analyticOnNhd_Lp_of_cauchy_envelope
    {S : Type*} [MeasurableSpace S] (μ : Measure S) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : S → ℂ → ℂ) {r : ℝ≥0} (hr : 0 < r) (P : S → ℝ) (hP : MemLp P p μ)
    (hf : ∀ᵐ x ∂μ, DiffContOnCl ℂ (f x) (ball 0 r) ∧
      ∀ z ∈ sphere 0 r, ‖f x z‖ ≤ P x)
    (hm : ∀ n : ℕ, AEStronglyMeasurable (fun x => iteratedDeriv n (f x) 0) μ) :
    ∃ V : ℂ → Lp ℂ p μ, AnalyticOnNhd ℂ V (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, (V z : S → ℂ) =ᵐ[μ] fun x => f x z := by
  let A := fun n x => iteratedDeriv n (f x) 0 / (n.factorial : ℂ)
  have hr' : 0 < (r : ℝ) := hr
  have hR (n : ℕ) : 0 < (r : ℝ)^n := pow_pos hr' n
  have hA (n : ℕ) : ∀ᵐ x ∂μ, ‖A n x‖ ≤ (1/(r : ℝ)^n) * ‖P x‖ := by
    filter_upwards [hf] with x hx
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr' hx.1 hx.2
    have hFac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hCancel := div_le_div_of_nonneg_right h hFac.le
    dsimp only [A]
    rw [norm_div, Complex.norm_natCast]
    refine hCancel.trans (?_ : _ ≤ _)
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hFac.ne', div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using le_abs_self (P x)) (hR n).le
  have hM (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    simpa only [A, div_eq_mul_inv] using (hm n).mul_const ((n.factorial : ℂ)⁻¹)
  have hLp (n : ℕ) : MemLp (A n) p μ := (hP.norm.const_mul _).mono' (hM n) (hA n)
  let a := fun n => (hLp n).toLp (A n)
  have hCoeff (n : ℕ) : ‖a n‖ ≤ (1/(r : ℝ)^n) * ‖hP.toLp P‖ := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hM n) (hA n) p
    have ht : ENNReal.ofReal (1/(r : ℝ)^n) * eLpNorm P p μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP.eLpNorm_ne_top
    simpa only [a, Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 1/(r : ℝ)^n)] using ENNReal.toReal_mono ht h
  let T : FormalMultilinearSeries ℂ ℂ (Lp ℂ p μ) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)
  have hRadius : (r : ℝ≥0∞) ≤ T.radius := by
    apply T.le_radius_of_bound ‖hP.toLp P‖
    intro n
    rw [show ‖T n‖ = ‖a n‖ by simp [T]]
    calc
      _ ≤ (1/(r : ℝ)^n) * ‖hP.toLp P‖ * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (hCoeff n) (hR n).le
      _ = _ := by field_simp [(hR n).ne']
  let V := fun z : ℂ => ∑' n, z^n • a n
  have hSeries : HasFPowerSeriesOnBall V T 0 r := by
    refine ⟨hRadius, ENNReal.coe_pos.mpr hr, ?_⟩
    intro z hz
    have h := T.summable_norm_apply (eball_subset_eball hRadius hz)
    have h' := h.of_norm.hasSum
    simpa only [T, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, V, zero_add] using h'
  refine ⟨V,fun z hz => hSeries.analyticAt_of_mem ?_,fun z hz => ?_⟩
  · rw [mem_eball_zero_iff, enorm_lt_coe]
    exact NNReal.coe_lt_coe.mp (by simpa only [mem_ball, dist_zero_right, coe_nnnorm] using hz)
  have hzE : z ∈ eball (0 : ℂ) (r : ℝ≥0∞) := by
    rw [mem_eball_zero_iff, enorm_lt_coe]
    exact NNReal.coe_lt_coe.mp (by simpa only [mem_ball, dist_zero_right, coe_nnnorm] using hz)
  have hNorm : Summable (fun n => ‖z^n • a n‖) := by
    simpa only [T, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using T.summable_norm_apply (eball_subset_eball hRadius hzE)
  have hFin : (∑' n, ‖z^n • a n‖ₑ) ≠ ∞ := by
    simpa only [ofReal_norm] using hNorm.tsum_ofReal_ne_top
  have hRep (n : ℕ) : ((z^n • a n : Lp ℂ p μ) : S → ℂ) =ᵐ[μ] fun x => z^n * A n x := by
    filter_upwards [Lp.coeFn_smul (z^n) (a n), MemLp.coeFn_toLp (hLp n)] with x hx hy
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  refine (Lp.coeFn_tsum hFin).trans ?_
  filter_upwards [hf, ae_all_iff.mpr hRep] with x hx hRepx
  have hPower := hx.1.hasFPowerSeriesOnBall hr
  have hEq (n : ℕ) : z^n * A n x = cauchyPowerSeries (f x) 0 r n (fun _ => z) := by
    have he := hPower.factorial_smul z n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,smul_eq_mul] at he
    dsimp only [A]
    rw [← mul_div_assoc]
    have hF : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact (div_eq_iff hF).2 (by rw [← he, mul_comm])
  simp_rw [hRepx, hEq]
  exact (hPower.hasSum hzE).tsum_eq.trans (by rw [zero_add])

/-- A uniformly coercive complex quadratic, plus bounded affine
terms, has a real Gaussian envelope with an explicit constant. -/
theorem norm_exp_complex_quadratic_le_gaussian
    {E : Type*} [NormedAddCommGroup E] (q l : E → ℂ) (c : ℂ) {σ L C : ℝ}
    (hσ : 0 < σ) (hq : ∀ x, σ * ‖x‖^2 ≤ (q x).re)
    (hl : ∀ x, ‖l x‖ ≤ L * ‖x‖) (hc : c.re ≤ C) (x : E) :
    ‖Complex.exp (-q x + l x + c)‖ ≤ Real.exp (C+L^2/(2*σ)) * Real.exp (-(σ/2)*‖x‖^2) := by
  have hAux : (L * ‖x‖ - (σ/2)*‖x‖^2) * (2*σ) ≤ L^2 := by
    nlinarith only [sq_nonneg (σ * ‖x‖ - L)]
  have hDiv := (le_div_iff₀ (by positivity : 0 < 2*σ)).mpr hAux
  have hYoung : L * ‖x‖ ≤ (σ/2)*‖x‖^2 + L^2/(2*σ) := by linarith
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re, Complex.neg_re]
  have hRe := (Complex.re_le_norm (l x)).trans (hl x)
  linarith only [hq x, hYoung, hRe, hc]

/-- For jointly measurable complex sections, the Cauchy formula gives
measurable coefficient functions directly on any common circle. -/
theorem aestronglyMeasurable_iteratedDeriv_of_measurable_cauchy_sections
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℂ → ℂ)
    (hm : Measurable (Function.uncurry f)) {r : ℝ} (hr : 0 < r)
    (hf : ∀ᵐ x ∂μ, DiffContOnCl ℂ (f x) (ball 0 r)) (n : ℕ) :
    AEStronglyMeasurable (fun x => iteratedDeriv n (f x) 0) μ := by
  let a : ℂ := 2 * Real.pi * I / n.factorial
  let g (x : S) (t : ℝ) := deriv (circleMap 0 r) t *
    ((1 / (circleMap 0 r t - 0)^(n + 1)) * f x (circleMap 0 r t))
  have hD : Measurable (deriv (circleMap 0 r)) := by
    rw [funext (deriv_circleMap 0 r)]
    exact (continuous_circleMap 0 r).measurable.mul_const I
  have hg : StronglyMeasurable (Function.uncurry g) := by
    apply Measurable.stronglyMeasurable
    exact (hD.comp measurable_snd).mul
      ((measurable_const.div ((((continuous_circleMap 0 r).measurable.comp measurable_snd).sub_const 0).pow_const (n + 1))).mul
        (hm.comp (measurable_fst.prodMk ((continuous_circleMap 0 r).measurable.comp measurable_snd))))
  have hIntegral : StronglyMeasurable (fun x => ∫ t in Icc 0 (2*Real.pi), g x t) :=
    hg.integral_prod_right
  refine (hIntegral.aestronglyMeasurable.const_mul a⁻¹).congr ?_
  filter_upwards [hf] with x hx
  have hEq := hx.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [circleIntegral_def_Icc, smul_eq_mul] at hEq
  have ha : a ≠ 0 := by
    dsimp only [a]
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) hn
  change a⁻¹ * (∫ t in Icc 0 (2*Real.pi), g x t) = iteratedDeriv n (f x) 0
  rw [show (∫ t in Icc 0 (2*Real.pi), g x t) = a * iteratedDeriv n (f x) 0 from hEq,
    ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

section WeightedTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any polynomial weight times a real Gaussian supplies an L² envelope
on finite-dimensional state space. -/
theorem memLp_polynomial_gaussian_envelope (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (M : ℝ) :
    MemLp (fun x : E => M * (1+‖x‖^2)^m * Real.exp (-(σ/2)*‖x‖^2)) 2 volume := by
  let p := fun x : E => (1+‖x‖^2)^(2*m)
  have hp : p.HasTemperateGrowth := by dsimp only [p]; fun_prop
  let g : 𝓢(E,ℝ) := schwartzExpOfQuadraticUpperBound (fun x : E => -σ*‖x‖^2)
    (by fun_prop) hσ (fun _ => le_rfl)
  let F := SchwartzMap.smulLeftCLM ℝ p g
  have hEq : (F : E → ℝ) = fun x => p x * Real.exp (-σ*‖x‖^2) := by
    funext x
    dsimp only [F]
    rw [SchwartzMap.smulLeftCLM_apply_apply hp]
    rfl
  have hF := SchwartzMap.integrable F (μ := volume)
  rw [hEq] at hF
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  convert hF.const_mul (M^2) using 1
  funext x
  have hExp : (Real.exp (-(σ/2)*‖x‖^2))^2 = Real.exp (-σ*‖x‖^2) := by
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  change (M*(1+‖x‖^2)^m*Real.exp (-(σ/2)*‖x‖^2))^2 =
    M^2 * ((1+‖x‖^2)^(2*m) * Real.exp (-σ*‖x‖^2))
  rw [mul_pow, mul_pow, hExp, ← pow_mul, Nat.mul_comm m 2, mul_assoc]

/-- A complex Gaussian trace is holomorphic in weighted L² whenever
the real quadratic form stays coercive on a common disc. The weak
trace space can therefore use the same polynomial weight as the
physical trace. -/
theorem exists_analyticOnNhd_weighted_complexGaussianTrace
    (q l : E → ℂ → ℂ) (c a : ℂ → ℂ) (W : E → ℝ)
    {r : ℝ≥0} (hr : 0 < r) {σ L C B A : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (m : ℕ) (hW : Measurable W) (hW₀ : ∀ x, ‖W x‖ ≤ B*(1+‖x‖^2)^m)
    (hQm : Measurable (Function.uncurry q)) (hLm : Measurable (Function.uncurry l))
    (hCm : Measurable c) (hAm : Measurable a)
    (hQ : ∀ x, DiffContOnCl ℂ (q x) (ball 0 r))
    (hL : ∀ x, DiffContOnCl ℂ (l x) (ball 0 r))
    (hC : DiffContOnCl ℂ c (ball 0 r)) (hAcont : DiffContOnCl ℂ a (ball 0 r))
    (hq : ∀ z ∈ sphere (0 : ℂ) r, ∀ x, σ*‖x‖^2 ≤ (q x z).re)
    (hl : ∀ z ∈ sphere (0 : ℂ) r, ∀ x, ‖l x z‖ ≤ L*‖x‖)
    (hc : ∀ z ∈ sphere (0 : ℂ) r, (c z).re ≤ C)
    (ha : ∀ z ∈ sphere (0 : ℂ) r, ‖a z‖ ≤ A) :
    let f := fun (x : E) z => (W x : ℂ) * a z * Complex.exp (-q x z+l x z+c z)
    ∃ V : ℂ → Lp ℂ 2 (volume : Measure E), AnalyticOnNhd ℂ V (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, (V z : E → ℂ) =ᵐ[volume] fun x => f x z := by
  intro f
  let M := B*A*Real.exp (C+L^2/(2*σ))
  let P := fun x : E => M*(1+‖x‖^2)^m * Real.exp (-(σ/2)*‖x‖^2)
  have hf₁ (x : E) : DiffContOnCl ℂ (f x) (ball 0 r) := by
    have hd := ((hQ x).differentiableOn.neg.add (hL x).differentiableOn).add hC.differentiableOn
    have hc' := ((hQ x).continuousOn.neg.add (hL x).continuousOn).add hC.continuousOn
    exact ⟨(hAcont.differentiableOn.const_mul _).mul (Complex.differentiable_exp.comp_differentiableOn hd),
      (continuousOn_const.mul hAcont.continuousOn).mul (Complex.continuous_exp.comp_continuousOn hc')⟩
  have hf₂ (x : E) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : ‖f x z‖ ≤ P x := by
    have hExp := norm_exp_complex_quadratic_le_gaussian (fun y => q y z) (fun y => l y z)
      (c z) hσ (hq z hz) (hl z hz) (hc z hz) x
    change ‖(W x : ℂ)*a z*Complex.exp (-q x z+l x z+c z)‖ ≤ P x
    rw [norm_mul,norm_mul,Complex.norm_real]
    refine (mul_le_mul (mul_le_mul (hW₀ x) (ha z hz) (norm_nonneg _) (by positivity))
      hExp (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [P,M]
    ring
  have hFm : Measurable (Function.uncurry f) :=
    ((Complex.continuous_ofReal.measurable.comp (hW.comp measurable_fst)).mul
      (hAm.comp measurable_snd)).mul
      (Complex.continuous_exp.measurable.comp ((hQm.neg.add hLm).add (hCm.comp measurable_snd)))
  exact exists_analyticOnNhd_Lp_of_cauchy_envelope volume f hr P (memLp_polynomial_gaussian_envelope m hσ M)
    (ae_of_all _ fun x => ⟨hf₁ x,hf₂ x⟩)
    (aestronglyMeasurable_iteratedDeriv_of_measurable_cauchy_sections volume f hFm hr
      (ae_of_all _ hf₁))

end WeightedTrace

/-- Polynomial amplitudes obtained by successive differentiation of a
polynomial times the exponential of a fixed polynomial. -/
noncomputable def expPolynomialJet (P : Polynomial ℂ) : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, R => R
  | n + 1, R => (expPolynomialJet P n R).derivative + (expPolynomialJet P n R)*P.derivative

/-- The formula also applies to real spatial coordinates of a complex
Gaussian density, with all its other coordinates fixed. -/
theorem iteratedDeriv_expPolynomialJet (P R : Polynomial ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => R.eval (y : ℂ) * Complex.exp (P.eval (y : ℂ))) x =
      (expPolynomialJet P n R).eval (x : ℂ) * Complex.exp (P.eval (x : ℂ)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let Q := expPolynomialJet P n R
    rw [iteratedDeriv_succ]
    rw [funext ih]
    have h := (((Q.hasDerivAt (x : ℂ)).comp_ofReal).mul
      ((P.hasDerivAt (x : ℂ)).comp_ofReal.cexp)).deriv
    change deriv (fun y : ℝ => Q.eval (y : ℂ) * Complex.exp (P.eval (y : ℂ))) x = _ at h
    rw [h]
    simp only [expPolynomialJet,Polynomial.eval_add,Polynomial.eval_mul, Q]
    ring

/-- A quadratic exponent introduces at most one additional power of a
spatial coordinate per derivative. -/
theorem natDegree_expPolynomialJet_le (P R : Polynomial ℂ)
    (hP : P.natDegree ≤ 2) (n : ℕ) :
    (expPolynomialJet P n R).natDegree ≤ R.natDegree + n := by
  induction n with
  | zero => simp [expPolynomialJet]
  | succ n ih =>
    let Q := expPolynomialJet P n R
    have hPD : P.derivative.natDegree ≤ 1 := by
      exact (natDegree_derivative_le P).trans (by omega)
    change (Q.derivative + Q * P.derivative).natDegree ≤ _
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_derivative_le Q).trans (by dsimp only [Q]; omega)
    · exact natDegree_mul_le.trans (by dsimp only [Q]; omega)

end DufetelleMath.Analysis
