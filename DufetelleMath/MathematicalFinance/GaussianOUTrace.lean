/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A smooth Gaussian mixture trace with unbounded conditional inverse-moment product. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- The conditional Gaussian mixture over the two drift signs at price `x`. -/
def gaussianOUTraceKernel (b : ℝ) (σ₂ : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := (2⁻¹ : ℝ≥0∞) • (gaussianReal (b * x) σ₂ + gaussianReal (-(b * x)) σ₂)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, Measure.add_apply]
    have hμ : Measurable (fun p : ℝ × ℝ≥0 => gaussianReal p.1 p.2 s) :=
      (Measure.measurable_coe hs).comp measurable_gaussianReal
    have hp : Measurable (fun x : ℝ => gaussianReal (b * x) σ₂ s) :=
      hμ.comp (by fun_prop : Measurable (fun x : ℝ => (b * x, σ₂)))
    have hn : Measurable (fun x : ℝ => gaussianReal (-(b * x)) σ₂ s) :=
      hμ.comp (by fun_prop : Measurable (fun x : ℝ => (-(b * x), σ₂)))
    exact measurable_const.mul (hp.add hn)

instance (b : ℝ) (σ₂ : ℝ≥0) : IsMarkovKernel (gaussianOUTraceKernel b σ₂) where
  isProbabilityMeasure x := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • (gaussianReal (b * x) σ₂ + gaussianReal (-(b * x)) σ₂)) univ = 1
    simp only [Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by simp)⟩

/-- The Gaussian price law composed with the conditional trace kernel. -/
def gaussianOUTraceLaw (b : ℝ) (σ₂ : ℝ≥0) : Measure (ℝ × ℝ) :=
  gaussianReal 0 1 ⊗ₘ gaussianOUTraceKernel b σ₂

instance (b : ℝ) (σ₂ : ℝ≥0) : IsProbabilityMeasure (gaussianOUTraceLaw b σ₂) := by
  unfold gaussianOUTraceLaw
  infer_instance

/-- The first coordinate keeps the prescribed standard Gaussian law. -/
theorem gaussianOUTraceLaw_fst (b : ℝ) (σ₂ : ℝ≥0) :
    (gaussianOUTraceLaw b σ₂).fst = gaussianReal 0 1 := by
  simp [gaussianOUTraceLaw]

/-- The displayed trace kernel is a version of the actual conditional law. -/
theorem gaussianOUTraceLaw_condKernel (b : ℝ) (σ₂ : ℝ≥0) :
    (gaussianOUTraceLaw b σ₂).condKernel =ᵐ[gaussianReal 0 1] gaussianOUTraceKernel b σ₂ :=
  ProbabilityTheory.condKernel_compProd _ _

private theorem gaussianShift_mixed_law (b : ℝ) (σ₂ : ℝ≥0) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x, gaussianReal (b * x) σ₂ s ∂gaussianReal 0 1) =
      gaussianReal 0 (σ₂ + NNReal.mk (b^2) (sq_nonneg b)) s := by
  let X (p : ℝ × ℝ) := b * p.1
  let Z : ℝ × ℝ → ℝ := Prod.snd
  let P := (gaussianReal 0 1).prod (gaussianReal 0 σ₂)
  have hX : HasLaw X (gaussianReal 0 (NNReal.mk (b^2) (sq_nonneg b))) P := by
    refine ⟨(by fun_prop : Measurable X).aemeasurable, ?_⟩
    change P.map ((fun x => b*x) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]
    simp only [P, Measure.map_fst_prod, measure_univ, one_smul]
    simpa only [mul_zero, mul_one] using gaussianReal_map_const_mul (μ := 0) (v := 1) b
  have hZ : HasLaw Z (gaussianReal 0 σ₂) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    simp [P, Z]
  have hXZ : IndepFun X Z P := indepFun_prod
    (by fun_prop : Measurable (fun x : ℝ => b*x)) measurable_id
  have he : P.map (X + Z) = gaussianReal 0 (σ₂ + NNReal.mk (b^2) (sq_nonneg b)) := by
    simpa only [zero_add, add_comm σ₂] using gaussianReal_add_gaussianReal_of_indepFun hXZ hX hZ
  rw [← he, Measure.map_apply (by fun_prop) hs, Measure.prod_apply ((by fun_prop :
    Measurable (X + Z)) hs)]
  apply lintegral_congr
  intro x
  rw [← show (gaussianReal 0 σ₂).map (fun z => b*x+z) = gaussianReal (b*x) σ₂ by
    simpa only [zero_add, add_zero] using gaussianReal_map_const_add (μ := 0) (v := σ₂) (b*x),
    Measure.map_apply (by fun_prop) hs]
  rfl

/-- Both signs have the same centered Gaussian factor marginal. -/
theorem gaussianOUTraceLaw_snd (b : ℝ) (σ₂ : ℝ≥0) :
    (gaussianOUTraceLaw b σ₂).snd = gaussianReal 0 (σ₂ + NNReal.mk (b^2) (sq_nonneg b)) := by
  ext s hs
  rw [Measure.snd, Measure.map_apply measurable_snd hs, gaussianOUTraceLaw,
    Measure.compProd_apply (measurable_snd hs)]
  have hpre (x : ℝ) : Prod.mk x ⁻¹' Prod.snd ⁻¹' s = s := rfl
  simp_rw [hpre]
  change (∫⁻ x, ((2⁻¹ : ℝ≥0∞) • (gaussianReal (b * x) σ₂ + gaussianReal (-(b*x)) σ₂)) s
    ∂gaussianReal 0 1) = _
  simp_rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply, ← neg_mul]
  have hm (c : ℝ) : Measurable (fun x => gaussianReal (c*x) σ₂ s) :=
    ((Measure.measurable_coe hs).comp measurable_gaussianReal).comp
      (by fun_prop : Measurable (fun x : ℝ => (c*x, σ₂)))
  have hsum : Measurable (fun x => gaussianReal (b*x) σ₂ s + gaussianReal (-b*x) σ₂ s) :=
    (hm b).add (hm (-b))
  rw [lintegral_const_mul _ hsum]
  have ha := lintegral_add_left (μ := gaussianReal 0 1) (hm b)
    (fun x => gaussianReal (-b*x) σ₂ s)
  rw [ha, gaussianShift_mixed_law b σ₂ hs, gaussianShift_mixed_law (-b) σ₂ hs]
  have hvariance : (NNReal.mk ((-b)^2) (sq_nonneg (-b))) = NNReal.mk (b^2) (sq_nonneg b) :=
    NNReal.eq (neg_sq b)
  rw [hvariance, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by simp), one_mul]

/-- The joint density is the standard price density times the conditional
mixture of shifted Gaussian densities. -/
def gaussianOUTraceDensity (b : ℝ) (σ₂ : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 1 p.1 *
    ((gaussianPDFReal (b*p.1) σ₂ p.2 + gaussianPDFReal (-(b*p.1)) σ₂ p.2) / 2)

theorem gaussianOUTraceDensity_pos (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) (p : ℝ × ℝ) :
    0 < gaussianOUTraceDensity b σ₂ p :=
  mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (div_pos (add_pos (gaussianPDFReal_pos _ _ _ hσ) (gaussianPDFReal_pos _ _ _ hσ))
      (by norm_num))

theorem contDiff_gaussianOUTraceDensity (b : ℝ) (σ₂ : ℝ≥0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaussianOUTraceDensity b σ₂) := by
  unfold gaussianOUTraceDensity gaussianPDFReal
  fun_prop

theorem gaussianOUTraceLaw_eq_withDensity (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) :
    gaussianOUTraceLaw b σ₂ =
      ((volume : Measure ℝ).prod volume).withDensity (fun p => ENNReal.ofReal (gaussianOUTraceDensity b σ₂ p)) := by
  let g (x y : ℝ) := (2⁻¹ : ℝ≥0∞) * (gaussianPDF (b*x) σ₂ y + gaussianPDF (-(b*x)) σ₂ y)
  have hgm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × ℝ => (2⁻¹ : ℝ≥0∞) *
      (gaussianPDF (b*p.1) σ₂ p.2 + gaussianPDF (-(b*p.1)) σ₂ p.2))
    fun_prop
  have hk : gaussianOUTraceKernel b σ₂ = (Kernel.const ℝ (volume : Measure ℝ)).withDensity g := by
    ext x : 1
    rw [Kernel.withDensity_apply _ hgm, Kernel.const_apply]
    change (2⁻¹ : ℝ≥0∞) • (gaussianReal (b*x) σ₂ + gaussianReal (-(b*x)) σ₂) = _
    rw [gaussianReal_of_var_ne_zero _ hσ, gaussianReal_of_var_ne_zero _ hσ]
    have hp : Measurable (gaussianPDF (b*x) σ₂) := measurable_gaussianPDF _ _
    have hn : Measurable (gaussianPDF (-(b*x)) σ₂) := measurable_gaussianPDF _ _
    change _ = (volume : Measure ℝ).withDensity
      ((2⁻¹ : ℝ≥0∞) • (gaussianPDF (b*x) σ₂ + gaussianPDF (-(b*x)) σ₂))
    rw [withDensity_smul _ (hp.add hn), withDensity_add_left hp]
  unfold gaussianOUTraceLaw
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, hk]
  have : IsSFiniteKernel ((Kernel.const ℝ (volume : Measure ℝ)).withDensity g) := hk ▸ inferInstanceAs
    (IsSFiniteKernel (gaussianOUTraceKernel b σ₂))
  rw [Measure.withDensity_compProd_withDensity (measurable_gaussianPDF _ _) hgm, Measure.compProd_const]
  congr 1
  funext p
  unfold gaussianOUTraceDensity g gaussianPDF
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm _ (2⁻¹ : ℝ≥0∞)]

/-- All real powers of the exponential variance are integrable under the joint law. -/
theorem integrable_gaussianOUTrace_variance_rpow (b β r : ℝ) (σ₂ : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ => Real.exp (β * p.2) ^ r) (gaussianOUTraceLaw b σ₂) := by
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := σ₂ + NNReal.mk (b^2) (sq_nonneg b)) (r*β)
  rw [← gaussianOUTraceLaw_snd, Measure.snd, integrable_map_measure
    (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp ((r*β)*y)) _)
    measurable_snd.aemeasurable] at hi
  convert hi using 1
  funext p
  rw [← Real.exp_mul]
  simp only [Function.comp_apply]
  congr 1
  ring

/-- A positive Gaussian exponential moment for the joint trace. -/
theorem exists_integrable_exp_sq_gaussianOUTraceLaw (b : ℝ) (σ₂ : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun p : ℝ × ℝ => Real.exp (c * (p.1^2 + p.2^2)))
      (gaussianOUTraceLaw b σ₂) := by
  let μ := gaussianOUTraceLaw b σ₂
  obtain ⟨a, ha, hA⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  obtain ⟨d, hd, hB⟩ := IsGaussian.exists_integrable_exp_sq
    (gaussianReal 0 (σ₂ + NNReal.mk (b^2) (sq_nonneg b)))
  rw [← gaussianOUTraceLaw_fst b σ₂, Measure.fst, integrable_map_measure
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (a * ‖x‖^2)) _)
    measurable_fst.aemeasurable] at hA
  rw [← gaussianOUTraceLaw_snd b σ₂, Measure.snd, integrable_map_measure
    (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.exp (d * ‖y‖^2)) _)
    measurable_snd.aemeasurable] at hB
  let c : ℝ := min a d / 2
  have hc : 0 < c := div_pos (lt_min ha hd) (by norm_num)
  have hca : 2*c ≤ a := by dsimp only [c]; linarith [min_le_left a d]
  have hcd : 2*c ≤ d := by dsimp only [c]; linarith [min_le_right a d]
  let X (p : ℝ × ℝ) := Real.exp (c*p.1^2)
  let Y (p : ℝ × ℝ) := Real.exp (c*p.2^2)
  have hX : MemLp X 2 μ := by
    apply (memLp_two_iff_integrable_sq (by unfold X; fun_prop)).mpr
    refine hA.mono_nonneg (by unfold X; fun_prop) (ae_of_all _ fun p => sq_nonneg _) ?_
    refine ae_of_all _ fun p => ?_
    simp only [X, Function.comp_apply, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hca (sq_nonneg p.1)])
  have hY : MemLp Y 2 μ := by
    apply (memLp_two_iff_integrable_sq (by unfold Y; fun_prop)).mpr
    refine hB.mono_nonneg (by unfold Y; fun_prop) (ae_of_all _ fun p => sq_nonneg _) ?_
    refine ae_of_all _ fun p => ?_
    simp only [Y, Function.comp_apply, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hcd (sq_nonneg p.2)])
  refine ⟨c, hc, (hX.integrable_mul hY).congr (ae_of_all _ fun p => ?_)⟩
  simp only [Pi.mul_apply, X, Y, ← Real.exp_add, mul_add]

private def gaussianTraceComponent (b : ℝ) (σ₂ : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 1 p.1 * gaussianPDFReal (b*p.1) σ₂ p.2

private def gaussianTraceScore (b : ℝ) (σ₂ : ℝ≥0) (v p : ℝ × ℝ) : ℝ :=
  -v.1*p.1 - ((v.2-b*v.1) / (σ₂ : ℝ)) * (p.2-b*p.1)

private theorem gaussianTraceComponent_hasDerivAt (b : ℝ) (σ₂ : ℝ≥0) (v p : ℝ × ℝ) :
    HasDerivAt (fun h => gaussianTraceComponent b σ₂ (p.1+h*v.1, p.2+h*v.2))
      (gaussianTraceComponent b σ₂ p * gaussianTraceScore b σ₂ v p) 0 := by
  let C := (√(2*Real.pi*1))⁻¹ * (√(2*Real.pi*(σ₂ : ℝ)))⁻¹
  let X (h : ℝ) := p.1+h*v.1
  let Y (h : ℝ) := p.2-b*p.1+h*(v.2-b*v.1)
  have hX : HasDerivAt X v.1 0 := by
    simpa only [X, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hY : HasDerivAt Y (v.2-b*v.1) 0 := by
    simpa only [Y, id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v.2-b*v.1)).const_add (p.2-b*p.1)
  have h := (((hX.pow 2).neg.div_const 2).sub ((hY.pow 2).div_const (2*(σ₂ : ℝ)))).exp.const_mul C
  have he (h : ℝ) : gaussianTraceComponent b σ₂ (p.1+h*v.1, p.2+h*v.2) =
      C * Real.exp (-(X h)^2/2 - (Y h)^2/(2*(σ₂ : ℝ))) := by
    have hres : p.2+h*v.2-b*(p.1+h*v.1) = Y h := by dsimp only [Y]; ring
    simp only [gaussianTraceComponent, gaussianPDFReal, C, sub_zero, NNReal.coe_one,
      mul_one, hres, X]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, pow_one] at h
  convert h using 1
  have hs : gaussianTraceComponent b σ₂ p =
      C * Real.exp (-(p.1)^2/2 - (p.2-b*p.1)^2/(2*(σ₂ : ℝ))) := by
    simpa only [X, Y, zero_mul, add_zero] using he 0
  rw [hs, gaussianTraceScore]
  simp only [X, Y, zero_mul, add_zero, Nat.cast_ofNat]
  ring

/-- Directional derivative of the two-component density. -/
private theorem hasDerivAt_gaussianOUTraceDensity_direction (b : ℝ) (σ₂ : ℝ≥0) (v p : ℝ × ℝ) :
    let P := gaussianTraceComponent b σ₂ p
    let Q := gaussianTraceComponent (-b) σ₂ p
    HasDerivAt (fun h => gaussianOUTraceDensity b σ₂ (p.1+h*v.1, p.2+h*v.2))
      ((P * gaussianTraceScore b σ₂ v p + Q * gaussianTraceScore (-b) σ₂ v p) / 2) 0 := by
  have he (q : ℝ × ℝ) : gaussianOUTraceDensity b σ₂ q =
      (gaussianTraceComponent b σ₂ q + gaussianTraceComponent (-b) σ₂ q) / 2 := by
    unfold gaussianOUTraceDensity gaussianTraceComponent
    rw [neg_mul]
    ring
  simp_rw [he]
  exact ((gaussianTraceComponent_hasDerivAt b σ₂ v p).add
    (gaussianTraceComponent_hasDerivAt (-b) σ₂ v p)).div_const 2

private theorem two_component_score_sq_le {P Q s t : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    ((P*s+Q*t)/(P+Q))^2 ≤ s^2+t^2 := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (add_pos hP hQ))]
  nlinarith [mul_nonneg (mul_nonneg hP.le hQ.le) (sq_nonneg (s-t)),
    mul_nonneg (sq_nonneg P) (sq_nonneg t), mul_nonneg (sq_nonneg Q) (sq_nonneg s),
    mul_nonneg (mul_nonneg hP.le hQ.le) (sq_nonneg s),
    mul_nonneg (mul_nonneg hP.le hQ.le) (sq_nonneg t)]

/-- The Fisher score in each fixed direction is square integrable under the joint law. -/
theorem integrable_gaussianOUTrace_directional_score_sq (b : ℝ) {σ₂ : ℝ≥0}
    (hσ : σ₂ ≠ 0) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (deriv (fun h => gaussianOUTraceDensity b σ₂ (p.1+h*v.1, p.2+h*v.2)) 0 /
        gaussianOUTraceDensity b σ₂ p)^2) (gaussianOUTraceLaw b σ₂) := by
  let μ := gaussianOUTraceLaw b σ₂
  let P := gaussianTraceComponent b σ₂
  let Q := gaussianTraceComponent (-b) σ₂
  let s := gaussianTraceScore b σ₂ v
  let t := gaussianTraceScore (-b) σ₂ v
  have hx : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
    rw [← gaussianOUTraceLaw_fst b σ₂, Measure.fst] at h
    simpa only [Function.id_comp] using h.comp_of_map measurable_fst.aemeasurable
  have hy : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := σ₂ + NNReal.mk (b^2) (sq_nonneg b)) 2 (by simp)
    rw [← gaussianOUTraceLaw_snd b σ₂, Measure.snd] at h
    simpa only [Function.id_comp] using h.comp_of_map measurable_snd.aemeasurable
  have hsq (c : ℝ) : Integrable (fun p => (gaussianTraceScore c σ₂ v p)^2) μ :=
    (memLp_two_iff_integrable_sq (by unfold gaussianTraceScore; fun_prop)).mp
      ((hx.const_mul (-v.1)).sub ((hy.sub (hx.const_mul c)).const_mul
        ((v.2-c*v.1) / (σ₂ : ℝ))))
  have hP (p : ℝ × ℝ) : 0 < P p :=
    mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ hσ)
  have hQ (p : ℝ × ℝ) : 0 < Q p :=
    mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ hσ)
  let F (p : ℝ × ℝ) := ((P p*s p+Q p*t p)/(P p+Q p))^2
  have hFm : Measurable F := by
    unfold F P Q s t gaussianTraceComponent gaussianTraceScore gaussianPDFReal
    fun_prop
  have hF : Integrable F μ := ((hsq b).add (hsq (-b))).mono_nonneg hFm.aestronglyMeasurable
    (ae_of_all _ fun p => sq_nonneg _) (ae_of_all _ fun p => two_component_score_sq_le (hP p) (hQ p))
  refine hF.congr (ae_of_all _ fun p => ?_)
  have hd : gaussianOUTraceDensity b σ₂ p = (P p+Q p)/2 := by
    simp only [P, Q, gaussianTraceComponent, gaussianOUTraceDensity, neg_mul]
    ring
  dsimp only []
  rw [(hasDerivAt_gaussianOUTraceDensity_direction b σ₂ v p).deriv, hd]
  dsimp only [F, P, Q, s, t]
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Finite Fisher energy in the same direction, written against Lebesgue measure. -/
theorem integrable_gaussianOUTrace_directional_fisher (b : ℝ) {σ₂ : ℝ≥0}
    (hσ : σ₂ ≠ 0) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (deriv (fun h => gaussianOUTraceDensity b σ₂ (p.1+h*v.1, p.2+h*v.2)) 0)^2 /
        gaussianOUTraceDensity b σ₂ p) ((volume : Measure ℝ).prod volume) := by
  have hi := integrable_gaussianOUTrace_directional_score_sq b hσ v
  rw [gaussianOUTraceLaw_eq_withDensity b hσ] at hi
  have hm : Measurable (fun p => ENNReal.ofReal (gaussianOUTraceDensity b σ₂ p)) :=
    (contDiff_gaussianOUTraceDensity b σ₂).continuous.measurable.ennreal_ofReal
  have hi' := (integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top)).mp hi
  refine hi'.congr (ae_of_all _ fun p => ?_)
  dsimp only []
  have hp := gaussianOUTraceDensity_pos b hσ p
  rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul]
  have hratio (z : ℝ) : gaussianOUTraceDensity b σ₂ p * (z / gaussianOUTraceDensity b σ₂ p)^2 =
      z^2 / gaussianOUTraceDensity b σ₂ p := by field_simp
  exact hratio _

/-- Laplace transform of the conditional trace law. -/
theorem integral_exp_gaussianOUTraceKernel (b β x : ℝ) (σ₂ : ℝ≥0) :
    (∫ y, Real.exp (β * y) ∂gaussianOUTraceKernel b σ₂ x) =
      Real.exp ((σ₂ : ℝ) * β^2 / 2) * Real.cosh (β * b * x) := by
  have mgf (m : ℝ) : (∫ y, Real.exp (β * y) ∂gaussianReal m σ₂) =
      Real.exp (m * β + (σ₂ : ℝ) * β^2 / 2) :=
    congrFun (mgf_fun_id_gaussianReal (μ := m) (v := σ₂)) β
  change (∫ y, Real.exp (β * y) ∂((2⁻¹ : ℝ≥0∞) •
    (gaussianReal (b * x) σ₂ + gaussianReal (-(b * x)) σ₂))) = _
  rw [integral_smul_measure,
    integral_add_measure (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _),
    mgf, mgf, Real.cosh_eq, Real.exp_add, Real.exp_add]
  rw [show b * x * β = β * b * x by ring, show -(b * x) * β = -(β * b * x) by ring]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Product of the conditional direct and inverse variance moments. -/
theorem integral_exp_mul_integral_inv_exp_gaussianOUTraceKernel (b β x : ℝ) (σ₂ : ℝ≥0) :
    (∫ y, Real.exp (β * y) ∂gaussianOUTraceKernel b σ₂ x) *
      (∫ y, (Real.exp (β * y))⁻¹ ∂gaussianOUTraceKernel b σ₂ x) =
      Real.exp ((σ₂ : ℝ) * β^2) * Real.cosh (β * b * x)^2 := by
  simp_rw [← Real.exp_neg, ← neg_mul]
  rw [integral_exp_gaussianOUTraceKernel, integral_exp_gaussianOUTraceKernel]
  rw [neg_sq, neg_mul, neg_mul, Real.cosh_neg]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_two]
  ring_nf

/-- Conditional moment product computed from the actual disintegration. -/
theorem gaussianOUTraceLaw_conditional_moment_product (b β : ℝ) (σ₂ : ℝ≥0) :
    ∀ᵐ x ∂(gaussianOUTraceLaw b σ₂).fst,
      (∫ y, Real.exp (β*y) ∂(gaussianOUTraceLaw b σ₂).condKernel x) *
        (∫ y, (Real.exp (β*y))⁻¹ ∂(gaussianOUTraceLaw b σ₂).condKernel x) =
          Real.exp ((σ₂ : ℝ) * β^2) * Real.cosh (β*b*x)^2 := by
  rw [gaussianOUTraceLaw_fst]
  filter_upwards [gaussianOUTraceLaw_condKernel b σ₂] with x hx
  rw [hx]
  exact integral_exp_mul_integral_inv_exp_gaussianOUTraceKernel b β x σ₂

/-- The product exceeds every proposed essential bound under the true price law. -/
theorem gaussianOUTrace_not_ae_bounded_moment_product
    (b β : ℝ) (σ₂ : ℝ≥0) (hb : b ≠ 0) (hβ : β ≠ 0) (B : ℝ) :
    ¬ ∀ᵐ x ∂gaussianReal 0 1, Real.exp ((σ₂ : ℝ) * β^2) * Real.cosh (β*b*x)^2 ≤ B := by
  let J (x : ℝ) := Real.exp ((σ₂ : ℝ) * β^2) * Real.cosh (β*b*x)^2
  have hJ : Continuous J := by unfold J; fun_prop
  have he : 1 ≤ Real.exp ((σ₂ : ℝ) * β^2) := Real.one_le_exp (by positivity)
  let R := 2 * (|B| + 2)
  have hc : R/2 ≤ Real.cosh R := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp R, Real.exp_pos (-R)]
  have hc₁ : 1 ≤ Real.cosh R := by dsimp [R] at hc; linarith [abs_nonneg B]
  have hc₂ : B < Real.cosh R := by dsimp [R] at hc; linarith [le_abs_self B]
  have hm : β*b*(R/(β*b)) = R := by field_simp
  have hpoint : B < J (R/(β*b)) := by
    unfold J
    rw [hm]
    exact hc₂.trans_le ((le_self_pow₀ hc₁ (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) he))
  have hopen : IsOpen {x | B < J x} := isOpen_lt continuous_const hJ
  have hpos : 0 < (volume : Measure ℝ) {x | B < J x} := hopen.measure_pos volume ⟨_, hpoint⟩
  intro h
  have h' : ∀ᵐ x ∂(volume : Measure ℝ), J x ≤ B :=
    (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).ae_le h
  have hnull : (volume : Measure ℝ) {x | B < J x} = 0 := by
    simpa only [not_le] using (ae_iff.mp h')
  exact hpos.ne' hnull

end

end DufetelleMath.MathematicalFinance
