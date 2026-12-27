/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoAliasing
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Lagrange

/-! Chebyshev coefficient bounds and Lobatto interpolation on a Bernstein ellipse. -/

open AddCircle Complex MeasureTheory Metric Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Joukowski parametrization of the Bernstein ellipse. -/
noncomputable def bernsteinEllipsePoint (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- The Chebyshev polynomial pulls back to a pair of Laurent monomials
under the Joukowski parametrization. -/
theorem chebyshev_eval_bernsteinEllipsePoint (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    (T ℂ (k : ℤ)).eval (bernsteinEllipsePoint w) = (w^k + (w⁻¹)^k)/2 := by
  have hpoint : bernsteinEllipsePoint w = Complex.cosh (Complex.log w) := by
    rw [bernsteinEllipsePoint, Complex.cosh, Complex.exp_neg, Complex.exp_log hw]
  rw [hpoint, T_complex_cosh, Complex.cosh, Complex.exp_neg, Int.cast_natCast,
    Complex.exp_nat_mul, Complex.exp_log hw, inv_pow]

/-- Each mode obeys the ellipse bound used for the coefficient norm
of a tree or continuum market path. -/
theorem norm_chebyshev_eval_bernsteinEllipsePoint (k : ℕ) {w : ℂ} (hw : w ≠ 0) :
    ‖(T ℂ (k : ℤ)).eval (bernsteinEllipsePoint w)‖ ≤ (‖w‖^k + ‖w‖⁻¹^k)/2 := by
  rw [chebyshev_eval_bernsteinEllipsePoint k hw, norm_div]
  norm_num only [Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [norm_pow, norm_inv] using norm_add_le (w^k) ((w⁻¹)^k)

/-- A finite Chebyshev path is bounded by the weighted sum of its
coefficient norms, including when those coefficients are operators. -/
theorem norm_chebyshev_path_bernsteinEllipsePoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (coeff : ℕ → E) {w : ℂ} (hw : w ≠ 0) :
    ‖∑ k ∈ Finset.range (n+1), (T ℂ (k : ℤ)).eval (bernsteinEllipsePoint w) • coeff k‖ ≤
      ∑ k ∈ Finset.range (n+1), ((‖w‖^k + ‖w‖⁻¹^k)/2) * ‖coeff k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_chebyshev_eval_bernsteinEllipsePoint k hw) (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The nonnegative Laurent coefficient of the composed analytic
profile, computed on a circle of radius `R`. -/
noncomputable def ellipseLaurentCoefficient (F : ℂ → E) (R : ℝ) (k : ℕ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), z⁻¹ • ((z⁻¹)^k • F z)

/-- Cauchy's theorem on an annulus moves the coefficient integral from
the unit circle to the outer radius. -/
theorem ellipseLaurentCoefficient_eq_outer
    (F : ℂ → E) {β : ℝ} (hβ : 1 ≤ β) (k : ℕ)
    (hCont : ContinuousOn F (closedBall (0 : ℂ) β \ ball 0 1))
    (hDiff : ∀ w ∈ ball (0 : ℂ) β \ closedBall 0 1, DifferentiableAt ℂ F w) :
    ellipseLaurentCoefficient F 1 k = ellipseLaurentCoefficient F β k := by
  let f (w : ℂ) := (w⁻¹)^k • F w
  have hcont : ContinuousOn f (closedBall (0 : ℂ) β \ ball 0 1) := by
    apply ContinuousOn.smul _ hCont
    refine (continuousOn_id.inv₀ (fun w hw => ?_)).pow k
    intro hz
    apply hw.2
    change w = 0 at hz
    exact hz.symm ▸ mem_ball_self (show (0 : ℝ) < 1 by norm_num)
  have hdiff (w : ℂ) (hw : w ∈ (ball (0 : ℂ) β \ closedBall 0 1) \ (∅ : Set ℂ)) :
      DifferentiableAt ℂ f w := by
    refine ((differentiableAt_id.inv (fun hz => hw.1.2 ?_)).pow k).smul (hDiff w hw.1)
    simpa only [id_eq, hz] using mem_closedBall_self (show (0 : ℝ) ≤ 1 by norm_num)
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) zero_lt_one hβ countable_empty hcont hdiff
  simp only [sub_zero, f] at h
  exact congrArg (fun z : E => (2 * Real.pi * Complex.I : ℂ)⁻¹ • z) h.symm

/-- A boundary norm on the outer circle gives a geometric bound on the
Laurent coefficients computed on the unit circle. -/
theorem norm_ellipseLaurentCoefficient_le
    (F : ℂ → E) {β H : ℝ} (hβ : 1 ≤ β) (k : ℕ)
    (hCont : ContinuousOn F (closedBall (0 : ℂ) β \ ball 0 1))
    (hDiff : ∀ w ∈ ball (0 : ℂ) β \ closedBall 0 1, DifferentiableAt ℂ F w)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖F w‖ ≤ H) :
    ‖ellipseLaurentCoefficient F 1 k‖ ≤ H*(β⁻¹)^k := by
  have hb : 0 < β := zero_lt_one.trans_le hβ
  rw [ellipseLaurentCoefficient_eq_outer F hβ k hCont hDiff, ellipseLaurentCoefficient]
  have h (z : ℂ) (hz : z ∈ sphere (0 : ℂ) β) : ‖z⁻¹ • ((z⁻¹)^k • F z)‖ ≤ β⁻¹*((β⁻¹)^k*H) := by
    have hn : ‖z‖ = β := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_smul, norm_inv, norm_pow, hn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hBound z hz) (pow_nonneg (inv_nonneg.mpr hb.le) _))
      (inv_nonneg.mpr hb.le)
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hb.le h).trans_eq ?_
  field_simp [hb.ne']

/-- The positive Chebyshev coefficients of the pullback have the factor
two coming from the two equal Laurent modes. Mode zero is counted once. -/
noncomputable def ellipseChebyshevCoefficient (f : ℂ → E) (k : ℕ) : E :=
  let F := f ∘ bernsteinEllipsePoint
  if k = 0 then ellipseLaurentCoefficient F 1 0 else (2 : ℂ) • ellipseLaurentCoefficient F 1 k

/-- Holomorphy of a Banach-valued profile on a neighborhood of the whole
ellipse gives the Cauchy bounds for its Chebyshev coefficients. -/
theorem norm_ellipseChebyshevCoefficient_le
    (f : ℂ → E) {β H : ℝ} (hβ : 1 ≤ β) (hH : 0 ≤ H) (k : ℕ)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ U)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖f (bernsteinEllipsePoint w)‖ ≤ H) :
    ‖ellipseChebyshevCoefficient f k‖ ≤ 2*H*(β⁻¹)^k := by
  have hCont : ContinuousOn (f ∘ bernsteinEllipsePoint) (closedBall (0 : ℂ) β \ ball 0 1) := by
    apply hf.continuousOn.comp _ (mapsTo_iff_image_subset.mpr hImage)
    unfold bernsteinEllipsePoint
    exact (continuousOn_id.add (continuousOn_id.inv₀ (fun w hw hzero => hw.2
      (hzero.symm ▸ mem_ball_self (show (0 : ℝ) < 1 by norm_num))))).div_const 2
  have hDiff (w : ℂ) (hw : w ∈ ball (0 : ℂ) β \ closedBall 0 1) :
      DifferentiableAt ℂ (f ∘ bernsteinEllipsePoint) w := by
    have hw' : w ∈ closedBall (0 : ℂ) β \ ball 0 1 :=
      ⟨ball_subset_closedBall hw.1, fun hwBall => hw.2 (ball_subset_closedBall hwBall)⟩
    have hpt : bernsteinEllipsePoint w ∈ U := hImage (mem_image_of_mem _ hw')
    apply (hf.differentiableAt (hU.mem_nhds hpt)).comp
    unfold bernsteinEllipsePoint
    have hn : w ≠ 0 := fun hz => hw.2 (hz.symm ▸ mem_closedBall_self zero_le_one)
    exact (differentiableAt_id.add (differentiableAt_id.inv hn)).div_const _
  have hb := norm_ellipseLaurentCoefficient_le (f ∘ bernsteinEllipsePoint) hβ k hCont hDiff hBound
  by_cases hk : k = 0
  · subst k
    simp only [ellipseChebyshevCoefficient, ite_true, pow_zero, mul_one] at hb ⊢
    exact hb.trans (by linarith)
  · rw [ellipseChebyshevCoefficient, ite_eq_right hk, norm_smul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

variable [CompleteSpace E]

/-- An absolutely summable Fourier series of a continuous Banach-valued
profile reconstructs the profile at every point. -/
theorem hasSum_fourierSeries_of_summable_norm {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, E)) (hs : Summable (fun n => ‖fourierCoeff f n‖)) (x : AddCircle T) :
    HasSum (fun n => fourier n x • fourierCoeff f n) (f x) := by
  have hterms : Summable (fun n => fourier n x • fourierCoeff f n) := by
    apply Summable.of_norm_bounded hs
    intro n
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  suffices heq : (∑' n, fourier n x • fourierCoeff f n) = f x by
    simpa only [heq] using hterms.hasSum
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro L
  let g : C(AddCircle T, ℂ) := ⟨L ∘ f, L.continuous.comp f.continuous⟩
  have hcoeff (n : ℤ) : fourierCoeff g n = L (fourierCoeff f n) := by
    unfold fourierCoeff
    have hInt : Integrable (fun t => fourier (-n) t • f t) haarAddCircle :=
      ((fourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← L.integral_comp_comm hInt]
    simp [g]
  have hgs : Summable (fourierCoeff g) := by
    apply Summable.of_norm_bounded (hs.mul_left ‖L‖)
    intro n
    rw [hcoeff]
    exact L.le_opNorm _
  rw [map_sub, sub_eq_zero]
  have hsum := (L.hasSum hterms.hasSum).tsum_eq
  simp only [map_smul] at hsum
  rw [← hsum]
  change (∑' n : ℤ, fourier n x • L (fourierCoeff f n)) = g x
  simpa only [hcoeff, smul_eq_mul, mul_comm] using
    (has_pointwise_sum_fourier_series_of_summable hgs x).tsum_eq

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem fourier_two_pi_eq_circleMap_zpow (n : ℤ) (θ : ℝ) :
    @fourier (2*Real.pi) n (θ : AddCircle (2*Real.pi)) = circleMap 0 1 θ ^ n := by
  rw [fourier_coe_apply, circleMap_zero, ofReal_one, one_mul, ← Complex.exp_int_mul]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

omit [CompleteSpace E] in
private theorem fourierCoeff_nat_eq_ellipseLaurentCoefficient
    (f : C(AddCircle (2*Real.pi), E)) (F : ℂ → E)
    (hcoe : ∀ θ : ℝ, F (circleMap 0 1 θ) = f (θ : AddCircle (2*Real.pi))) (k : ℕ) :
    fourierCoeff f (k : ℤ) = ellipseLaurentCoefficient F 1 k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, ellipseLaurentCoefficient, circleIntegral]
  simp only [deriv_circleMap, smul_smul, hcoe, fourier_two_pi_eq_circleMap_zpow,
    zpow_neg, zpow_natCast, ← inv_pow]
  have h θ : (circleMap 0 1 θ * I) * ((circleMap 0 1 θ)⁻¹ * (circleMap 0 1 θ)⁻¹ ^ k) =
      I * (circleMap 0 1 θ)⁻¹ ^ k := by
    rw [mul_comm _ I, mul_assoc I, ← mul_assoc _ _ ((circleMap 0 1 θ)⁻¹ ^ k),
      mul_inv_cancel₀ (circleMap_ne_center one_ne_zero), one_mul]
  simp_rw [h, ← smul_smul, intervalIntegral.integral_smul, smul_smul]
  have hC : ((2 * Real.pi * I : ℂ)⁻¹ * I) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp [I_ne_zero]
  rw [hC]
  rfl

private theorem fourier_apply_neg {T : ℝ} (n : ℤ) (x : AddCircle T) :
    fourier n (-x) = fourier (-n) x := by
  simp only [fourier_apply, zsmul_neg, neg_smul]

omit [CompleteSpace E] in
private theorem fourierCoeff_neg_of_even {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → E) (hf : ∀ x, f (-x) = f x) (n : ℤ) :
    fourierCoeff f (-n) = fourierCoeff f n := by
  rw [fourierCoeff, fourierCoeff, ← integral_neg_eq_self _ haarAddCircle]
  simp only [fourier_apply_neg, neg_neg, hf]

private theorem bernsteinEllipsePoint_fourier_one (θ : ℝ) :
    bernsteinEllipsePoint (@fourier (2*Real.pi) 1 (θ : AddCircle (2*Real.pi))) =
      (Real.cos θ : ℂ) := by
  rw [fourier_two_pi_eq_circleMap_zpow, zpow_one, bernsteinEllipsePoint, circleMap_zero,
    ofReal_one, one_mul, ← exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]

private noncomputable def ellipseCircleProfile (f : ℂ → E) {U : Set ℂ} (hf : ContinuousOn f U)
    (hUnit : bernsteinEllipsePoint '' sphere (0 : ℂ) 1 ⊆ U) : C(AddCircle (2*Real.pi), E) where
  toFun x := f (bernsteinEllipsePoint (fourier 1 x))
  continuous_toFun := by
    have h₁ := (@fourier (2*Real.pi) 1).continuous
    have hnorm (x : AddCircle (2*Real.pi)) : ‖fourier 1 x‖ = 1 := Circle.norm_coe _
    have h₂ : Continuous (fun x : AddCircle (2*Real.pi) => bernsteinEllipsePoint (fourier 1 x)) :=
      (h₁.add (h₁.inv₀ (fun x => norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)))).div_const 2
    exact hf.comp_continuous h₂ (fun x => hUnit ⟨fourier 1 x, by
      rw [mem_sphere, dist_zero_right, hnorm], rfl⟩)

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem ellipseCircleProfile_even (f : ℂ → E) {U : Set ℂ} (hf : ContinuousOn f U)
    (hUnit : bernsteinEllipsePoint '' sphere (0 : ℂ) 1 ⊆ U) (x : AddCircle (2*Real.pi)) :
    ellipseCircleProfile f hf hUnit (-x) = ellipseCircleProfile f hf hUnit x := by
  change f (bernsteinEllipsePoint (fourier 1 (-x))) = f (bernsteinEllipsePoint (fourier 1 x))
  induction x using QuotientAddGroup.induction_on with
  | H θ => rw [← QuotientAddGroup.mk_neg, bernsteinEllipsePoint_fourier_one,
      bernsteinEllipsePoint_fourier_one, Real.cos_neg]

omit [CompleteSpace E] in
private theorem summable_norm_ellipseChebyshevCoefficient
    (f : ℂ → E) {β H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ U)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖f (bernsteinEllipsePoint w)‖ ≤ H) :
    Summable (fun k => ‖ellipseChebyshevCoefficient f k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_ellipseChebyshevCoefficient_le f hβ.le hH k hU hf hImage hBound)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hβ).le)
      (inv_lt_one_of_one_lt₀ hβ)).mul_left (2*H))

set_option maxHeartbeats 900000 in
/-- The Chebyshev coefficients from the unit contour reconstruct the
analytic profile at every point of the real interpolation interval. -/
theorem hasSum_ellipseChebyshevSeries
    (f : ℂ → E) {β H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ U)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖f (bernsteinEllipsePoint w)‖ ≤ H)
    {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    HasSum (fun k : ℕ => (T ℝ (k : ℤ)).eval x • ellipseChebyshevCoefficient f k) (f x) := by
  have hUnit : bernsteinEllipsePoint '' sphere (0 : ℂ) 1 ⊆ U := by
    apply (image_mono ?_).trans hImage
    intro w hw
    have hdist := mem_sphere.mp hw
    exact ⟨mem_closedBall.mpr (hdist.trans_le hβ.le), fun h => (mem_ball.mp h).ne hdist⟩
  let g := ellipseCircleProfile f hf.continuousOn hUnit
  let c := fourierCoeff g
  have hNeg (n : ℤ) : c (-n) = c n := fourierCoeff_neg_of_even g (ellipseCircleProfile_even f hf.continuousOn hUnit) n
  have hLaurent (k : ℕ) : c (k : ℤ) = ellipseLaurentCoefficient (f ∘ bernsteinEllipsePoint) 1 k := by
    apply fourierCoeff_nat_eq_ellipseLaurentCoefficient g
    intro θ
    change f (bernsteinEllipsePoint (circleMap 0 1 θ)) = f (bernsteinEllipsePoint (fourier 1 _))
    rw [fourier_two_pi_eq_circleMap_zpow, zpow_one]
  have hc₀ : ellipseChebyshevCoefficient f 0 = c 0 := by
    rw [ellipseChebyshevCoefficient, ite_eq_left (show (0 : ℕ) = 0 by rfl)]
    exact (hLaurent 0).symm
  have hc (n : ℕ) : ellipseChebyshevCoefficient f (n+1) = (2 : ℂ) • c (n+1 : ℕ) := by
    rw [ellipseChebyshevCoefficient, ite_eq_right (Nat.succ_ne_zero _), ← hLaurent]
  have hCoeffs := summable_norm_ellipseChebyshevCoefficient f hβ hH hU hf hImage hBound
  have hPos : Summable (fun n : ℕ => ‖c (n : ℤ)‖) := by
    apply (summable_nat_add_iff 1).mp
    have hh := (summable_nat_add_iff 1).mpr hCoeffs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hh
    rw [hc, norm_smul, Complex.norm_ofNat]
    linarith [norm_nonneg (c ((n+1 : ℕ) : ℤ))]
  have hAll : Summable (fun n => ‖c n‖) := hPos.of_nat_of_neg_add_one (by
    simpa only [hNeg, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hPos)
  let θ := Real.arccos x
  let y : AddCircle (2*Real.pi) := θ
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hgv : g y = f x := by
    change f (bernsteinEllipsePoint (fourier 1 y)) = f x
    rw [bernsteinEllipsePoint_fourier_one θ, hcos]
  let term (n : ℤ) := fourier n y • c n
  have ht : HasSum term (f x) := hgv ▸ hasSum_fourierSeries_of_summable_norm g hAll y
  have hp (k : ℕ) : term ((k+1 : ℕ) : ℤ) + term (-((k : ℤ)+1)) =
      (T ℝ ((k+1 : ℕ) : ℤ)).eval x • ellipseChebyshevCoefficient f (k+1) := by
    have hw : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    have heval : (((T ℝ ((k+1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) =
        ((circleMap 0 1 θ)^(k+1) + ((circleMap 0 1 θ)⁻¹)^(k+1))/2 := by
      calc
        _ = (T ℂ ((k+1 : ℕ) : ℤ)).eval (Real.cos θ : ℂ) := by
          rw [← hcos, T_real_cos]
          simp only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_intCast, T_complex_cos]
        _ = _ := by
          rw [← bernsteinEllipsePoint_fourier_one θ, fourier_two_pi_eq_circleMap_zpow, zpow_one,
            chebyshev_eval_bernsteinEllipsePoint (k+1) hw]
    change fourier _ (θ : AddCircle _) • c _ + fourier _ (θ : AddCircle _) • c _ = _
    rw [hc, show (k : ℤ)+1 = ((k+1 : ℕ) : ℤ) by push_cast; rfl, hNeg]
    rw [fourier_two_pi_eq_circleMap_zpow, fourier_two_pi_eq_circleMap_zpow, zpow_neg, zpow_natCast,
      ← inv_pow, ← add_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    change _ = ((((T ℝ ((k+1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) * (2 : ℂ)) • c _
    rw [heval, div_mul_cancel₀ _ two_ne_zero]
  have hz : term 0 = (T ℝ (0 : ℤ)).eval x • ellipseChebyshevCoefficient f 0 := by
    simp [term, hc₀]
  have hpSum : HasSum (fun k : ℕ => term ((k+1 : ℕ) : ℤ) + term (-((k : ℤ)+1))) (f x - term 0) := by
    have hsPos : Summable (fun k : ℕ => term (k : ℤ)) := ht.summable.comp_injective Nat.cast_injective
    have hsNeg : Summable (fun k : ℕ => term (-((k : ℤ)+1))) :=
      ht.summable.comp_injective (show Function.Injective (fun k : ℕ => -((k : ℤ)+1)) from
        fun _ _ h => by exact_mod_cast (add_right_cancel (neg_injective h)))
    have hsplit := tsum_of_nat_of_neg_add_one hsPos hsNeg
    rw [ht.tsum_eq] at hsplit
    have hs := (hasSum_nat_add_iff' 1).mpr hsPos.hasSum
    have hSplit : (∑' n : ℕ, term (n : ℤ)) - term 0 + (∑' n : ℕ, term (-((n : ℤ)+1))) = f x - term 0 := by
      rw [hsplit]
      abel
    simpa only [Finset.sum_range_one, Nat.cast_zero, hSplit] using hs.add hsNeg.hasSum
  have htail : HasSum (fun k : ℕ => (T ℝ ((k+1 : ℕ) : ℤ)).eval x •
        ellipseChebyshevCoefficient f (k+1)) (f x - term 0) := by
    rwa [funext hp] at hpSum
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, Nat.cast_zero, ← hz] using htail

/-- The degree-`p` Lobatto interpolant in the Chebyshev basis for a
profile analytic on a Bernstein ellipse. -/
noncomputable def ellipseLobattoInterpolant (f : ℂ → E) (p : ℕ) (x : ℝ) : E :=
  ∑ i : Fin (p+1), (T ℝ (i.val : ℤ)).eval x •
    chebyshevLobattoAliasedCoeff p (ellipseChebyshevCoefficient f) i

/-- The polynomial recovers every Lobatto node and has the uniform error
`4 H β^(-p-1)/(1-β⁻¹)`, including for bounded-operator-valued profiles. -/
theorem ellipseLobattoInterpolant_nodes_and_error
    (f : ℂ → E) {p : ℕ} (hp : 0 < p) {β H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ U)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖f (bernsteinEllipsePoint w)‖ ≤ H) :
    (∀ j : ℕ, ellipseLobattoInterpolant f p (Real.cos (j*Real.pi/p)) = f (Real.cos (j*Real.pi/p) : ℝ)) ∧
      ∀ x : ℝ, x ∈ Icc (-1) 1 → ‖f x - ellipseLobattoInterpolant f p x‖ ≤
        4*H*(β⁻¹)^(p+1)/(1-β⁻¹) := by
  let a := ellipseChebyshevCoefficient f
  have hSummable := summable_norm_ellipseChebyshevCoefficient f hβ hH hU hf hImage hBound
  have hpoly (x : ℝ) : (∑' k : ℕ, (T ℝ (chebyshevLobattoFold p k : ℤ)).eval x • a k) =
      ellipseLobattoInterpolant f p x := chebyshevLobatto_alias_eq_polynomial p a hSummable x
  have hSeries {x : ℝ} (hx : x ∈ Icc (-1) 1) :
      (∑' k : ℕ, (T ℝ (k : ℤ)).eval x • a k) = f x :=
    (hasSum_ellipseChebyshevSeries f hβ hH hU hf hImage hBound hx).tsum_eq
  constructor
  · intro j
    rw [← hpoly, ← chebyshevLobatto_alias_series_at_node a hp j]
    exact hSeries ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · intro x hx
    rw [← hSeries hx, ← hpoly]
    exact norm_chebyshevLobatto_alias_tail_le a hp (inv_nonneg.mpr (zero_lt_one.trans hβ).le)
      (inv_lt_one_of_one_lt₀ hβ)
      (fun k => norm_ellipseChebyshevCoefficient_le f hβ.le hH k hU hf hImage hBound) hx

/-- The contour-defined polynomial is the Lagrange interpolation of the
actually sampled Lobatto values. This identity also applies to operators. -/
theorem ellipseLobattoInterpolant_eq_sampled_formula
    (f : ℂ → E) {p : ℕ} (hp : 0 < p) {β H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ U)
    (hBound : ∀ w ∈ sphere (0 : ℂ) β, ‖f (bernsteinEllipsePoint w)‖ ≤ H) (x : ℝ) :
    let nodes (i : Fin (p+1)) := Real.cos (i.val*Real.pi/p)
    ellipseLobattoInterpolant f p x = ∑ i : Fin (p+1),
      (Lagrange.basis Finset.univ nodes i).eval x • f (nodes i) := by
  intro nodes
  let angle (i : Fin (p+1)) := (i.val : ℝ)*Real.pi/p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hAngle (i : Fin (p+1)) : angle i ∈ Icc 0 Real.pi := by
    apply And.intro (by dsimp [angle]; positivity)
    change (i.val : ℝ)*Real.pi/p ≤ Real.pi
    apply (div_le_iff₀ hp').mpr
    rw [mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) Real.pi_pos.le
  have hInj : Set.InjOn nodes (Finset.univ : Finset (Fin (p+1))) := by
    intro i _ j _ hij
    have h := Real.strictAntiOn_cos.injOn (hAngle i) (hAngle j) hij
    apply Fin.ext
    change (i.val : ℝ)*Real.pi/p = (j.val : ℝ)*Real.pi/p at h
    have h := (div_left_inj' hp'.ne').mp h
    exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero h)
  apply sub_eq_zero.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  rw [map_sub, sub_eq_zero]
  let a := chebyshevLobattoAliasedCoeff p (ellipseChebyshevCoefficient f)
  let P : ℝ[X] := ∑ i : Fin (p+1), C (L (a i)) * T ℝ (i.val : ℤ)
  have hEval (t : ℝ) : P.eval t = L (ellipseLobattoInterpolant f p t) := by
    simp only [P, a, ellipseLobattoInterpolant, eval_finsetSum, eval_mul, eval_C, map_sum,
      map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm ..)
  have hDeg : P.degree < ((Finset.univ : Finset (Fin (p+1))).card : WithBot ℕ) := by
    have hb (i : Fin (p+1)) : (C (L (a i)) * T ℝ (i.val : ℤ)).degree ≤ (p : WithBot ℕ) := by
      apply degree_le_of_natDegree_le
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, natDegree_T, Int.natAbs_natCast]
      exact Nat.le_of_lt_succ i.isLt
    have h : P.degree ≤ (p : WithBot ℕ) :=
      (degree_sum_le Finset.univ _).trans (Finset.sup_le_iff.mpr fun i _ => hb i)
    apply h.trans_lt
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self p
  have hNode := (ellipseLobattoInterpolant_nodes_and_error f hp hβ hH hU hf hImage hBound).1
  have hP : P = Lagrange.interpolate Finset.univ nodes (fun i => L (f (nodes i))) :=
    Lagrange.eq_interpolate_of_eval_eq (fun i => L (f (nodes i))) hInj hDeg (fun i _ => by
      rw [hEval, hNode i.val])
  rw [← hEval, hP, Lagrange.interpolate_apply, eval_finsetSum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [eval_mul, eval_C, map_smul, smul_eq_mul, mul_comm])

end DufetelleMath.Analysis
