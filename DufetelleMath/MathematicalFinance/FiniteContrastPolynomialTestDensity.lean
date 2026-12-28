/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Polynomial test densities and relative derivative estimates for the
finite-contrast product chart. -/

open MeasureTheory Module Set
open scoped ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- The normalized polynomial density used for the finite-contrast
test measure on each Euclidean factor fibre. -/
noncomputable def finiteContrastPolynomialTestDensity
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (β : ℝ) (x : E) : ℝ :=
  (1+‖x‖^2)^(-β)/(∫ y,(1+‖y‖^2)^(-β) ∂μ)

/-- Above half the dimension, the radial polynomial test density is
strictly positive, smooth, and has unit total mass. -/
theorem finiteContrastPolynomialTestDensity_properties
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {β : ℝ} (hβ : (finrank ℝ E : ℝ)/2 < β) :
    let density := finiteContrastPolynomialTestDensity μ β
    (∀ x, 0 < density x) ∧ ContDiff ℝ ∞ density ∧ Integrable density μ ∧
      (∫ x,density x ∂μ) = 1 := by
  intro density
  let f := fun x : E => (1+‖x‖^2)^(-β)
  let Z := ∫ y,f y ∂μ
  have hPos x : 0 < f x := Real.rpow_pos_of_pos (by positivity) _
  have hInt : Integrable f μ := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := 2*β) (by linarith)
    have he : -(2*β)/2 = -β := by ring
    simpa only [f,he] using h
  have hS : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.2
    intro x
    have hF : ContDiff ℝ ∞ (fun x : E => 1+‖x‖^2) := contDiff_const.add (contDiff_norm_sq ℝ)
    exact (Real.contDiffAt_rpow_const_of_ne (p := -β) (show (1+‖x‖^2 : ℝ) ≠ 0 by positivity)).comp
      x hF.contDiffAt
  have hZ : 0 < Z := integral_pos_of_integrable_nonneg_nonzero (x := (0 : E))
    hS.continuous hInt (fun x => (hPos x).le) (hPos 0).ne'
  refine ⟨fun x => div_pos (hPos x) hZ,hS.div_const Z,hInt.div_const Z,?_⟩
  change (∫ x,f x/Z ∂μ) = 1
  rw [integral_div]
  exact div_self hZ.ne'

/-- The relative first spatial derivative of the polynomial test
density is globally bounded by the magnitude of its exponent. -/
theorem finiteContrastPolynomialTestDensity_relative_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (β : ℝ) (x h : E) :
    let density := finiteContrastPolynomialTestDensity μ β
    fderiv ℝ density x h = (-2*β*⟪x, h⟫/(1+‖x‖^2))*density x ∧
    |fderiv ℝ density x h| ≤ |β| * ‖h‖ * |density x| := by
  intro density
  let w := fun x : E => 1+‖x‖^2
  let f := fun x : E => (w x)^(-β)
  let Z := ∫ y,f y ∂μ
  have hw₀ : 0 < w x := by dsimp only [w]; positivity
  have hw : HasFDerivAt w (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hF : HasFDerivAt f (((-β)*(w x)^(-β-1)) • (2 • innerSL ℝ x)) x :=
    hw.rpow_const (Or.inl hw₀.ne')
  have hD := hF.const_mul Z⁻¹
  have hr : (w x)^(-β-1) = (w x)^(-β)/(w x) := by
    rw [sub_eq_add_neg,Real.rpow_add hw₀,Real.rpow_neg_one,div_eq_mul_inv]
  have hEq : fderiv ℝ density x h = (-2*β*⟪x, h⟫/(1+‖x‖^2))*density x := by
    change fderiv ℝ (fun x => f x/Z) x h = _
    have he : (fun x => f x/Z) = (fun x => Z⁻¹*f x) := by
      funext x
      rw [div_eq_mul_inv,mul_comm]
    rw [he,hD.fderiv]
    simp only [smul_apply,smul_eq_mul,hr,two_smul,add_apply,innerSL_apply_apply]
    dsimp only [density,finiteContrastPolynomialTestDensity,f,Z,w]
    ring
  refine ⟨hEq,?_⟩
  rw [hEq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_div,abs_of_pos (show (0 : ℝ) < 1+‖x‖^2 by positivity),abs_mul,abs_mul]
  simp only [abs_neg,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  apply (div_le_iff₀ (show (0 : ℝ) < 1+‖x‖^2 by positivity)).2
  have hInner := abs_real_inner_le_norm x h
  have hNorm : 2*‖x‖ ≤ 1+‖x‖^2 := by nlinarith only [sq_nonneg (‖x‖-1)]
  calc
    _ ≤ 2*|β| * (‖x‖*‖h‖) := mul_le_mul_of_nonneg_left hInner (by positivity)
    _ = (|β| *‖h‖)*(2*‖x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm (by positivity)

/-- A Gaussian envelope with bounded centre and a positive lower
precision dominates every fixed polynomial weight uniformly in the
centre and precision. -/
theorem finiteContrast_gaussian_polynomial_bound
    {E : Type*} [NormedAddCommGroup E] {β a₀ R : ℝ} (hβ : 0 ≤ β) (ha₀ : 0 < a₀)
    :
    ∃ C > 0, ∀ (m x : E) (a : ℝ), ‖m‖ ≤ R → a₀ ≤ a →
      (1+‖x‖^2)^β*Real.exp (-(a*‖x-m‖^2)) ≤ C := by
  obtain ⟨N,hN⟩ := exists_nat_ge β
  let c := 2*(1+R^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  let C := c^β*Real.exp a₀*((N.factorial : ℝ)/a₀^N)
  have hFact : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨C,by dsimp only [C]; positivity,fun m x a hmr ha => ?_⟩
  let t := ‖x-m‖
  let w := 1+t^2
  have ht : 0 ≤ t := norm_nonneg _
  have hw : 1 ≤ w := le_add_of_nonneg_right (sq_nonneg _)
  have hTw : ‖x‖ ≤ t+R := by
    have h := norm_add_le (x-m) m
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_right hmr _)
  have hSpace : 1+‖x‖^2 ≤ c*w := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hTw 2
    dsimp only [c,w]
    nlinarith only [h,sq_nonneg (t-R),mul_nonneg (sq_nonneg R) (sq_nonneg t),sq_nonneg R,sq_nonneg t]
  have haExp : Real.exp (-(a*t^2)) ≤ Real.exp (-(a₀*t^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg t)))
  have hp : (1+‖x‖^2)^β ≤ c^β*w^N := by
    refine (Real.rpow_le_rpow (by positivity) hSpace hβ).trans ?_
    rw [Real.mul_rpow hc.le (zero_le_one.trans hw),← Real.rpow_natCast w N]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw hN) (Real.rpow_nonneg hc.le _)
  have hExpo : Real.exp (-(a₀*t^2)) = Real.exp a₀*Real.exp (-(a₀*w)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [w]
    ring
  have hPoly : w^N*Real.exp (-(a₀*w)) ≤ (N.factorial : ℝ)/a₀^N := by
    have h := (div_le_iff₀ hFact).1 (Real.pow_div_factorial_le_exp (a₀*w) (mul_nonneg ha₀.le (zero_le_one.trans hw)) N)
    refine (le_div_iff₀ (pow_pos ha₀ _)).2 ?_
    calc
      _ = ((a₀*w)^N)*Real.exp (-(a₀*w)) := by rw [mul_pow]; ring
      _ ≤ (Real.exp (a₀*w)*(N.factorial : ℝ))*Real.exp (-(a₀*w)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by rw [mul_comm (Real.exp (a₀*w)),mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  change (1+‖x‖^2)^β*Real.exp (-(a*t^2)) ≤ C
  refine (mul_le_mul hp haExp (Real.exp_pos _).le (by positivity)).trans ?_
  rw [hExpo]
  calc
    _ = (c^β*Real.exp a₀)*(w^N*Real.exp (-(a₀*w))) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left hPoly (by positivity)

/-- Every spatial derivative of the normalized polynomial test density is
bounded by a constant times the density itself. -/
theorem finiteContrastPolynomialTestDensity_relative_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {β : ℝ} (hβ : (finrank ℝ E : ℝ)/2 < β) (n : ℕ) :
    ∃ C > 0, ∀ x, ‖iteratedFDeriv ℝ n (finiteContrastPolynomialTestDensity μ β) x‖ ≤
      C * finiteContrastPolynomialTestDensity μ β x := by
  let g := fun r : ℝ => r^(-β)
  let w := fun x : E => 1+‖x‖^2
  let density := finiteContrastPolynomialTestDensity μ β
  have hW (x : E) : 1 ≤ w x := le_add_of_nonneg_right (sq_nonneg _)
  have hWp (x : E) : 0 < w x := zero_lt_one.trans_le (hW x)
  have hWs : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_norm_sq ℝ)
  have hG : ContDiffOn ℝ ∞ g (Ioi 0) :=
    fun r hr => (Real.contDiffAt_rpow_const_of_ne (p := -β)
      (show r ≠ 0 from (show 0 < r from hr).ne')).contDiffWithinAt
  obtain ⟨hPos,_,_,_⟩ := finiteContrastPolynomialTestDensity_properties μ hβ
  let C : ℝ := 1 + ∑ j ∈ Finset.range (n+1),
    ‖iteratedFDerivWithin ℝ j g (Ioi 0) 1‖
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨n.factorial * C * (2:ℝ)^n, by positivity, fun x => ?_⟩
  let f : E → ℝ := (w x)⁻¹ • w
  have hf : ContDiff ℝ ∞ f := hWs.const_smul (w x)⁻¹
  have hrange : range f ⊆ Ioi 0 := by
    rintro _ ⟨y,rfl⟩
    exact mul_pos (inv_pos.mpr (hWp x)) (hWp y)
  have hfx : f x = 1 := inv_mul_cancel₀ (hWp x).ne'
  let L : E →L[ℝ] E →L[ℝ] ℝ := (w x)⁻¹ • ((2 : ℝ) • innerSL ℝ)
  have hfderiv : fderiv ℝ f = ⇑L := by
    funext y
    have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1).const_smul (w x)⁻¹
    change fderiv ℝ f y = (w x)⁻¹ • ((2 : ℝ) • innerSL ℝ y)
    simpa only [f,w,two_smul] using h.fderiv
  have hfderiv₂ : fderiv ℝ (fderiv ℝ f) = fun _ => L := by
    rw [hfderiv]
    funext y
    exact L.fderiv
  have hInner (j : ℕ) (hj : 1 ≤ j) (_ : j ≤ n) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ (2:ℝ)^j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_one,hfderiv]
        simp only [L,smul_apply,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (hWp x).le),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        simp only [Nat.zero_add,pow_one]
        change (w x)⁻¹ * (2 * ‖innerSL ℝ x‖) ≤ 2
        rw [innerSL_apply_norm ℝ x]
        have hwBound : ‖x‖ ≤ w x := by
          dsimp only [w]
          nlinarith [sq_nonneg (‖x‖ - 1)]
        have hb := mul_le_mul_of_nonneg_left hwBound (inv_nonneg.mpr (hWp x).le)
        rw [inv_mul_cancel₀ (hWp x).ne'] at hb
        nlinarith
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,hfderiv₂]
        cases j with
        | zero =>
          simp only [norm_iteratedFDeriv_zero,L,norm_smul,Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (hWp x).le)]
          have ha := inv_le_one_of_one_le₀ (hW x)
          have hb := norm_innerSL_le (𝕜 := ℝ) (E := E)
          rw [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
          calc
            _ ≤ (1:ℝ) * (2 * 1) := by gcongr
            _ ≤ _ := by norm_num
        | succ j =>
          rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
          positivity
  have hBound :=
    norm_iteratedFDeriv_comp_le' hrange (uniqueDiffOn_Ioi 0) hG hf (n := n) (by simp) x
      (C := C) (D := 2) (fun i hi => by
        rw [hfx]
        exact (Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j g (Ioi 0) 1‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
            (le_add_of_nonneg_left zero_le_one)) hInner
  have hEq : density = fun y => density x • (g ∘ f) y := by
    funext y
    have hz : w x * f y = w y := by
      change w x * ((w x)⁻¹ * w y) = w y
      rw [← mul_assoc,mul_inv_cancel₀ (hWp x).ne',one_mul]
    change (w y)^(-β) / (∫ z,(w z)^(-β) ∂μ) =
      ((w x)^(-β) / (∫ z,(w z)^(-β) ∂μ)) * (f y)^(-β)
    rw [← hz,Real.mul_rpow (hWp x).le ((hrange ⟨y,rfl⟩).le)]
    ring
  have hComp : ContDiff ℝ ∞ (g ∘ f) := hG.comp_contDiff hf (fun y => hrange ⟨y,rfl⟩)
  calc
    ‖iteratedFDeriv ℝ n density x‖ = density x * ‖iteratedFDeriv ℝ n (g ∘ f) x‖ := by
      conv_lhs => rw [hEq]
      rw [iteratedFDeriv_const_smul_apply' (hComp.contDiffAt.of_le (by simp)),norm_smul]
      simp only [Real.norm_eq_abs,abs_of_pos (show 0 < density x from hPos x)]
    _ ≤ _ := by rw [mul_comm _ (density x)]; exact mul_le_mul_of_nonneg_left hBound (hPos x).le

/-- A polynomial times a translated Gaussian with bounded centre and
precision bounded below is bounded by the normalized test density. -/
theorem finiteContrast_gaussian_le_polynomialTestDensity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {β k a₀ R : ℝ} (hβ : (finrank ℝ E : ℝ)/2 < β) (hk : 0 ≤ k) (ha₀ : 0 < a₀) :
    ∃ C > 0, ∀ (m x : E) (a : ℝ), ‖m‖ ≤ R → a₀ ≤ a →
      (1+‖x‖^2)^k * Real.exp (-(a*‖x-m‖^2)) ≤
        C * finiteContrastPolynomialTestDensity μ β x := by
  have hβ₀ : 0 < β := lt_of_le_of_lt (by positivity) hβ
  obtain ⟨C,hC,hTail⟩ := finiteContrast_gaussian_polynomial_bound
    (E := E) (R := R) (add_nonneg hk hβ₀.le) ha₀
  let Z := ∫ z : E,(1+‖z‖^2)^(-β) ∂μ
  obtain ⟨hP,_,_,_⟩ := finiteContrastPolynomialTestDensity_properties μ hβ
  have hZ : 0 < Z := by
    by_contra! hZ
    have hZero := hP 0
    change 0 < (1+‖(0:E)‖^2)^(-β)/Z at hZero
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (by positivity) hZ)) hZero
  refine ⟨C*Z,mul_pos hC hZ,fun m x a hm ha => ?_⟩
  let w := 1+‖x‖^2
  have hw : 0 < w := by dsimp only [w]; positivity
  have h := mul_le_mul_of_nonneg_right (hTail m x a hm ha)
    (Real.rpow_nonneg hw.le (-β))
  change w^(k+β)*Real.exp (-(a*‖x-m‖^2))*w^(-β) ≤ C*w^(-β) at h
  have he : w^(k+β)*w^(-β) = w^k := by rw [← Real.rpow_add hw]; ring_nf
  change w^k*Real.exp (-(a*‖x-m‖^2)) ≤ C*Z*(w^(-β)/Z)
  rw [mul_assoc C Z, ← mul_div_assoc, mul_div_cancel_left₀ _ hZ.ne']
  rwa [mul_right_comm,he] at h

/-- Every fixed-order spatial derivative of the mixed test weight has a
uniform relative bound when the reference derivatives have
polynomial-Gaussian envelopes. -/
theorem finiteContrast_mixedTestDensity_relative_iteratedFDeriv
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (π : ι → E → ℝ) (m : ι → E) (a : ι → ℝ) (n : ℕ)
    {β ε k a₀ R A : ℝ} (hβ : (finrank ℝ E : ℝ)/2 < β)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hk : 0 ≤ k) (ha₀ : 0 < a₀) (hA : 0 ≤ A)
    (hπ : ∀ i x, 0 ≤ π i x) (hS : ∀ i, ContDiff ℝ n (π i))
    (hm : ∀ i, ‖m i‖ ≤ R) (ha : ∀ i, a₀ ≤ a i)
    (hEnv : ∀ i x, ‖iteratedFDeriv ℝ n (π i) x‖ ≤
      A * ((1+‖x‖^2)^k * Real.exp (-(a i*‖x-m i‖^2)))) :
    let θ := finiteContrastPolynomialTestDensity μ β
    let P := fun i x => (1-ε)*π i x+ε*θ x
    ∃ C > 0, ∀ i x, 0 < P i x ∧ ‖iteratedFDeriv ℝ n (P i) x‖ ≤ C * P i x := by
  intro θ P
  obtain ⟨hθ,hθs,_,_⟩ := finiteContrastPolynomialTestDensity_properties μ hβ
  have hθn : ContDiff ℝ n θ := hθs.of_le (by simp)
  obtain ⟨Cθ,hCθ,hθDeriv⟩ := finiteContrastPolynomialTestDensity_relative_iteratedFDeriv μ hβ n
  obtain ⟨Cπ,hCπ,hπTail⟩ := finiteContrast_gaussian_le_polynomialTestDensity μ hβ hk ha₀ (R := R)
  let C := ((1-ε)*A*Cπ+ε*Cθ)/ε
  refine ⟨C,?_ ,fun i x => ?_⟩
  · exact div_pos (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hε hCθ)) hε
  have hL : ε*θ x ≤ P i x := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hε₁) (hπ i x))
  refine ⟨(mul_pos hε (hθ x)).trans_le hL,?_⟩
  have hE : P i = fun x => (1-ε) • π i x + ε • θ x := rfl
  have h1 : 0 ≤ 1-ε := sub_nonneg.mpr hε₁
  have hL' : θ x ≤ P i x / ε := by
    exact (le_div_iff₀ hε).2 (by rwa [mul_comm])
  have hCbase : 0 ≤ (1-ε)*A*Cπ+ε*Cθ := by positivity
  calc
    _ = ‖(1-ε) • iteratedFDeriv ℝ n (π i) x + ε • iteratedFDeriv ℝ n θ x‖ := by
      rw [hE,fun_iteratedFDeriv_add_apply ((hS i).const_smul _).contDiffAt
        (hθn.const_smul _).contDiffAt,iteratedFDeriv_const_smul_apply' (hS i).contDiffAt,
        iteratedFDeriv_const_smul_apply' hθn.contDiffAt]
    _ ≤ (1-ε)*‖iteratedFDeriv ℝ n (π i) x‖ + ε*‖iteratedFDeriv ℝ n θ x‖ := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h1,abs_of_pos hε] using
        norm_add_le ((1-ε) • iteratedFDeriv ℝ n (π i) x) (ε • iteratedFDeriv ℝ n θ x)
    _ ≤ (1-ε)*(A*(Cπ*θ x)) + ε*(Cθ*θ x) :=
      add_le_add (mul_le_mul_of_nonneg_left ((hEnv i x).trans
        (mul_le_mul_of_nonneg_left (hπTail (m i) x (a i) (hm i) (ha i)) hA)) h1)
        (mul_le_mul_of_nonneg_left (hθDeriv x) hε.le)
    _ = ((1-ε)*A*Cπ+ε*Cθ)*θ x := by ring
    _ ≤ C * P i x := by
      rw [show C * P i x = ((1-ε)*A*Cπ+ε*Cθ)*(P i x / ε) by dsimp only [C]; ring]
      exact mul_le_mul_of_nonneg_left hL' hCbase

/-- Time differentiation only affects the reference density. A fixed
positive admixture turns a polynomial-Gaussian envelope for its time
derivative into a uniform bound relative to the mixed weight. -/
theorem finiteContrast_mixedTestDensity_relative_timeDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (I : Set ℝ) (π πt : ℝ → E → ℝ) (m : ℝ → E) (a : ℝ → ℝ)
    {β ε k a₀ R A : ℝ} (hβ : (finrank ℝ E : ℝ)/2 < β)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hk : 0 ≤ k) (ha₀ : 0 < a₀) (hA : 0 ≤ A)
    (hπ : ∀ t ∈ I, ∀ x, 0 ≤ π t x)
    (hDt : ∀ t ∈ I, ∀ x, HasDerivAt (fun t => π t x) (πt t x) t)
    (hm : ∀ t ∈ I, ‖m t‖ ≤ R) (ha : ∀ t ∈ I, a₀ ≤ a t)
    (hEnv : ∀ t ∈ I, ∀ x, |πt t x| ≤
      A * ((1+‖x‖^2)^k * Real.exp (-(a t*‖x-m t‖^2)))) :
    let θ := finiteContrastPolynomialTestDensity μ β
    let P := fun t x => (1-ε)*π t x+ε*θ x
    ∃ C ≥ 0, ∀ t ∈ I, ∀ x, 0 < P t x ∧
      HasDerivAt (fun t => P t x) ((1-ε)*πt t x) t ∧
      |deriv (fun t => P t x) t| ≤ C * P t x := by
  intro θ P
  obtain ⟨hθ,_,_,_⟩ := finiteContrastPolynomialTestDensity_properties μ hβ
  obtain ⟨Cπ,hCπ,hTail⟩ := finiteContrast_gaussian_le_polynomialTestDensity μ hβ hk ha₀ (R := R)
  have h₁ : 0 ≤ 1-ε := sub_nonneg.mpr hε₁
  let C := (1-ε)*A*Cπ/ε
  refine ⟨C, by positivity, fun t ht x => ?_⟩
  have hD : HasDerivAt (fun t => P t x) ((1-ε)*πt t x) t :=
    ((hDt t ht x).const_mul (1-ε)).add_const (ε*θ x)
  have hL : ε*θ x ≤ P t x := le_add_of_nonneg_left (mul_nonneg h₁ (hπ t ht x))
  refine ⟨(mul_pos hε (hθ x)).trans_le hL,hD,?_⟩
  rw [hD.deriv,abs_mul,abs_of_nonneg h₁]
  calc
    _ ≤ (1-ε)*(A*(Cπ*θ x)) := mul_le_mul_of_nonneg_left
      ((hEnv t ht x).trans (mul_le_mul_of_nonneg_left (hTail (m t) x (a t) (hm t ht) (ha t ht)) hA)) h₁
    _ = C * (ε*θ x) := by dsimp only [C]; field_simp
    _ ≤ C * P t x := mul_le_mul_of_nonneg_left hL (by positivity)

end DufetelleMath.MathematicalFinance
