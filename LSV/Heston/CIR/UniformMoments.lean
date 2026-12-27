/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Approximation.InitialLaw
import LSV.Heston.CIR.Generator
import LSV.Heston.CIR.MomentEvolution
import LSV.Heston.CIR.LaplaceIntegralBounds
import LSV.Heston.CIR.MomentIntegrability

/-! Uniform positive and inverse moments of the selected CIR approximants. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem inverse_exp_power (p z : ℝ) :
    (1 / Real.exp z) ^ p = Real.exp (-p * z) := by
  rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

private theorem inverse_affine_scale (P : CIRParameters) (p t z : ℝ) :
    (2 / (Real.exp z * Real.exp (-P.kappa * t))) ^ p =
      (2 : ℝ) ^ p * Real.exp (P.kappa * p * t) * Real.exp (-p * z) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_div (by norm_num) (by positivity), Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem regularized_positive_generator_bound (A : LocalVariance) (P : CIRParameters)
    (n : ℕ) (m : ℝ) (hm : 2 ≤ m) (t z : ℝ) :
    let d := regularized_coefficients A P n
    let C := m * P.kappa * P.theta + P.xi ^ 2 * (m ^ 2 - m) / 2
    (d.b (t,z) * m + d.eta (t,z) ^ 2 / 2 * m ^ 2) * Real.exp (m * z) ≤
      C * (1 + Real.exp (m * z)) := by
  intro d C
  let y := Real.exp z
  let E := Real.exp (m * z)
  let L := Real.exp ((m - 1) * z)
  let V := P.xi ^ 2 / (y + epsilon n)
  have hy : 0 < y := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  have hε := epsilon_pos n
  have hm0 : 0 ≤ m := by linarith
  have hp := P.kappa_pos
  have hθ := P.theta_pos
  have hm2 : 0 ≤ m ^ 2 - m := by nlinarith [mul_nonneg hm0 (show 0 ≤ m - 1 by linarith)]
  have he : (d.eta (t,z)) ^ 2 = V :=
    regularized_eta_square P.xi (epsilon n) y hε hy
  have hb : d.b (t,z) = P.kappa * P.theta / y - P.kappa - V / 2 := by
    change regularizedDrift P.kappa P.theta P.xi (epsilon n) y = _
    unfold regularizedDrift V
    field_simp [(add_pos hy hε).ne']
  have hEL : E / y = L := by
    dsimp [E, y, L]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hVE : V * E ≤ P.xi ^ 2 * L := by
    have hh := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg P.xi) hy (le_add_of_nonneg_right hε.le)) hE.le
    calc
      _ ≤ P.xi ^ 2 / y * E := hh
      _ = _ := by rw [show P.xi ^ 2 / y * E = P.xi ^ 2 * (E / y) by ring, hEL]
  have hL : L ≤ 1 + E := by
    by_cases hz : 0 ≤ z
    · have hle : L ≤ E := Real.exp_le_exp.mpr (by nlinarith only [hz])
      linarith
    · have hle : L ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge hz))
      linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change _ ≤ C * (1 + E)
  rw [hb, he]
  calc
    _ = m * P.kappa * P.theta * L - m * P.kappa * E + (m ^ 2 - m) / 2 * (V * E) := by
      rw [← hEL]
      ring
    _ ≤ C * L := by
      dsimp [C]
      nlinarith only [mul_nonneg (mul_nonneg hm0 hp.le) hE.le,
        mul_le_mul_of_nonneg_left hVE (show 0 ≤ (m ^ 2 - m) / 2 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hC

private theorem inverse_moment_bound_uniform
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (p : ℝ) (hp : 0 < p) (hν : p < P.nu)
    (hi : Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (-p * z.2)) ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (-p * z.2) ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ B := by
  intro G
  let I := initial_log_approximation μ hpos
  let m₀ := 1 + ∫ z : ℝ × ℝ, z.2 ^ (-p) ∂(μ : Measure (ℝ × ℝ))
  have hm₀ : 0 ≤ m₀ := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  let C := Real.Gamma p + p ^ p * Real.exp (-p) / (P.nu - p)
  let scale := (2 : ℝ) ^ p * Real.exp (P.kappa * p * A.T)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hgap := sub_pos.mpr hν
    positivity
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hΓ := Real.Gamma_pos_of_pos hp
  let B := max m₀ ((C / Real.Gamma p) * scale * m₀)
  refine ⟨B, hm₀.trans (le_max_left _ _), ?_⟩
  intro n t ht
  let Cn := (G n).curve
  let μt : Measure (ℝ × ℝ) := Cn.law t
  let μ₀ : Measure (ℝ × ℝ) := clippedInitialLaw μ n
  let Y := fun z : ℝ × ℝ => Real.exp z.2
  let D := fun z : ℝ × ℝ => Y z * Real.exp (-P.kappa * t)
  obtain ⟨_, _, hMom⟩ := fixed_approximation_factor_exponential_moment (G n) hpos (-p)
  have hi₀ := I.moments (-p) hi n
  rw [I.actual n] at hi₀
  refine ⟨(hMom t ht).1, ?_⟩
  rcases eq_or_lt_of_le ht.1 with hzero | htpos
  · rw [← hzero, Cn.initial]
    exact hi₀.2.trans (le_max_left _ _)
  have hiY : Integrable (fun z => (1 / Y z) ^ p) μt := by
    simp_rw [Y, inverse_exp_power]
    exact (hMom t ht).1
  let scale_t := (2 : ℝ) ^ p * Real.exp (P.kappa * p * t)
  have hscale_t : 0 ≤ scale_t := by dsimp [scale_t]; positivity
  have hDscaled : (fun z => (2 / D z) ^ p) =
      fun z : ℝ × ℝ => scale_t * Real.exp (-p * z.2) := by
    funext z
    exact inverse_affine_scale P p t z.2
  have hiD : Integrable (fun z => (2 / D z) ^ p) μ₀ := by
    rw [hDscaled]
    exact hi₀.1.const_mul _
  have hY : ∀ z, 0 < Y z := fun _ => Real.exp_pos _
  have hD : ∀ z, 0 < D z := fun z => mul_pos (hY z) (Real.exp_pos _)
  have hmY : Measurable Y := by dsimp [Y]; fun_prop
  have hmD : Measurable D := hmY.mul_const _
  let a := cirC P.kappa P.xi t
  have ha : 0 < a := cirC_positive P.kappa P.xi t P.kappa_pos P.xi_pos htpos
  have hcomp (freq : ℝ) (hf : 0 < freq) :
      (∫ z, Real.exp (-(Y z * freq)) ∂μt) ≤
        ∫ z, laplaceKernel a (D z) P.nu freq ∂μ₀ := by
    have hh := cir_laplace_evolution (G n) t freq ht hf.le
    have he : (fun z : ℝ × ℝ => Real.exp (-freq * Real.exp z.2)) =
        fun z => Real.exp (-(Y z * freq)) := by
      funext z
      dsimp [Y]
      rw [neg_mul, mul_comm freq]
    rw [he] at hh
    exact hh.trans_eq (integral_congr_ae (ae_of_all _ (fun z =>
      cirPhi_kernel P.kappa P.xi P.nu freq t (Y z) P.kappa_pos hf.le ht.1)))
  have hb := inverse_moment_from_laplace μ₀ μt Y D a P.nu p ha hp hν hY hD hmY hmD hiY hiD hcomp
  have hI : (∫ z, (1 / Y z) ^ p ∂μt) =
      ∫ z, Real.exp (-p * z.2) ∂μt := by simp_rw [Y, inverse_exp_power]
  rw [hI, hDscaled, integral_const_mul] at hb
  have hst : scale_t ≤ scale := by
    have hκp : 0 ≤ P.kappa * p := mul_nonneg P.kappa_pos.le hp.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hκp))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    _ ≤ C * (scale_t * (∫ z, Real.exp (-p * z.2) ∂μ₀)) / Real.Gamma p := by
      apply (le_div_iff₀ hΓ).2
      simpa only [C, mul_comm (Real.Gamma p)] using hb
    _ ≤ (C / Real.Gamma p) * scale * m₀ := by
      have hh := mul_le_mul hst hi₀.2 (integral_nonneg (fun _ => (Real.exp_pos _).le)) hscale
      have hn := mul_le_mul_of_nonneg_left hh hC
      simpa only [mul_assoc, div_eq_mul_inv, mul_left_comm (Real.Gamma p)⁻¹,
        mul_comm (Real.Gamma p)⁻¹] using div_le_div_of_nonneg_right hn hΓ.le
    _ ≤ B := le_max_right _ _

private theorem positive_moment_bound_uniform_ge_two
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (m : ℝ) (hm : 2 ≤ m)
    (hi : Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (m * z.2)) ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (m * z.2) ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ B := by
  intro G
  let C := m * P.kappa * P.theta + P.xi ^ 2 * (m ^ 2 - m) / 2
  let m₀ := 1 + ∫ z : ℝ × ℝ, z.2 ^ m ∂(μ : Measure (ℝ × ℝ))
  have hm₀ : 0 ≤ m₀ := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  have hC : 0 ≤ C := by
    have hm0 : 0 ≤ m := by linarith
    have hm2 : 0 ≤ m ^ 2 - m := by nlinarith [mul_nonneg hm0 (show 0 ≤ m - 1 by linarith)]
    have hk := P.kappa_pos
    have hθ := P.theta_pos
    dsimp [C]
    positivity
  let B := (1+m₀) * Real.exp (C*A.T)
  refine ⟨B, mul_nonneg (add_nonneg zero_le_one hm₀) (Real.exp_pos _).le, ?_⟩
  intro n
  let Q := (G n).curve
  let d := regularized_coefficients A P n
  let K := narrowContinuousKernel Q.law Q.continuous
  let I := initial_log_approximation μ hpos
  let E := fun z : ℝ × ℝ => Real.exp (m * z.2)
  let M := fun t => ∫ z, E z ∂(Q.law t : Measure (ℝ × ℝ))
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hM : Measurable M :=
    ((hE.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have h0 := I.moments m hi n
  rw [I.actual n] at h0
  obtain ⟨Bₙ,hBₙ,hLn⟩ := fixed_approximation_factor_exponential_moment (G n) hpos m
  have hbd (t : ℝ) (ht : t ∈ Icc 0 A.T) : 0 ≤ M t ∧ M t ≤ Bₙ :=
    ⟨integral_nonneg (fun z => (Real.exp_pos _).le), (hLn t ht).2⟩
  have hGr (t : ℝ) (ht : t ∈ Icc 0 A.T) : M t ≤ m₀ + C * (∫ s in Ioc 0 t, 1 + M s) := by
    let τ := volume.restrict (Ioc 0 t)
    let Ω := τ ⊗ₘ K
    let L := fun w : ℝ × (ℝ × ℝ) =>
      (d.b (w.1,w.2.2) * m + d.eta (w.1,w.2.2) ^ 2 / 2 * m ^ 2) * E w.2
    have hτ : τ ≤ compactTimeMeasure A.T := by
      apply Measure.restrict_mono _ le_rfl
      intro s hs
      exact ⟨hs.1.le, hs.2.trans ht.2⟩
    have hΩ : Ω ≤ compactTimeMeasure A.T ⊗ₘ K := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
      exact lintegral_mono' hτ le_rfl
    obtain ⟨hLi, heq⟩ := cir_log_power_evolution (G n) hpos m t ht
    have hLi' : Integrable L Ω := hLi
    have he : M t = (∫ z, E z ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
        ∫ w, L w ∂Ω := by
      rw [Measure.integral_compProd hLi']
      rw [intervalIntegral.integral_of_le ht.1] at heq
      exact heq
    have hEi : Integrable (fun w : ℝ × (ℝ × ℝ) => E w.2) Ω :=
      (fixed_approximation_factor_exponential_occupation (G n) hpos m).mono_measure hΩ
    have hR : Integrable (fun w : ℝ × (ℝ × ℝ) => C * (1 + E w.2)) Ω :=
      ((integrable_const (1 : ℝ)).add hEi).const_mul C
    have hLg : (∫ w, L w ∂Ω) ≤ ∫ w : ℝ × (ℝ × ℝ), C * (1 + E w.2) ∂Ω :=
      integral_mono_ae hLi' hR (ae_of_all _ (fun w =>
        regularized_positive_generator_bound A P n m hm w.1 w.2.2))
    have hRval :
        (∫ w : ℝ × (ℝ × ℝ), C * (1 + E w.2) ∂Ω) =
        C * (∫ s in Ioc 0 t, 1 + M s) := by
      rw [Measure.integral_compProd hR, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      change (∫ z, C * (1 + E z) ∂(Q.law s : Measure (ℝ × ℝ))) = C * (1 + M s)
      rw [integral_const_mul, integral_add (integrable_const _) (hLn s ⟨hs.1.le, hs.2.trans ht.2⟩).1]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, M]
      rfl
    rw [hRval] at hLg
    rw [he]
    exact add_le_add h0.2 hLg
  intro t ht
  exact ⟨(hLn t ht).1,
    positive_moment_gronwall M A.T C Bₙ m₀ A.T_pos hC hBₙ hm₀ hM hbd hGr t ht⟩

/-- Positive physical moments on the concrete cutoff laws. -/
theorem cir_uniform_positive_moments
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m > 0, Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    (∀ m > 0, ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (m * z.2)) ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (m * z.2) ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ U) := by
  intro G m hm
  let k := max 2 ⌈m⌉₊
  let m' : ℝ := k
  have hk : 2 ≤ k := le_max_left _ _
  have hge : 2 ≤ m' := by
    dsimp only [m']
    exact_mod_cast hk
  have hm' : m ≤ m' := (Nat.le_ceil m).trans (by
    dsimp only [m', k]
    exact_mod_cast (le_max_right 2 ⌈m⌉₊))
  have hi : Integrable (fun z : ℝ × ℝ => z.2 ^ m') (μ : Measure (ℝ × ℝ)) := by
    simpa only [m', Real.rpow_natCast] using hpositive k (by omega)
  obtain ⟨U,hU,h⟩ := positive_moment_bound_uniform_ge_two A P μ hpos hprice m' hge hi
  refine ⟨1 + U, add_nonneg zero_le_one hU, ?_⟩
  intro n t ht
  let Q := (G n).curve.law t
  have hbound (z : ℝ × ℝ) : Real.exp (m * z.2) ≤ 1 + Real.exp (m' * z.2) := by
    by_cases hz : 0 ≤ z.2
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm' hz)).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_ge hz))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hi : Integrable (fun z : ℝ × ℝ => 1 + Real.exp (m' * z.2)) (Q : Measure (ℝ × ℝ)) :=
    (integrable_const (1 : ℝ)).add (h n t ht).1
  have hj : Integrable (fun z : ℝ × ℝ => Real.exp (m * z.2)) (Q : Measure (ℝ × ℝ)) := by
    refine hi.mono' (by fun_prop) ?_
    exact ae_of_all _ (fun z => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbound z)
  refine ⟨hj, (integral_mono hj hi hbound).trans ?_⟩
  rw [integral_add (integrable_const (1 : ℝ)) (h n t ht).1]
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    add_le_add (le_refl (1 : ℝ)) (h n t ht).2


/-- All positive physical moments and all inverse moments below the Feller
index are uniform on the concrete sequence of approximants. -/
theorem cir_uniform_moments
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m > 0, Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    (∀ m > 0, ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (m * z.2)) ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (m * z.2) ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ U) ∧
    (∀ p : ℝ, 0 < p → p < P.nu → ∃ N : ℝ, 0 ≤ N ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 A.T,
      Integrable (fun z : ℝ × ℝ => Real.exp (-p * z.2)) ((G n).curve.law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (-p * z.2) ∂((G n).curve.law t : Measure (ℝ × ℝ))) ≤ N) := by
  intro G
  exact ⟨cir_uniform_positive_moments A P μ hpos hprice hpositive,
    fun p hp hν => inverse_moment_bound_uniform A P μ hpos hprice p hp hν
      (hinverse p hp hν)⟩

end
end LSV.Heston
