/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.OriginalPeriodicCoefficientAssembly
import LSV.Classical.OriginalSourceDerivativeGrowth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import LSV.ScalarVarianceReplacement
import LSV.WeakScalarComposition
import LSV.Heston.Approximation.CoefficientBounds
import LSV.Heston.CIR.MomentAlgebra

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff
namespace LSV.Heston
noncomputable section

/-- Only the original local-variance hypotheses, not a pre-existing LSV model. -/
structure LocalVariance where
  T : ℝ
  a : ℝ × ℝ → ℝ
  D : ℝ × ℝ → ℝ
  DD : ℝ × ℝ → ℝ
  amin : ℝ
  amax : ℝ
  K : ℝ
  T_pos : 0 < T
  amin_pos : 0 < amin
  amin_le_amax : amin ≤ amax
  K_nonneg : 0 ≤ K
  measurable_a : Measurable a
  measurable_D : Measurable D
  measurable_DD : Measurable DD
  bounds : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax
  derivative_bounds : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 T},
    |D w| + |DD w| ≤ K
  weak : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
    HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))
  continuous_a : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x => a (t,x))

structure CIRParameters where
  kappa : ℝ
  theta : ℝ
  xi : ℝ
  rho : ℝ
  kappa_pos : 0 < kappa
  theta_pos : 0 < theta
  xi_pos : 0 < xi
  rho_bound : |rho| < 1
  feller : xi^2 < 2*kappa*theta

def epsilon (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

open LSV.HestonPreparation

private theorem exp_abs_growth (e z : ℝ) (he : 0<e) :
    Real.exp |z| ≤ Real.exp (1/(4*e))*Real.exp (e*z^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := linear_gaussian_exponent 1 |z| e he
  simpa only [one_mul,one_pow,sq_abs,add_comm] using h

private theorem drift_abs_bound (P : CIRParameters) (ε z : ℝ) (he : 0<ε) :
    |regularizedDrift P.kappa P.theta P.xi ε (Real.exp z)| ≤
      P.kappa+P.kappa*P.theta*Real.exp |z| := by
  have hν : P.xi^2/2 ≤ P.kappa*P.theta := by linarith [P.feller]
  have hl := regularized_drift_lower _ _ _ _ _ hν (Real.exp_pos z) he
  have hu := regularized_drift_upper P.kappa P.theta P.xi ε (Real.exp z) P.kappa_pos.le (Real.exp_pos z) he
  have hq : P.kappa*P.theta/Real.exp z ≤ P.kappa*P.theta*Real.exp |z| := by
    rw [div_eq_mul_inv,← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_abs z))
      (mul_pos P.kappa_pos P.theta_pos).le
  have hk := P.kappa_pos
  have ht := P.theta_pos
  have hpos : 0 ≤ P.kappa*P.theta*Real.exp |z| := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem drift_growth (P : CIRParameters) (ε : ℝ) (he : 0<ε) (e : ℝ) (he' : 0<e) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, |regularizedDrift P.kappa P.theta P.xi ε (Real.exp z)| ≤ C*Real.exp (e*z^2) := by
  have hk := P.kappa_pos
  have ht := P.theta_pos
  refine ⟨P.kappa+P.kappa*P.theta*Real.exp (1/(4*e)),by positivity,?_⟩
  intro z
  have h1 := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0≤e*z^2)) hk.le
  have h2 := mul_le_mul_of_nonneg_left (exp_abs_growth e z he') (mul_pos hk ht).le
  have h3 := drift_abs_bound P ε z he
  nlinarith

private theorem inverse_growth (P : CIRParameters) (ε : ℝ) (he : 0<ε) (e : ℝ) (he' : 0<e) :
    ∃ C : ℝ, 0≤C ∧ ∀ z, |(regularizedEta P.xi ε (Real.exp z))⁻¹| ≤ C*Real.exp (e*z^2) := by
  have hxi := P.xi_pos
  refine ⟨(Real.exp (1/(4*e))+ε+1)/P.xi,by positivity,?_⟩
  intro z
  simp only [regularizedEta,inv_div]
  rw [abs_of_nonneg (by positivity)]
  have hs := Real.sq_sqrt (show 0≤Real.exp z+ε by positivity)
  have hsn := Real.sqrt_nonneg (Real.exp z+ε)
  have hb : Real.sqrt (Real.exp z+ε) ≤ Real.exp z+ε+1 := by nlinarith
  have hz := Real.exp_le_exp.mpr (le_abs_self z)
  have hg := exp_abs_growth e z he'
  have h1 : 1≤Real.exp (e*z^2) := Real.one_le_exp (by positivity)
  apply (div_le_iff₀ hxi).mpr
  have hc : ((Real.exp (1/(4*e))+ε+1)/P.xi*Real.exp (e*z^2))*P.xi =
      (Real.exp (1/(4*e))+ε+1)*Real.exp (e*z^2) := by field_simp [hxi.ne']
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]

/-- Actual G0 coefficients at a fixed approximation level. -/
def regularized_coefficients (A : LocalVariance) (P : CIRParameters) (n : ℕ) :
    OriginalLSVCoefficientValues where
  T := A.T
  a := A.a
  b := fun w => regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp w.2)
  eta := fun w => regularizedEta P.xi (epsilon n) (Real.exp w.2)
  ell := fun w => w.2.2
  rho := fun _ => P.rho
  amin := A.amin
  amax := A.amax
  etaMax := P.xi/Real.sqrt (epsilon n)
  rhoStar := |P.rho|
  Cd := max P.kappa (P.kappa*P.theta)
  amin_pos := A.amin_pos
  amin_le_amax := A.amin_le_amax
  etaMax_pos := div_pos P.xi_pos (Real.sqrt_pos.mpr (epsilon_pos n))
  rhoStar_nonneg := abs_nonneg _
  rhoStar_lt_one := P.rho_bound
  Cd_nonneg := P.kappa_pos.le.trans (le_max_left _ _)
  a_measurable := A.measurable_a
  b_measurable := by unfold regularizedDrift; fun_prop
  eta_measurable := by unfold regularizedEta; fun_prop
  ell_measurable := measurable_snd.snd
  rho_measurable := measurable_const
  a_bounds := A.bounds
  eta_bounds := fun _ _ z => ⟨regularized_eta_positive _ _ _ P.xi_pos (epsilon_pos n) (Real.exp_pos z),
    regularized_eta_upper _ _ _ P.xi_pos (epsilon_pos n) (Real.exp_pos z)⟩
  rho_bound := fun _ _ _ _ => le_rfl
  b_growth := by
    intro e he
    obtain ⟨C,hC,h⟩ := drift_growth P (epsilon n) (epsilon_pos n) e he
    exact ⟨C,hC,fun _ _ z => h z⟩
  b_one_sided := fun _ _ z => log_drift_one_sided _ _ _ _ _ P.kappa_pos P.theta_pos
    (by linarith [P.feller]) (epsilon_pos n)
  eta_inverse_growth := by
    intro e he
    obtain ⟨C,hC,h⟩ := inverse_growth P (epsilon n) (epsilon_pos n) e he
    exact ⟨C,hC,fun _ _ z => h z⟩
  ell_subquadratic := by
    intro e he
    refine ⟨1/(4*e),by positivity,fun _ _ _ z => ?_⟩
    have h := linear_gaussian_exponent 1 |z| e he
    simpa only [one_mul,one_pow,sq_abs,add_comm] using h

private theorem eta_smooth (P : CIRParameters) (ε : ℝ) (he : 0<ε) :
    ContDiff ℝ ∞ (fun z : ℝ => regularizedEta P.xi ε (Real.exp z)) := by
  unfold regularizedEta
  exact contDiff_const.div ((Real.contDiff_exp.add contDiff_const).sqrt
    (fun z => ne_of_gt (show 0<Real.exp z+ε by positivity)))
    (fun z => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private def etaDerivative (P : CIRParameters) (ε z : ℝ) : ℝ :=
  -(P.xi*Real.exp z/(2*(Real.exp z+ε)*Real.sqrt (Real.exp z+ε)))

private theorem eta_hasDerivAt (P : CIRParameters) (ε z : ℝ) (he : 0<ε) :
    HasDerivAt (fun z => regularizedEta P.xi ε (Real.exp z)) (etaDerivative P ε z) z := by
  have hu : 0<Real.exp z+ε := by positivity
  have hs : Real.sqrt (Real.exp z+ε) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  have h := (hasDerivAt_const z P.xi).div
    (((Real.hasDerivAt_exp z).add_const ε).sqrt hu.ne') hs
  convert h using 1
  · funext x
    rfl
  · unfold etaDerivative
    rw [Real.sq_sqrt hu.le]
    field_simp [hu.ne', hs]
    <;> ring

private theorem etaDerivative_bound (P : CIRParameters) (ε z : ℝ) (he : 0<ε) :
    |etaDerivative P ε z| ≤ P.xi/(2*Real.sqrt ε) := by
  have hu : 0<Real.exp z+ε := by positivity
  have hs : 0<Real.sqrt (Real.exp z+ε) := Real.sqrt_pos.mpr hu
  have he' : 0<Real.sqrt ε := Real.sqrt_pos.mpr he
  have hxi := P.xi_pos
  unfold etaDerivative
  rw [abs_neg,abs_of_nonneg (by positivity)]
  have hratio : Real.exp z/(Real.exp z+ε) ≤ 1 :=
    (div_le_one hu).mpr (by linarith)
  have hroot : P.xi/(2*Real.sqrt (Real.exp z+ε)) ≤ P.xi/(2*Real.sqrt ε) :=
    div_le_div_of_nonneg_left hxi.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [Real.exp_pos z])) (by norm_num))
  calc
    _ = (P.xi/(2*Real.sqrt (Real.exp z+ε)))*(Real.exp z/(Real.exp z+ε)) := by
      field_simp [hu.ne',hs.ne']
      <;> ring
    _ ≤ P.xi/(2*Real.sqrt (Real.exp z+ε)) := mul_le_of_le_one_right (by positivity) hratio
    _ ≤ _ := hroot

private theorem smooth_weak_directional (f : ℝ×ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (v : ℝ×ℝ) :
    HasWeakDirectionalDerivative f (fun z => fderiv ℝ f z v) v := by
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨hf.continuous.locallyIntegrable, hd.continuous.locallyIntegrable, ?_⟩
  intro φ
  simpa using smooth_scalar_composition_identity f hf (fun s => s) (fun _ => 1)
    (fun s => hasDerivAt_id s) continuous_const v φ

/-- Weak derivatives of the very coefficients above, not extra assumptions. -/
def regularized_source_derivatives (A : LocalVariance) (P : CIRParameters) (n : ℕ) :
    (regularized_coefficients A P n).ClassicalSourceDerivatives where
  etaY := fun w => etaDerivative P (epsilon n) w.2
  ellX := fun _ => 0
  ellY := fun _ => 1
  rhoY := fun _ => 0
  etaY_measurable := by unfold etaDerivative; fun_prop
  ellX_measurable := measurable_const
  ellY_measurable := measurable_const
  rhoY_measurable := measurable_const
  etaY_growth := by
    have hxi := P.xi_pos
    intro e he
    refine ⟨P.xi/(2*Real.sqrt (epsilon n)),by positivity,ae_of_all _ (fun w => ?_)⟩
    exact (etaDerivative_bound P _ _ (epsilon_pos n)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  ellX_growth := fun _ _ => ⟨0,le_rfl,by simp⟩
  ellY_growth := by
    intro e he
    refine ⟨1,by norm_num,ae_of_all _ (fun w => ?_)⟩
    simpa using Real.one_le_exp (show 0≤e*w.2.2^2 by positivity)
  rhoY_growth := fun _ _ => ⟨0,le_rfl,by simp⟩
  etaY_weak := by
    apply ae_of_all
    intro t
    have h := smooth_hasWeakScalarDerivative _ (eta_smooth P (epsilon n) (epsilon_pos n))
    have heq : deriv (fun z => regularizedEta P.xi (epsilon n) (Real.exp z)) = etaDerivative P (epsilon n) :=
      funext (fun z => (eta_hasDerivAt P (epsilon n) z (epsilon_pos n)).deriv)
    simpa only [regularized_coefficients,heq] using h
  ellX_weak := by
    apply ae_of_all
    intro t
    simpa [regularized_coefficients, fderiv_snd] using
      smooth_weak_directional (fun z : ℝ×ℝ => z.2) contDiff_snd (1,0)
  ellY_weak := by
    apply ae_of_all
    intro t
    simpa [regularized_coefficients, fderiv_snd] using
      smooth_weak_directional (fun z : ℝ×ℝ => z.2) contDiff_snd (0,1)
  rhoY_weak := by
    apply ae_of_all
    intro t
    simpa [regularized_coefficients] using
      smooth_weak_directional (fun _ : ℝ×ℝ => P.rho) contDiff_const (0,1)

end
end LSV.Heston
