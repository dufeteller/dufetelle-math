/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ExpOUMomentTree
import DufetelleMath.MathematicalFinance.PlanarDominatedDynkin
import LSV.PlanarGenerator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The autonomous-factor generator and the weak exp–OU fibre hierarchy. -/

open Filter MeasureTheory ProbabilityTheory Set LSV
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.MathematicalFinance

/-- The planar generator on a strike test times an autonomous factor
weight has precisely the three terms of the weak law (48.4). -/
theorem autonomousPlanarGenerator_fibreWeight (c : PlanarCoefficientField)
    (b η ρ ℓ V t x y : ℝ) (φ f : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hdx : c.drift 0 (t,x,y) = -ℓ^2*V/2)
    (hdy : c.drift 1 (t,x,y) = b)
    (hxx : c.covariance 0 (t,x,y) = ℓ^2*V)
    (hxy : c.covariance 1 (t,x,y) = ρ*η*ℓ*Real.sqrt V)
    (hyy : c.covariance 2 (t,x,y) = η^2) :
    c.generator (fun z : ℝ × ℝ => φ z.1 * f z.2) (t,x,y) =
      (ℓ^2*(deriv (deriv φ) x-deriv φ x)/2)*(V*f y) +
      (ℓ*deriv φ x)*(ρ*η*Real.sqrt V*deriv f y) +
      φ x*(b*deriv f y + η^2/2*deriv (deriv f) y) := by
  let F := fun z : ℝ × ℝ => φ z.1 * f z.2
  let DX := fun z : ℝ × ℝ => deriv φ z.1 * f z.2
  let DY := fun z : ℝ × ℝ => φ z.1 * deriv f z.2
  have hF : ContDiff ℝ ∞ F := (hφ.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have hDX : partialX F = DX := by
    funext z
    have h := smooth_slice_derivative_x _ hF z.1 z.2
    exact h.deriv.symm.trans
      (((hφ.differentiable (by simp) z.1).hasDerivAt).mul_const (f z.2)).deriv
  have hDY : partialY F = DY := by
    funext z
    have h := smooth_slice_derivative_y _ hF z.1 z.2
    exact h.deriv.symm.trans
      (((hf.differentiable (by simp) z.2).hasDerivAt).const_mul (φ z.1)).deriv
  have hDXsmooth : ContDiff ℝ ∞ DX := hDX ▸ smooth_partialX _ hF
  have hDYsmooth : ContDiff ℝ ∞ DY := hDY ▸ smooth_partialY _ hF
  have hφ₂ : ContDiff ℝ (1+1) φ := hφ.of_le (by simp)
  have hf₂ : ContDiff ℝ (1+1) f := hf.of_le (by simp)
  have hDxDiff : Differentiable ℝ (deriv φ) := hφ₂.deriv'.differentiable (by norm_num)
  have hDyDiff : Differentiable ℝ (deriv f) := hf₂.deriv'.differentiable (by norm_num)
  have hDXX : partialX DX (x,y) = deriv (deriv φ) x * f y :=
    (smooth_slice_derivative_x _ hDXsmooth x y).deriv.symm.trans
      ((hDxDiff x).hasDerivAt.mul_const (f y)).deriv
  have hDYX : partialY DX (x,y) = deriv φ x * deriv f y :=
    (smooth_slice_derivative_y _ hDXsmooth x y).deriv.symm.trans
      ((hf.differentiable (by simp) y).hasDerivAt.const_mul (deriv φ x)).deriv
  have hDYY : partialY DY (x,y) = φ x * deriv (deriv f) y :=
    (smooth_slice_derivative_y _ hDYsmooth x y).deriv.symm.trans
      ((hDyDiff y).hasDerivAt.const_mul (φ x)).deriv
  change c.generator F (t,x,y) = _
  rw [c.generator_formula, hdx,hdy,hxx,hxy,hyy,hDX,hDY,hDXX,hDYX,hDYY]
  dsimp only [DX,DY]
  ring

theorem ExpOUMomentWeight.contDiff_value (w : ExpOUMomentWeight) (γ : ℝ) :
    ContDiff ℝ ∞ (w.value γ) := by
  have hP (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun y : ℝ => p.eval y) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n a =>
        simpa only [Polynomial.eval_monomial] using (contDiff_const.mul
          (contDiff_id.pow n) : ContDiff ℝ ∞ (fun y : ℝ => a*y^n))
  exact (hP w.polynomial).mul (by fun_prop)

/-- Specialization of (48.4) to an exp–OU tree weight. -/
theorem expOUPlanarGenerator_momentWeight (c : PlanarCoefficientField)
    (γ κ θ σ ρ ℓ t x y : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (w : ExpOUMomentWeight)
    (hdx : c.drift 0 (t,x,y) = -ℓ^2*Real.exp (γ*y)/2)
    (hdy : c.drift 1 (t,x,y) = κ*(θ-y))
    (hxx : c.covariance 0 (t,x,y) = ℓ^2*Real.exp (γ*y))
    (hxy : c.covariance 1 (t,x,y) = ρ*σ*ℓ*Real.exp (γ*y/2))
    (hyy : c.covariance 2 (t,x,y) = σ^2) :
    c.generator (fun z : ℝ × ℝ => φ z.1 * w.value γ z.2) (t,x,y) =
      (ℓ^2*(deriv (deriv φ) x-deriv φ x)/2)*((w.applyOperator γ κ θ σ ρ .variance).value γ y) +
      (ℓ*deriv φ x)*((w.applyOperator γ κ θ σ ρ .cross).value γ y) +
      φ x*((w.applyOperator γ κ θ σ ρ .generator).value γ y) := by
  have hS : Real.sqrt (Real.exp (γ*y)) = Real.exp (γ*y/2) := by
    have hEq : (Real.exp (γ*y/2))^2 = Real.exp (γ*y) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [← hEq,Real.sqrt_sq (Real.exp_pos _).le]
  have hf := w.contDiff_value γ
  rw [autonomousPlanarGenerator_fibreWeight c (κ*(θ-y)) σ ρ ℓ (Real.exp (γ*y))
    t x y φ (w.value γ) hφ hf hdx hdy hxx (by simpa only [hS] using hxy) hyy,
    w.value_applyOperator_variance, w.value_applyOperator_cross, w.value_applyOperator_generator,
    hS]

open ExpOUMomentWeight

/-- The exact weak source pairing of (48.4) for an autonomous
exp–OU model. The possibly signed factor weights remain inside
their pairings with the physical joint law. -/
noncomputable def expOUFibreMomentWeakIntegrand
    (γ κ θ σ ρ : ℝ) (ℓ φ : ℝ → ℝ) (w : ExpOUMomentWeight) (z : ℝ × ℝ) : ℝ :=
  ((ℓ z.1)^2*(deriv (deriv φ) z.1-deriv φ z.1)/2) *
      ((w.applyOperator γ κ θ σ ρ .variance).value γ z.2) +
    (ℓ z.1*deriv φ z.1)*((w.applyOperator γ κ θ σ ρ .cross).value γ z.2) +
    φ z.1*((w.applyOperator γ κ θ σ ρ .generator).value γ z.2)

/-- Under an integrable Gaussian bound for the factor path supremum,
the compact-test martingale problem extends to every tree weight.
The resulting time-integrated relation is (48.4) tested in strike. -/
theorem expOUFibreMoment_weak_evolution
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) (c : PlanarCoefficientField)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (hi : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (c.generator ψ) ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (γ κ θ σ ρ : ℝ) (ℓ : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (w : ExpOUMomentWeight) {L B a : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (ha : 0 < a)
    (hLB : ∀ t ∈ Icc (0 : ℝ) d.T, ∀ x, |ℓ t x| ≤ L)
    (hTest : ∀ x, |φ x| ≤ B ∧ |deriv φ x| ≤ B ∧ |deriv (deriv φ) x| ≤ B)
    (hCoeff : ∀ t ∈ Icc (0 : ℝ) d.T, ∀ x y,
      c.drift 0 (t,x,y) = -(ℓ t x)^2*Real.exp (γ*y)/2 ∧
      c.drift 1 (t,x,y) = κ*(θ-y) ∧ c.covariance 0 (t,x,y) = (ℓ t x)^2*Real.exp (γ*y) ∧
      c.covariance 1 (t,x,y) = ρ*σ*(ℓ t x)*Real.exp (γ*y/2) ∧ c.covariance 2 (t,x,y) = σ^2)
    (hMoment : Integrable (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) =>
      Real.exp (a*‖(ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ (Icc (0 : ℝ) d.T) u‖^2))
      (P : Measure _))
    (t : Icc (0 : ℝ) d.T) :
    let law := fun s => (planarPathMarginal d.T hT.le P s : Measure (ℝ × ℝ))
    (∫ z, φ z.1*w.value γ z.2 ∂law t) =
      (∫ z, φ z.1*w.value γ z.2 ∂law 0) +
      ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ z,
        expOUFibreMomentWeakIntegrand γ κ θ σ ρ (ℓ s) φ w z ∂law s := by
  intro law
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P
  let factor := (ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ (Icc (0 : ℝ) d.T)
  let w₂ := w.applyOperator γ κ θ σ ρ .variance
  let w₁ := w.applyOperator γ κ θ σ ρ .cross
  let w₀ := w.applyOperator γ κ θ σ ρ .generator
  obtain ⟨M,hM₀,hw⟩ := w.exists_abs_value_pow_le_exp_sq γ 1 ha
  obtain ⟨M₂,hM₂,hw₂⟩ := w₂.exists_abs_value_pow_le_exp_sq γ 1 ha
  obtain ⟨M₁,hM₁,hw₁⟩ := w₁.exists_abs_value_pow_le_exp_sq γ 1 ha
  obtain ⟨M₀,hM₀',hw₀⟩ := w₀.exists_abs_value_pow_le_exp_sq γ 1 ha
  simp only [pow_one] at hw hw₂ hw₁ hw₀
  let e := fun u => Real.exp (a*‖factor u‖^2)
  let D := fun u => (B*M+(L^2*B)*M₂+(L*B)*M₁+B*M₀)*e u
  have hD : Integrable D μ := hMoment.const_mul _
  have hE (u : C(Icc (0 : ℝ) d.T, ℝ × ℝ)) (s : Icc (0 : ℝ) d.T) :
      Real.exp (a*(u s).2^2) ≤ e u := by
    apply Real.exp_le_exp.mpr
    rw [← sq_abs ((u s).2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) ((factor u).norm_coe_le_norm s) 2) ha.le
  let ψ := fun z : ℝ × ℝ => φ z.1*w.value γ z.2
  have hψ : ContDiff ℝ ∞ ψ := (hφ.comp contDiff_fst).mul ((w.contDiff_value γ).comp contDiff_snd)
  have heq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) d.T) (z : ℝ × ℝ) :
      c.generator ψ (s,z) = expOUFibreMomentWeakIntegrand γ κ θ σ ρ (ℓ s) φ w z := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hCoeff s hs z.1 z.2
    exact expOUPlanarGenerator_momentWeight c γ κ θ σ ρ (ℓ s z.1) s z.1 z.2 φ hφ w h₁ h₂ h₃ h₄ h₅
  have hDψ : ∀ᵐ u ∂μ, ∀ s : Icc (0 : ℝ) d.T, ‖ψ (u s)‖ ≤ D u := ae_of_all _ fun u s => by
    change |φ (u s).1*w.value γ (u s).2| ≤ _
    rw [abs_mul]
    calc
      _ ≤ B*(M*e u) := mul_le_mul (hTest (u s).1).1
        ((hw _).trans (mul_le_mul_of_nonneg_left (hE u s) hM₀)) (abs_nonneg _) hB
      _ ≤ _ := by
        dsimp only [D]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity) |>.trans
            (le_add_of_nonneg_right (by positivity)) |>.trans
            (le_add_of_nonneg_right (by positivity))) (Real.exp_nonneg _)
  have hDG : ∀ᵐ u ∂μ, ∀ s ∈ Ioc (0 : ℝ) d.T,
      ‖c.generator ψ (s,u (scalarTimeClamp d.T hT.le s))‖ ≤ D u := by
    refine ae_of_all _ fun u s hs => ?_
    let z := u (scalarTimeClamp d.T hT.le s)
    have hs' : s ∈ Icc (0 : ℝ) d.T := ⟨hs.1.le,hs.2⟩
    have hLz := hLB s hs' z.1
    have ht := hTest z.1
    have h₂ : |(ℓ s z.1)^2*(deriv (deriv φ) z.1-deriv φ z.1)/2| ≤ L^2*B := by
      rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have hd := (abs_sub (deriv (deriv φ) z.1) (deriv φ z.1)).trans (add_le_add ht.2.2 ht.2.1)
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hLz 2) hd (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have h₁ : |ℓ s z.1*deriv φ z.1| ≤ L*B := by
      rw [abs_mul]
      exact mul_le_mul hLz ht.2.1 (abs_nonneg _) hL
    have h₂' : |w₂.value γ z.2| ≤ M₂*e u :=
      (hw₂ _).trans (mul_le_mul_of_nonneg_left (hE u _) hM₂)
    have h₁' : |w₁.value γ z.2| ≤ M₁*e u :=
      (hw₁ _).trans (mul_le_mul_of_nonneg_left (hE u _) hM₁)
    have h₀' : |w₀.value γ z.2| ≤ M₀*e u :=
      (hw₀ _).trans (mul_le_mul_of_nonneg_left (hE u _) hM₀')
    let b₂ := (ℓ s z.1)^2*(deriv (deriv φ) z.1-deriv φ z.1)/2
    let b₁ := ℓ s z.1*deriv φ z.1
    change ‖c.generator ψ (s,z)‖ ≤ D u
    rw [heq hs', Real.norm_eq_abs]
    change |b₂*w₂.value γ z.2+b₁*w₁.value γ z.2+φ z.1*w₀.value γ z.2| ≤ D u
    have hA₂ := mul_le_mul h₂ h₂' (abs_nonneg _) (by positivity)
    have hA₁ := mul_le_mul h₁ h₁' (abs_nonneg _) (by positivity)
    have hA₀ := mul_le_mul ht.1 h₀' (abs_nonneg _) hB
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    rw [abs_mul b₂,abs_mul b₁,abs_mul (φ z.1)]
    refine (add_le_add (add_le_add hA₂ hA₁) hA₀).trans ?_
    have hExtra : 0 ≤ (B*M)*e u := by dsimp only [e]; positivity
    dsimp only [D]
    linear_combination (norm := ring_nf) hExtra
    exact le_rfl
  have hEvo := planar_generator_integral_evolution_of_domination d hT c P hi hM ψ hψ D hD hDψ hDG t
  have hEndpoint (s : Icc (0 : ℝ) d.T) :
      (∫ z, ψ z ∂law s) = ∫ u, ψ (u s) ∂μ := by
    rw [planarPathMarginal_integral d.T hT.le P s _ hψ.continuous.stronglyMeasurable]
    rw [show scalarTimeClamp d.T hT.le (s : ℝ) = s from Subtype.ext (scalarTimeClamp_value _ _ _ s.2)]
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  change (∫ z, ψ z ∂law t) = (∫ z, ψ z ∂law t₀) + _
  rw [hEndpoint t,hEndpoint t₀,hEvo]
  congr 1
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  refine ae_of_all _ fun s hs => ?_
  have hg : StronglyMeasurable (fun z => c.generator ψ (s,z)) :=
    ((c.generator_measurable ψ hψ).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  change (∫ u, c.generator ψ (s,u (scalarTimeClamp d.T hT.le s)) ∂μ) =
    ∫ z, expOUFibreMomentWeakIntegrand γ κ θ σ ρ (ℓ s) φ w z ∂law s
  calc
    _ = (∫ z, c.generator ψ (s,z) ∂law s) :=
      (planarPathMarginal_integral d.T hT.le P s _ hg).symm
    _ = _ := integral_congr_ae (ae_of_all _ (heq ⟨hs.1.le,hs.2.trans t.2.2⟩))

end DufetelleMath.MathematicalFinance
