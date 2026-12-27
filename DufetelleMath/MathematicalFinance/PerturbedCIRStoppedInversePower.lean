/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarStoppedItoLyapunovBound
import DufetelleMath.MathematicalFinance.PerturbedCIRCompactLyapunovGenerator

/-! The inverse-power stopped expectation under positive perturbed CIR bounds. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

open LSV

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

local notation "Θ" => Icc (0 : ℝ) d.T
local notation "ν" => μ.prod (volume.restrict (Ioc 0 d.T))
local notation "t₀" => (⟨0,le_rfl,hT.le⟩ : Θ)

/-- The compact stopped inverse-power test has an expectation bound controlled
by the original initial inverse moment, uniformly in the chosen positive interval. -/
theorem cirStoppedInversePower_from_boundedIto
    (X : Ω → C(Θ,ℝ)) (hX : Measurable X) (τ : Ω → Θ) (hτ : Measurable τ)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    (A₁ B₁ : ℝ) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hBound : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      let x := X w.1 (scalarTimeClamp d.T hT.le w.2)
      |σ (w.2,x)| ≤ A₁ ∧ |b (w.2,x)| ≤ B₁)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (P : BoundedScalarItoData μ ℱ R L)
    (hState : P.state = fun t ξ => X ξ (min t (τ ξ)))
    (hFields : ∀ᵐ w : Ω × ℝ ∂ν,
      P.diff w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => σ (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1 ∧
      P.drift w.2 w.1 = d.stoppedBracketDensity
          (fun r ξ => b (r,X ξ (scalarTimeClamp d.T hT.le r))) τ w.2 w.1)
    {l r p A B v : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hp : 0 < p) (hB : 0 ≤ B) (hF : (p+1)*v ≤ 2*A)
    (hLoc : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      let x := X w.1 (scalarTimeClamp d.T hT.le w.2)
      x ∈ Icc l r ∧ A-B*x ≤ b (w.2,x) ∧ σ (w.2,x)^2 ≤ v*x)
    (hInitial : ∀ᵐ ξ ∂μ, 0 < X ξ t₀)
    (hInitialMoment : Integrable (fun ξ => (X ξ t₀)^(-p)) μ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ y ∈ Icc l r, φ y = y^(-p)) ∧ (∀ y, 0 ≤ φ y) ∧
      ∀ t : Θ, (∫ ξ, Real.exp (-(p*B)*t.val)*φ (X ξ (min t (τ ξ))) ∂μ) ≤
        ∫ ξ, (X ξ t₀)^(-p) ∂μ := by
  obtain ⟨φ,hSmooth,hCompact,hΦ,hGenerator⟩ :=
    exists_cirCompactInversePowerLyapunovTest hl hlr hp hF
  have hGen : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ≤ (τ w.1).val →
      let x := X w.1 (scalarTimeClamp d.T hT.le w.2)
      σ (w.2,x)^2/2*deriv (deriv φ) x + b (w.2,x)*deriv φ x ≤ (p*B)*φ x := by
    filter_upwards [hLoc] with w hw hBefore
    obtain ⟨hx,hDrift,hDiff⟩ := hw hBefore
    exact (hGenerator _ hx).2 _ _ hDrift hDiff
  have hInitMeas : Measurable (fun ξ => φ (X ξ t₀)) :=
    hSmooth.continuous.measurable.comp
      (continuous_eval.measurable.comp (hX.prodMk measurable_const))
  have hInitBound : ∀ᵐ ξ ∂μ, φ (X ξ t₀) ≤ (X ξ t₀)^(-p) :=
    hInitial.mono fun ξ hξ => (hΦ _).2 hξ
  have hInitInt : Integrable (fun ξ => φ (X ξ t₀)) μ :=
    hInitialMoment.mono' hInitMeas.aestronglyMeasurable
      (hInitBound.mono fun ξ hξ => (Real.norm_of_nonneg (hΦ (X ξ t₀)).1).trans_le hξ)
  refine ⟨φ,hSmooth,hCompact,fun y hy => (hGenerator y hy).1,fun y => (hΦ y).1,fun t => ?_⟩
  have hStop := d.scalar_stopped_ito_lyapunov_bound (hT := hT) X hX τ hτ σ b hσ hb A₁ B₁ hA₁ hB₁
    hBound R L hR hL P hState hFields φ hSmooth hCompact (fun y => (hΦ y).1)
    (p*B) (mul_nonneg hp.le hB) hGen t
  exact hStop.trans (integral_mono_ae hInitInt hInitialMoment hInitBound)

end DufetelleMath.MathematicalFinance
