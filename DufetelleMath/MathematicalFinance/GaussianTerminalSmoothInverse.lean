/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Joint regularity of inverse Gaussian transports and their densities. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- If the Gaussian terminal Jacobian is nonzero, the inverse is as
smooth as the terminal map, jointly in the parameter and terminal value. -/
theorem contDiffAt_gaussianTerminal_inverse_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ ≃o ℝ) (p : E × ℝ) {n : ℕ∞ω} (hn : n ≠ 0) {j : ℝ} (hj : j ≠ 0)
    (hF : ContDiffAt ℝ n (fun z : E × ℝ => F z.1 z.2) (p.1,(F p.1).symm p.2))
    (hJ : HasDerivAt (F p.1) j ((F p.1).symm p.2)) :
    ContDiffAt ℝ n (fun z : E × ℝ => (F z.1).symm z.2) p := by
  let g := (F p.1).symm p.2
  let T := fun z : (E × ℝ) × ℝ => F z.1.1 z.2-z.1.2
  have hT : ContDiffAt ℝ n T (p,g) := by
    have h₀ : ContDiffAt ℝ n (fun z : (E × ℝ) × ℝ => z.1.1) (p,g) :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have h₁ : ContDiffAt ℝ n (fun z : (E × ℝ) × ℝ => z.1.2) (p,g) :=
      (contDiff_snd.comp contDiff_fst).contDiffAt
    have hZ : ContDiffAt ℝ n (fun z : (E × ℝ) × ℝ => F z.1.1 z.2) (p,g) := by
      change ContDiffAt ℝ n ((fun z : E × ℝ => F z.1 z.2) ∘
        (fun z : (E × ℝ) × ℝ => (z.1.1,z.2))) (p,g)
      exact ContDiffAt.comp (p,g) hF (h₀.prodMk contDiffAt_snd)
    exact hZ.sub h₁
  let L : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight j
  let R : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight j⁻¹
  have hSlice : HasFDerivAt (fun s : ℝ => (p,s)) (.inr ℝ (E × ℝ) ℝ) g := by
    have hMap : (0 : ℝ →L[ℝ] E × ℝ).prod (ContinuousLinearMap.id ℝ ℝ) = .inr ℝ (E × ℝ) ℝ := by
      apply ContinuousLinearMap.ext
      intro s
      rfl
    exact hMap ▸ (hasFDerivAt_const p (x := g)).prodMk (hasFDerivAt_id g)
  have hPartial : HasFDerivAt (fun s : ℝ => T (p,s)) L g := (hJ.sub_const p.2).hasFDerivAt
  have hFD := ((hT.differentiableAt hn).hasFDerivAt.comp g hSlice).fderiv
  change fderiv ℝ (fun s : ℝ => T (p,s)) g = _ at hFD
  rw [hPartial.fderiv] at hFD
  have hInv : (fderiv ℝ T (p,g) ∘L .inr ℝ (E × ℝ) ℝ).IsInvertible := by
    rw [← hFD]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := R)
    · apply ContinuousLinearMap.ext
      intro x
      change (x*j⁻¹)*j = x
      field_simp [hj]
    · apply ContinuousLinearMap.ext
      intro x
      change (x*j)*j⁻¹ = x
      field_simp [hj]
  have hLoc : hT.implicitFunction hn hInv =ᶠ[𝓝 p] fun z => (F z.1).symm z.2 := by
    filter_upwards [hT.eventually_apply_implicitFunction hn hInv] with z hz
    have hp : F p.1 g = p.2 := (F p.1).apply_symm_apply p.2
    change F z.1 (hT.implicitFunction hn hInv z)-z.2 = F p.1 g-p.2 at hz
    apply (F z.1).injective
    rw [(F z.1).apply_symm_apply]
    linarith only [hz,hp]
  exact (hT.contDiffAt_implicitFunction hn hInv).congr_of_eventuallyEq hLoc.symm

/-- Three jointly continuous terminal derivatives give two continuous
derivatives of the transported Gaussian density at fixed terminal value. -/
theorem contDiff_gaussianTerminal_density_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ ≃o ℝ) (J : E → ℝ → ℝ)
    (hF : ContDiff ℝ 3 (fun z : E × ℝ => F z.1 z.2))
    (hD : ∀ e g, HasDerivAt (F e) (J e g) g) (hPos : ∀ e g, 0 < J e g) :
    ContDiff ℝ 2 (fun p : E × ℝ => gaussianTransportDensity ((F p.1).symm p.2) (J p.1 ((F p.1).symm p.2))) := by
  let K := fun p : E × ℝ => fderiv ℝ (fun z : E × ℝ => F z.1 z.2) p ((0 : E),1)
  have hK (p : E × ℝ) : K p = J p.1 p.2 := by
    have hSub : HasDerivAt (fun t : ℝ => (p.1,t)) ((0 : E),1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have he := (((hF.differentiable (by norm_num)) p).hasFDerivAt.comp_hasDerivAt p.2 hSub).deriv
    change deriv (F p.1) p.2 = K p at he
    rw [(hD p.1 p.2).deriv] at he
    exact he.symm
  have hK₂ : ContDiff ℝ 2 K := (hF.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hInv : ContDiff ℝ 3 (fun z : E × ℝ => (F z.1).symm z.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact contDiffAt_gaussianTerminal_inverse_family F p (by norm_num)
      (hPos _ _).ne' hF.contDiffAt (hD _ _)
  have hJ₂ : ContDiff ℝ 2 (fun p : E × ℝ => J p.1 ((F p.1).symm p.2)) := by
    have he := hK₂.comp (contDiff_fst.prodMk (hInv.of_le (by norm_num)))
    rw [show K = (fun p : E × ℝ => J p.1 p.2) from funext hK] at he
    exact he
  have hGauss : ContDiff ℝ 2 (gaussianPDFReal 0 1) := by
    have he : gaussianPDFReal 0 1 = fun x : ℝ => (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(x^2)/2) := by
      funext x
      simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
    rw [he]
    have hE : ContDiff ℝ 2 (fun x : ℝ => Real.exp (-(x^2)/2)) :=
      Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)
    exact contDiff_const.mul hE
  exact (hGauss.comp (hInv.of_le (by norm_num))).div hJ₂ (fun p => (hPos _ _).ne')

end DufetelleMath.MathematicalFinance
