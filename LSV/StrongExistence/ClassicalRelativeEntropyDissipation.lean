/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeRemainders

/-! Absorption of the four classical comparison terms with the
original conditional Pinsker constant and correlated quadratic form. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalRelativePair

variable {d : PeriodicLSVCoefficients} (s : ClassicalRelativePair d)

theorem continuous_price : Continuous s.price :=
  (marginal_contDiff_two d.Ly _ s.c₁).continuous

theorem continuous_conditional (p : ℝ × ℝ → ℝ) (cp : Continuous p) :
    Continuous (s.conditional p) :=
  cp.div (s.continuous_price.comp continuous_fst) (fun z => (s.price_pos z.1).ne')

theorem continuous_tilt (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p)
    (hp : ∀ z, 0 < p z) : Continuous (s.tilt p) := by
  let N := marginal d.Ly (fun z => d.V z*p z)
  have hN (x : ℝ) : 0 < N x := by
    have h := positive_period_integral (fun y => d.V (x,y)*p (x,y)) d.Ly d.hLy
      ((d.sV.continuous.mul cp.continuous).comp (continuous_const.prodMk continuous_id))
      (fun y => mul_pos (d.pV (x,y)) (hp (x,y)))
    simpa only [N,marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hLy.le] using h
  exact (d.sV.continuous.mul cp.continuous).div
    ((marginal_contDiff_two d.Ly _ ((d.sV.of_le (by simp)).mul cp)).continuous.comp continuous_fst)
    (fun z => (hN z.1).ne')

theorem continuous_hx : Continuous s.hx :=
  ((continuous_partialX_of_contDiff_one _ (s.c₁.of_le (by norm_num))).div
    s.c₁.continuous (fun z => (s.h₁ z).ne')).sub
    ((continuous_partialX_of_contDiff_one _ (s.c₂.of_le (by norm_num))).div
      s.c₂.continuous (fun z => (s.h₂ z).ne'))

theorem continuous_hy : Continuous s.hy :=
  ((continuous_partialY_of_contDiff_one _ (s.c₁.of_le (by norm_num))).div
    s.c₁.continuous (fun z => (s.h₁ z).ne')).sub
    ((continuous_partialY_of_contDiff_one _ (s.c₂.of_le (by norm_num))).div
      s.c₂.continuous (fun z => (s.h₂ z).ne'))

theorem continuous_mean : Continuous s.mean :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => s.tilt s.p₁ (x,y)*s.hx (x,y))
    ((s.continuous_tilt s.p₁ s.c₁ s.h₁).mul s.continuous_hx) (isCompact_Icc (a := (0:ℝ)) (b := d.Ly))

theorem continuous_conditionalEntropy : Continuous s.conditionalEntropy := by
  have hπ₁ := s.continuous_conditional s.p₁ s.c₁.continuous
  have hπ₂ := s.continuous_conditional s.p₂ s.c₂.continuous
  have hp₁ (z : ℝ × ℝ) : 0 < s.conditional s.p₁ z := div_pos (s.h₁ z) (s.price_pos z.1)
  have hp₂ (z : ℝ × ℝ) : 0 < s.conditional s.p₂ z := div_pos (s.h₂ z) (s.price_pos z.1)
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun x y => s.conditional s.p₁ (x,y)*
      Real.log (s.conditional s.p₁ (x,y)/s.conditional s.p₂ (x,y)))
    (hπ₁.mul ((hπ₁.div hπ₂ (fun z => (hp₂ z).ne')).log
      (fun z => (div_pos (hp₁ z) (hp₂ z)).ne'))) (isCompact_Icc (a := (0:ℝ)) (b := d.Ly))

theorem quadratic_coercivity (x ρstar : ℝ)
    (hρ : ∀ y ∈ Icc 0 d.Ly, |d.rho (x,y)| ≤ ρstar) :
    (1-ρstar)*(d.a x*s.price x*s.scoreVariance x+
      marginal d.Ly (fun z => s.p₁ z*(d.eta z.2)^2*(s.hy z)^2) x) ≤
      marginal d.Ly s.production x := by
  let A := d.classicalPriceVariance s.p₁
  let U := fun z => Real.sqrt (A z)*(s.hx z-s.mean z.1)
  let W := fun z : ℝ × ℝ => d.eta z.2*s.hy z
  let p := s.p₁
  have hM := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy p d.V s.c₁
    (d.sV.of_le (by simp)) s.h₁ d.pV s.per₁ d.per_V)
  have hA (z : ℝ × ℝ) : 0 < A z := div_pos (mul_pos (d.pa z.1) (d.pV z)) (hM.2.2 z.1)
  have cA : Continuous A :=
    (((d.sa.continuous.comp continuous_fst).mul d.sV.continuous).div
      (hM.1.continuous.comp continuous_fst) (fun z => (hM.2.2 z.1).ne'))
  have cU : Continuous U := (Real.continuous_sqrt.comp cA).mul
    (s.continuous_hx.sub (s.continuous_mean.comp continuous_fst))
  have cW : Continuous W := (d.seta.continuous.comp continuous_snd).mul s.continuous_hy
  have cπ := s.c₁.continuous
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have hprod (z : ℝ × ℝ) :
      s.production z=p z*((U z)^2+2*d.rho z*U z*W z+(W z)^2) := by
    have hC : s.C z=d.rho z*d.eta z.2*Real.sqrt (A z) := by
      unfold C PeriodicLSVCoefficients.classicalMixedKernel
      change d.rho z*d.eta z.2*Real.sqrt (d.a z.1*d.V z)/Real.sqrt (s.M p z.1)=_
      rw [show A z=d.a z.1*d.V z/(s.M p z.1) from rfl,Real.sqrt_div (mul_pos (d.pa z.1) (d.pV z)).le]
      ring
    unfold production
    rw [hC]
    dsimp only [U,W]
    rw [mul_pow,mul_pow,Real.sq_sqrt (hA z).le]
    ring
  have hX (z : ℝ × ℝ) :
      p z*(U z)^2=d.a z.1*s.price z.1*(s.tilt s.p₁ z*(s.hx z-s.mean z.1)^2) := by
    have hp : s.price z.1*s.conditional s.p₁ z=p z := by
      unfold conditional
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ (s.price_pos z.1).ne'
    have hw := s.tilted_price_weight z
    rw [hp] at hw
    dsimp only [U]
    rw [mul_pow,Real.sq_sqrt (hA z).le,← mul_assoc,hw]
    ring
  have hY (z : ℝ × ℝ) : p z*(W z)^2=p z*(d.eta z.2)^2*(s.hy z)^2 := by
    dsimp only [W]
    rw [mul_pow,mul_assoc]
  have hQ : IntegrableOn (fun y => p (x,y)*((U (x,y))^2+2*d.rho (x,y)*U (x,y)*W (x,y)+(W (x,y))^2))
      (Icc 0 d.Ly) := by
    apply Continuous.integrableOn_Icc
    exact (cπ.mul (((cU.pow 2).add (((continuous_const.mul d.srho.continuous).mul cU).mul cW)).add
      (cW.pow 2))).comp cs
  have iX : IntegrableOn (fun y => p (x,y)*(U (x,y))^2) (Icc 0 d.Ly) :=
    ((cπ.mul (cU.pow 2)).comp cs).integrableOn_Icc
  have iY : IntegrableOn (fun y => p (x,y)*(W (x,y))^2) (Icc 0 d.Ly) :=
    ((cπ.mul (cW.pow 2)).comp cs).integrableOn_Icc
  have hle := integral_mono_ae ((iX.add iY).const_mul (1-ρstar)) hQ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change (1-ρstar)*(p (x,y)*(U (x,y))^2+p (x,y)*(W (x,y))^2) ≤ _
    have hh := mul_le_mul_of_nonneg_left
      (correlation_coercivity_uniform (d.rho (x,y)) ρstar (U (x,y)) (W (x,y)) (hρ y hy))
      (s.h₁ (x,y)).le
    linarith only [hh])
  change (∫ y in Icc 0 d.Ly, (1-ρstar)*(p (x,y)*(U (x,y))^2+p (x,y)*(W (x,y))^2)) ≤ _ at hle
  rw [integral_const_mul,integral_add iX iY] at hle
  simp_rw [hX,hY,← hprod] at hle
  rw [integral_const_mul] at hle
  exact hle

/-- The dissipative estimate on each price fibre, retaining the price
and factor energies with the coefficients of (15.33). -/
theorem fibre_entropy_dissipation (x ρstar a₀ D B m V : ℝ)
    (hρstar : ρstar < 1) (hρ : ∀ y ∈ Icc 0 d.Ly, |d.rho (x,y)| ≤ ρstar)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ d.a x)
    (hD : 6 ≤ D) (hB : 1 ≤ B) (hm : 0 < m) (haD : d.a x ≤ D)
    (hD₁ : 2*V/m ≤ D) (hD₂ : Real.sqrt (V/m) ≤ D)
    (hD₃ : V/(2*m*Real.sqrt m) ≤ D) (hD₄ : (Real.sqrt m)⁻¹ ≤ D)
    (hv : ∀ y ∈ Icc 0 d.Ly, d.V (x,y) ∈ Icc m V)
    (hf : ∀ y ∈ Icc 0 d.Ly, |partialX s.p₂ (x,y)/s.p₂ (x,y)| ≤ B)
    (hl : ∀ y ∈ Icc 0 d.Ly, |partialX d.V (x,y)/d.V (x,y)| ≤ B)
    (hL₀ : ∀ y ∈ Icc 0 d.Ly, |s.L₀ (x,y)| ≤ B)
    (hax : |deriv d.a x/d.a x| ≤ B)
    (hJ : ∀ y ∈ Icc 0 d.Ly, |s.J (x,y)| ≤ B) :
    let α := 1-ρstar
    let K := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D);
    -marginal d.Ly s.production x/2+s.remainder x+
      α/4*(d.a x*s.price x*s.scoreVariance x)+
      α/2*marginal d.Ly (fun z => s.p₁ z*(d.eta z.2)^2*(s.hy z)^2) x ≤
        2*(K+K^2/(α*a₀))*B^2*(s.price x*s.conditionalEntropy x) := by
  intro α K
  have hα : 0 < α := sub_pos.mpr hρstar
  have hK : 0 ≤ K := by
    have hD₀ : 0 ≤ D := by linarith
    dsimp only [K]
    positivity
  obtain ⟨hV,hPinsker,hR⟩ :=
    s.fibre_remainder_bound x D B m V hD hB hm haD hD₁ hD₂ hD₃ hD₄ hv hf hl hL₀ hax hJ
  change s.remainder x ≤ K*s.price x*(B*s.conditionalVariation x*Real.sqrt (s.scoreVariance x)+
    B^2*(s.conditionalVariation x)^2) at hR
  have h := relative_entropy_fibre_absorption (B := B) ha₀ ha hα (s.price_pos x).le hK hV hPinsker
  have hp := s.quadratic_coercivity x ρstar hρ
  change α*(d.a x*s.price x*s.scoreVariance x+
    marginal d.Ly (fun z => s.p₁ z*(d.eta z.2)^2*(s.hy z)^2) x) ≤ _ at hp
  nlinarith only [hR,h,hp]

end LSV.ClassicalRelativePair
