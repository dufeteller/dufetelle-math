/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.RelativeFibreBalance

/-! The exact four-remainder relative entropy balance at a fixed time
for two classical periodic densities with the same price marginal. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

/-- Two positive periodic spatial slices with the same scalar marginal.
The equality for time-dependent solutions is proved by scalar uniqueness. -/
structure ClassicalRelativePair (d : PeriodicLSVCoefficients) where
  p₁ : ℝ × ℝ → ℝ
  p₂ : ℝ × ℝ → ℝ
  c₁ : ContDiff ℝ 2 p₁
  c₂ : ContDiff ℝ 2 p₂
  h₁ : ∀ z, 0 < p₁ z
  h₂ : ∀ z, 0 < p₂ z
  per₁ : PeriodicXY p₁ d.Lx d.Ly
  per₂ : PeriodicXY p₂ d.Lx d.Ly
  common : marginal d.Ly p₁ = marginal d.Ly p₂

namespace ClassicalRelativePair

variable {d : PeriodicLSVCoefficients} (s : ClassicalRelativePair d)

def price : ℝ → ℝ := marginal d.Ly s.p₁

def conditional (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := p z/s.price z.1

def tilt (_s : ClassicalRelativePair d) (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  d.V z*p z/marginal d.Ly (fun w => d.V w*p w) z.1

def hx (z : ℝ × ℝ) : ℝ := partialX s.p₁ z/s.p₁ z-partialX s.p₂ z/s.p₂ z

def hy (z : ℝ × ℝ) : ℝ := partialY s.p₁ z/s.p₁ z-partialY s.p₂ z/s.p₂ z

def mean (x : ℝ) : ℝ := marginal d.Ly (fun z => s.tilt s.p₁ z*s.hx z) x

def M (_s : ClassicalRelativePair d) (p : ℝ × ℝ → ℝ) : ℝ → ℝ := classicalConditionalMoment d.Ly p d.V

def m (p : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := deriv (fun v => Real.log (s.M p v)) x

def L₀ (z : ℝ × ℝ) : ℝ := partialX s.p₂ z/s.p₂ z+partialX d.V z/d.V z

def L₂ (z : ℝ × ℝ) : ℝ :=
  partialX s.p₂ z/s.p₂ z-s.m s.p₂ z.1+deriv d.a z.1/d.a z.1+partialX d.V z/d.V z+1

def e (x : ℝ) : ℝ := marginal d.Ly
  (fun z => (s.tilt s.p₁ z-s.tilt s.p₂ z)*s.L₀ z) x

def J (z : ℝ × ℝ) : ℝ :=
  partialY d.classicalMixedKernel z+d.classicalMixedKernel z*(partialY s.p₂ z/s.p₂ z)

def C (z : ℝ × ℝ) : ℝ :=
  d.classicalMixedKernel z/Real.sqrt (s.M s.p₁ z.1)

def delta (x : ℝ) : ℝ := 1-s.M s.p₁ x/s.M s.p₂ x

def deltaRoot (x : ℝ) : ℝ :=
  (Real.sqrt (s.M s.p₁ x))⁻¹-(Real.sqrt (s.M s.p₂ x))⁻¹

def production (z : ℝ × ℝ) : ℝ :=
  s.p₁ z*(d.classicalPriceVariance s.p₁ z*(s.hx z-s.mean z.1)^2+
    2*s.C z*(s.hx z-s.mean z.1)*s.hy z+(d.eta z.2)^2*(s.hy z)^2)

def remainder (x : ℝ) : ℝ :=
  d.a x*s.price x*s.e x*s.mean x/2-
    d.a x*s.price x*s.delta x/2*marginal d.Ly (fun z => s.tilt s.p₁ z*s.hx z*s.L₂ z) x-
    s.price x*s.mean x*marginal d.Ly (fun z => s.conditional s.p₁ z*s.C z*s.hy z) x-
    s.price x*s.deltaRoot x*marginal d.Ly (fun z => s.conditional s.p₁ z*s.hx z*s.J z) x

theorem price_pos (x : ℝ) : 0 < s.price x := by
  have h := positive_period_integral (fun y => s.p₁ (x,y)) d.Ly d.hLy
    (s.c₁.continuous.comp (continuous_const.prodMk continuous_id)) (fun y => s.h₁ (x,y))
  simpa only [price,marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hLy.le] using h

theorem conditional_mass (p : ℝ × ℝ → ℝ) (hp : marginal d.Ly p = s.price) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, s.conditional p (x,y))=1 := by
  change (∫ y in Icc 0 d.Ly, p (x,y)/s.price x)=1
  rw [integral_div]
  change marginal d.Ly p x/s.price x=1
  rw [hp,div_self (s.price_pos x).ne']

theorem tilt_mass (p : ℝ × ℝ → ℝ) (cp : ContDiff ℝ 2 p) (hp : ∀ z, 0 < p z) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, s.tilt p (x,y))=1 := by
  have h := positive_period_integral (fun y => d.V (x,y)*p (x,y)) d.Ly d.hLy
    ((d.sV.continuous.mul cp.continuous).comp (continuous_const.prodMk continuous_id))
    (fun y => mul_pos (d.pV (x,y)) (hp (x,y)))
  have hpv : 0 < marginal d.Ly (fun z => d.V z*p z) x := by
    simpa only [marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hLy.le] using h
  change (∫ y in Icc 0 d.Ly, d.V (x,y)*p (x,y)/marginal d.Ly (fun z => d.V z*p z) x)=1
  rw [integral_div]
  exact div_self hpv.ne'

theorem tilted_price_weight (z : ℝ × ℝ) :
    s.price z.1*s.conditional s.p₁ z*d.classicalPriceVariance s.p₁ z =
      d.a z.1*s.price z.1*s.tilt s.p₁ z := by
  have hn : 0 < marginal d.Ly (fun w => d.V w*s.p₁ w) z.1 := by
    have h := positive_period_integral (fun y => d.V (z.1,y)*s.p₁ (z.1,y)) d.Ly d.hLy
      ((d.sV.continuous.mul s.c₁.continuous).comp (continuous_const.prodMk continuous_id))
      (fun y => mul_pos (d.pV (z.1,y)) (s.h₁ (z.1,y)))
    simpa only [marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hLy.le] using h
  unfold conditional PeriodicLSVCoefficients.classicalPriceVariance classicalConditionalMoment tilt
  change s.price z.1*(s.p₁ z/s.price z.1)*
    (d.a z.1*d.V z/(marginal d.Ly (fun w => d.V w*s.p₁ w) z.1/s.price z.1))=_
  field_simp [hn.ne',(s.price_pos z.1).ne']

theorem centered_moment_difference (x : ℝ) :
    s.m s.p₁ x-s.m s.p₂ x=s.mean x+s.e x :=
  classical_relative_log_moment_derivative d.Ly d.hLy s.p₁ s.p₂ d.V
    (s.c₁.of_le (by norm_num)) (s.c₂.of_le (by norm_num)) (d.sV.of_le (by simp))
    s.h₁ s.h₂ d.pV s.common x

theorem price_variance_difference (z : ℝ × ℝ) :
    d.classicalPriceVariance s.p₁ z-d.classicalPriceVariance s.p₂ z =
      d.classicalPriceVariance s.p₁ z*s.delta z.1 := by
  have h₁ := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy s.p₁ d.V s.c₁
    (d.sV.of_le (by simp)) s.h₁ d.pV s.per₁ d.per_V).2.2 z.1
  have h₂ := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy s.p₂ d.V s.c₂
    (d.sV.of_le (by simp)) s.h₂ d.pV s.per₂ d.per_V).2.2 z.1
  unfold PeriodicLSVCoefficients.classicalPriceVariance delta M
  field_simp [h₁.ne',h₂.ne']

/-- The factor integral of the two relative current pairings equals
the full quadratic production and the four remainder terms. -/
theorem fibre_balance (x : ℝ) :
    (∫ y in Icc 0 d.Ly,
      -s.hx (x,y)*(d.classicalXCurrent s.p₁ (x,y)-
        (s.p₁ (x,y)/s.p₂ (x,y))*d.classicalXCurrent s.p₂ (x,y))-
      s.hy (x,y)*(d.classicalYCurrent s.p₁ (x,y)-
        (s.p₁ (x,y)/s.p₂ (x,y))*d.classicalYCurrent s.p₂ (x,y))) =
      -marginal d.Ly s.production x/2+s.remainder x := by
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have cp₁ := s.c₁.continuous.comp cs
  have cp₂ := s.c₂.continuous.comp cs
  have cV := d.sV.continuous.comp cs
  have cPx₁ := (continuous_partialX_of_contDiff_one s.p₁ (s.c₁.of_le (by norm_num))).comp cs
  have cPx₂ := (continuous_partialX_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num))).comp cs
  have cPy₁ := (continuous_partialY_of_contDiff_one s.p₁ (s.c₁.of_le (by norm_num))).comp cs
  have cPy₂ := (continuous_partialY_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num))).comp cs
  have cf₁ := cPx₁.div cp₁ (fun y => (s.h₁ (x,y)).ne')
  have cf₂ := cPx₂.div cp₂ (fun y => (s.h₂ (x,y)).ne')
  have cg₁ := cPy₁.div cp₁ (fun y => (s.h₁ (x,y)).ne')
  have cg₂ := cPy₂.div cp₂ (fun y => (s.h₂ (x,y)).ne')
  have cℓ := ((smooth_partialX _ d.sV).continuous.comp cs).div cV (fun y => (d.pV (x,y)).ne')
  obtain ⟨cK,_⟩ := d.classicalMixedKernel_regular
  have cKy := (continuous_partialY_of_contDiff_one _ (cK.of_le (by norm_num))).comp cs
  have cA : Continuous (fun y => d.classicalPriceVariance s.p₁ (x,y)) :=
    (cV.const_mul (d.a x)).div_const (s.M s.p₁ x)
  have cL₂ : Continuous (fun y => s.L₂ (x,y)) :=
    ((((cf₂.sub (continuous_const (y := s.m s.p₂ x))).add
      (continuous_const (y := deriv d.a x/d.a x))).add cℓ).add (continuous_const (y := (1:ℝ))))
  have hc := relative_fibre_balance d.Ly (d.a x) (s.price x) (s.e x) (s.delta x) (s.deltaRoot x)
    (fun y => s.conditional s.p₁ (x,y)) (fun y => s.tilt s.p₁ (x,y))
    (fun y => d.classicalPriceVariance s.p₁ (x,y)) (fun y => s.C (x,y)) d.eta
    (fun y => s.hx (x,y)) (fun y => s.hy (x,y)) (fun y => s.L₂ (x,y)) (fun y => s.J (x,y))
    (cp₁.div_const (s.price x)) ((cV.mul cp₁).div_const (marginal d.Ly (fun w => d.V w*s.p₁ w) x))
    cA ((cK.continuous.comp cs).div_const (Real.sqrt (s.M s.p₁ x)))
    d.seta.continuous (cf₁.sub cf₂) (cg₁.sub cg₂) cL₂ (cKy.add ((cK.continuous.comp cs).mul cg₂))
    (s.tilt_mass s.p₁ s.c₁ s.h₁ x) (fun y => s.tilted_price_weight (x,y))
  change _ = -(∫ y in Icc 0 d.Ly, s.production (x,y))/2+s.remainder x
  have he (y : ℝ) : s.price x*s.conditional s.p₁ (x,y)=s.p₁ (x,y) := by
    unfold conditional
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (s.price_pos x).ne'
  simp only [he] at hc
  have hn : (∫ y in Icc 0 d.Ly,
    s.p₁ (x,y)*(-(d.classicalPriceVariance s.p₁ (x,y)*(s.hx (x,y)-(s.mean x+s.e x))/2+
      d.classicalPriceVariance s.p₁ (x,y)*s.delta x*s.L₂ (x,y)/2+s.C (x,y)*s.hy (x,y)+
      s.deltaRoot x*s.J (x,y))*s.hx (x,y)-(d.eta y)^2*(s.hy (x,y))^2/2)) =
    -(∫ y in Icc 0 d.Ly, s.production (x,y))/2+s.remainder x := by
    simp only [remainder,production,mean,marginal]
    linarith only [hc]
  rw [← hn]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  obtain ⟨hX,hY⟩ := d.classical_relative_currents s.p₁ s.p₂ s.c₁ s.c₂ s.h₁ s.h₂ s.per₁ s.per₂ (x,y)
  change d.classicalXCurrent s.p₁ (x,y)-s.p₁ (x,y)/s.p₂ (x,y)*d.classicalXCurrent s.p₂ (x,y) =
      s.p₁ (x,y)*(d.classicalPriceVariance s.p₁ (x,y)*(s.hx (x,y)-(s.m s.p₁ x-s.m s.p₂ x))/2+
        (d.classicalPriceVariance s.p₁ (x,y)-d.classicalPriceVariance s.p₂ (x,y))*s.L₂ (x,y)/2+
        s.C (x,y)*s.hy (x,y)+s.deltaRoot x*s.J (x,y)) at hX
  change d.classicalYCurrent s.p₁ (x,y)-s.p₁ (x,y)/s.p₂ (x,y)*d.classicalYCurrent s.p₂ (x,y) =
      s.p₁ (x,y)*(d.eta y)^2*s.hy (x,y)/2 at hY
  change -s.hx (x,y)*(d.classicalXCurrent s.p₁ (x,y)-
    (s.p₁ (x,y)/s.p₂ (x,y))*d.classicalXCurrent s.p₂ (x,y))-
    s.hy (x,y)*(d.classicalYCurrent s.p₁ (x,y)-
      (s.p₁ (x,y)/s.p₂ (x,y))*d.classicalYCurrent s.p₂ (x,y)) = _
  rw [hX,hY,s.centered_moment_difference,s.price_variance_difference]
  ring

end ClassicalRelativePair

end LSV
