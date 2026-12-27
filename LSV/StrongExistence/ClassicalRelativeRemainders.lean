/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeEntropyBalance
import LSV.StrongExistence.RelativeScoreIdentities
import LSV.StrongExistence.RelativeFibreEstimates

/-! The two marginal cancellations in the classical entropy proof. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV.ClassicalRelativePair

variable {d : PeriodicLSVCoefficients} (s : ClassicalRelativePair d)

/-- Differentiating the common scalar marginal cancels the average of
the relative price score against the first conditional law. -/
theorem conditional_price_score_mean_bound (x F : ℝ)
    (hF : ∀ y ∈ Icc 0 d.Ly, |partialX s.p₂ (x,y)/s.p₂ (x,y)| ≤ F) :
    |∫ y in Icc 0 d.Ly, s.conditional s.p₁ (x,y)*s.hx (x,y)| ≤
      F*(∫ y in Icc 0 d.Ly, |s.conditional s.p₁ (x,y)-s.conditional s.p₂ (x,y)|) := by
  let μ := volume.restrict (Icc 0 d.Ly)
  let π₁ := fun y => s.conditional s.p₁ (x,y)
  let π₂ := fun y => s.conditional s.p₂ (x,y)
  let f₂ := fun y => partialX s.p₂ (x,y)/s.p₂ (x,y)
  let dx := fun y => partialX s.p₁ (x,y)/s.price x
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have cp₁ := s.c₁.continuous.comp cs
  have cp₂ := s.c₂.continuous.comp cs
  have cx₁ := (continuous_partialX_of_contDiff_one s.p₁ (s.c₁.of_le (by norm_num))).comp cs
  have cx₂ := (continuous_partialX_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num))).comp cs
  have cf₂ : Continuous f₂ := cx₂.div cp₂ (fun y => (s.h₂ (x,y)).ne')
  have hf₂ : ∀ᵐ y ∂μ, ‖f₂ y‖ ≤ F :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy => by rw [Real.norm_eq_abs]; exact hF y hy)
  have he (y : ℝ) : π₁ y*s.hx (x,y) = dx y-π₁ y*f₂ y := by
    dsimp [π₁,dx,f₂,conditional,hx]
    field_simp [(s.h₁ (x,y)).ne',(s.h₂ (x,y)).ne',(s.price_pos x).ne']
  have hm : (∫ y, dx y ∂μ) = ∫ y, π₂ y*f₂ y ∂μ := by
    have hu (y : ℝ) : π₂ y*f₂ y=partialX s.p₂ (x,y)/s.price x := by
      dsimp [π₂,f₂,conditional]
      field_simp [(s.h₂ (x,y)).ne',(s.price_pos x).ne']
    simp_rw [hu]
    dsimp only [dx]
    simp_rw [integral_div]
    have h₁ := (marginal_derivative_of_contDiff_one d.Ly s.p₁ (s.c₁.of_le (by norm_num)) x).deriv
    have h₂ := (marginal_derivative_of_contDiff_one d.Ly s.p₂ (s.c₂.of_le (by norm_num)) x).deriv
    rw [s.common] at h₁
    exact congrArg (· / s.price x) (h₁.symm.trans h₂)
  exact (CommonMarginal.conditional_relative_score_marginal_mean (μ := μ) π₁ π₂ dx f₂ (fun y => s.hx (x,y)) F
    (cp₁.div_const (s.price x)).integrableOn_Icc (cp₂.div_const (s.price x)).integrableOn_Icc
    (cx₁.div_const (s.price x)).integrableOn_Icc cf₂.aestronglyMeasurable hf₂ hm (ae_of_all _ he)).2

/-- The factor mixed remainder only involves the difference of the
ordinary conditional laws, as in (15.31). -/
theorem mixed_remainder_cancellation (x : ℝ) :
    (∫ y in Icc 0 d.Ly, s.conditional s.p₁ (x,y)*s.C (x,y)*s.hy (x,y)) =
      -(Real.sqrt (s.M s.p₁ x))⁻¹*
        (∫ y in Icc 0 d.Ly, (s.conditional s.p₁ (x,y)-s.conditional s.p₂ (x,y))*s.J (x,y)) := by
  let p₁ := fun y => s.p₁ (x,y)
  let p₂ := fun y => s.p₂ (x,y)
  let D₁ := fun y => partialY s.p₁ (x,y)
  let D₂ := fun y => partialY s.p₂ (x,y)
  let K := fun y => d.classicalMixedKernel (x,y)
  let b := Real.sqrt (s.M s.p₁ x)
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have ds : ContDiff ℝ 1 (fun y : ℝ => (x,y)) := contDiff_const.prodMk contDiff_id
  have cps : ContDiff ℝ 1 p₁ := (s.c₁.of_le (by norm_num)).comp ds
  have dp₁ := hasDerivAt_partialY_slice_of_contDiff_one s.p₁ (s.c₁.of_le (by norm_num)) x
  have dp₂ := hasDerivAt_partialY_slice_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num)) x
  have hw₁ : HasPeriodicIntervalWeakDerivative d.Ly p₁ D₁ :=
    periodic_interval_weak_of_ac _ d.hLy _ _ _ EventuallyEq.rfl
      cps.contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [zero_add] using s.per₁.2 x 0) (ae_of_all _ dp₁)
  have cK : ContDiff ℝ ∞ K := by
    have ce : ContDiff ℝ ∞ (fun y : ℝ => (x,y)) := contDiff_const.prodMk contDiff_id
    have cv : ContDiff ℝ ∞ (fun y => d.a x*d.V (x,y)) :=
      contDiff_const.mul (d.sV.comp ce)
    exact (((d.srho.comp ce).mul d.seta).mul (cv.sqrt (fun y => (mul_pos (d.pa x) (d.pV (x,y))).ne')))
  have cD₂ := (continuous_partialY_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num))).comp cs
  have hK := d.classicalMixedKernel_regular
  have hc := CommonMarginal.relative_mixed_flux_cancellation d.hLy.le p₁ D₁ p₂ D₂ K hw₁
    (fun y => s.h₂ (x,y)) (s.c₂.continuous.comp cs) cD₂ dp₂ (s.per₂.2 x) cK (hK.2.2 x)
  have hder (y : ℝ) : deriv K y = partialY d.classicalMixedKernel (x,y) :=
    (hasDerivAt_partialY_slice_of_contDiff_one _ (hK.1.of_le (by norm_num)) x y).deriv
  simp_rw [hder] at hc
  change (∫ y in Icc 0 d.Ly, K y*(D₁ y-p₁ y*(D₂ y/p₂ y))) =
    -(∫ y in Icc 0 d.Ly, (p₁ y-p₂ y)*s.J (x,y)) at hc
  have hl (y : ℝ) :
      s.conditional s.p₁ (x,y)*s.C (x,y)*s.hy (x,y)=
        (1/(s.price x*b))*(K y*(D₁ y-p₁ y*(D₂ y/p₂ y))) := by
    dsimp [conditional,C,hy,b,K,D₁,D₂,p₁,p₂]
    have hM := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy s.p₁ d.V s.c₁
      (d.sV.of_le (by simp)) s.h₁ d.pV s.per₁ d.per_V).2.2 x
    have hb : 0 < Real.sqrt (s.M s.p₁ x) := Real.sqrt_pos.mpr hM
    field_simp [(s.price_pos x).ne',(s.h₁ (x,y)).ne',(s.h₂ (x,y)).ne',hb.ne']
  have hr (y : ℝ) :
      (s.conditional s.p₁ (x,y)-s.conditional s.p₂ (x,y))*s.J (x,y) =
        (s.price x)⁻¹*((p₁ y-p₂ y)*s.J (x,y)) := by
    dsimp [conditional,p₁,p₂]
    ring
  simp_rw [hl,hr,integral_const_mul,hc]
  dsimp only [b]
  ring

def scoreVariance (x : ℝ) : ℝ :=
  marginal d.Ly (fun z => s.tilt s.p₁ z*(s.hx z-s.mean z.1)^2) x

def conditionalVariation (x : ℝ) : ℝ :=
  marginal d.Ly (fun z => |s.conditional s.p₁ z-s.conditional s.p₂ z|) x

def conditionalEntropy (x : ℝ) : ℝ :=
  marginal d.Ly (fun z => s.conditional s.p₁ z*
    Real.log (s.conditional s.p₁ z/s.conditional s.p₂ z)) x

/-- On a factor fibre the original moment is the variance-weighted
mean of the ordinary conditional density. -/
theorem moment_integral (p : ℝ × ℝ → ℝ) (hp : marginal d.Ly p = s.price) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.V (x,y)*s.conditional p (x,y)) = s.M p x := by
  change (∫ y in Icc 0 d.Ly, d.V (x,y)*(p (x,y)/s.price x)) =
    marginal d.Ly (fun z => d.V z*p z) x/marginal d.Ly p x
  simp_rw [← mul_div_assoc]
  rw [integral_div,hp]
  rfl

theorem tilt_eq_conditional (p : ℝ × ℝ → ℝ) (hp : marginal d.Ly p = s.price) (z : ℝ × ℝ) :
    s.tilt p z = d.V z*s.conditional p z/s.M p z.1 := by
  unfold tilt conditional M classicalConditionalMoment
  rw [hp]
  field_simp [(s.price_pos z.1).ne']

/-- The comparison drift is bounded by the coefficient derivatives and
the classical comparison score. This uses the normalized moments and
preserves the separate moment of the comparison density. -/
theorem comparison_drift_bound (x B : ℝ) (hB : 1 ≤ B)
    (hf : ∀ y ∈ Icc 0 d.Ly, |partialX s.p₂ (x,y)/s.p₂ (x,y)| ≤ B)
    (hl : ∀ y ∈ Icc 0 d.Ly, |partialX d.V (x,y)/d.V (x,y)| ≤ B)
    (hL₀ : ∀ y ∈ Icc 0 d.Ly, |s.L₀ (x,y)| ≤ B)
    (ha : |deriv d.a x/d.a x| ≤ B) :
    ∀ y ∈ Icc 0 d.Ly, |s.L₂ (x,y)| ≤ 6*B := by
  let μ := volume.restrict (Icc 0 d.Ly)
  let π := fun y => s.conditional s.p₂ (x,y)
  let κ := fun y => s.tilt s.p₂ (x,y)
  let f₂ := fun y => partialX s.p₂ (x,y)/s.p₂ (x,y)
  have hc : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have cp := s.c₂.continuous.comp hc
  have cv := d.sV.continuous.comp hc
  have cf : Continuous f₂ :=
    ((continuous_partialX_of_contDiff_one s.p₂ (s.c₂.of_le (by norm_num))).comp hc).div cp
      (fun y => (s.h₂ (x,y)).ne')
  have cl : Continuous (fun y => s.L₀ (x,y)) :=
    cf.add (((smooth_partialX _ d.sV).continuous.comp hc).div cv (fun y => (d.pV (x,y)).ne'))
  have cπ : Continuous π := cp.div_const (s.price x)
  have cκ : Continuous κ := (cv.mul cp).div_const (marginal d.Ly (fun z => d.V z*s.p₂ z) x)
  have hM : 0 < s.M s.p₂ x := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy s.p₂ d.V s.c₂
    (d.sV.of_le (by simp)) s.h₂ d.pV s.per₂ d.per_V).2.2 x
  have hp₂ : marginal d.Ly s.p₂ = s.price := s.common.symm
  have aπ (y : ℝ) : |π y| = π y :=
    abs_of_nonneg (div_nonneg (s.h₂ (x,y)).le (s.price_pos x).le)
  have aκ (y : ℝ) : |κ y| = κ y := by
    change |s.tilt s.p₂ (x,y)| = s.tilt s.p₂ (x,y)
    rw [s.tilt_eq_conditional s.p₂ hp₂]
    exact abs_of_nonneg (div_nonneg (mul_nonneg (d.pV (x,y)).le
      (div_nonneg (s.h₂ (x,y)).le (s.price_pos x).le)) hM.le)
  have ht := CommonMarginal.abs_integral_mul_bounded κ (fun y => s.L₀ (x,y)) B
    cκ.integrableOn_Icc cl.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono (fun y hy => by rw [Real.norm_eq_abs]; exact hL₀ y hy))
  have hf' := CommonMarginal.abs_integral_mul_bounded π f₂ B
    cπ.integrableOn_Icc cf.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono (fun y hy => by rw [Real.norm_eq_abs]; exact hf y hy))
  have hk : (∫ y, κ y ∂μ)=1 := s.tilt_mass s.p₂ s.c₂ s.h₂ x
  have hp : (∫ y, π y ∂μ)=1 := s.conditional_mass s.p₂ hp₂ x
  have hkabs : (∫ y, |κ y| ∂μ)=1 := (integral_congr_ae (ae_of_all _ aκ)).trans hk
  have hpabs : (∫ y, |π y| ∂μ)=1 := (integral_congr_ae (ae_of_all _ aπ)).trans hp
  rw [hkabs,mul_one] at ht
  rw [hpabs,mul_one] at hf'
  have he (y : ℝ) : π y*f₂ y=partialX s.p₂ (x,y)/s.price x := by
    dsimp [π,f₂,conditional]
    field_simp [(s.price_pos x).ne',(s.h₂ (x,y)).ne']
  have htime : s.m s.p₂ x=(∫ y, κ y*s.L₀ (x,y) ∂μ)-(∫ y, π y*f₂ y ∂μ) := by
    simp_rw [he,integral_div]
    change s.m s.p₂ x=(∫ y, κ y*s.L₀ (x,y) ∂μ)-marginal d.Ly (partialX s.p₂) x/s.price x
    rw [← hp₂]
    exact classical_log_moment_as_tilt_mean _ d.hLy _ _ (s.c₂.of_le (by norm_num))
      (d.sV.of_le (by simp)) s.h₂ d.pV x
  have hm : |s.m s.p₂ x| ≤ 2*B := by
    rw [htime]
    exact (abs_sub _ _).trans ((add_le_add ht hf').trans_eq (by ring))
  intro y hy
  unfold L₂
  have h1 := abs_sub (partialX s.p₂ (x,y)/s.p₂ (x,y)) (s.m s.p₂ x)
  have h2 := abs_add_le (partialX s.p₂ (x,y)/s.p₂ (x,y)-s.m s.p₂ x) (deriv d.a x/d.a x)
  have h3 := abs_add_le (partialX s.p₂ (x,y)/s.p₂ (x,y)-s.m s.p₂ x+deriv d.a x/d.a x)
    (partialX d.V (x,y)/d.V (x,y))
  have h4 := abs_add_le (partialX s.p₂ (x,y)/s.p₂ (x,y)-s.m s.p₂ x+deriv d.a x/d.a x+
    partialX d.V (x,y)/d.V (x,y)) (1:ℝ)
  simp only [abs_one] at h4
  linarith only [h1,h2,h3,h4,hf y hy,hl y hy,hm,ha,hB]

/-- The conditional relative entropy controls the squared variation
distance with Pinsker's exact factor. -/
theorem conditionalVariation_sq_le (x : ℝ) :
    (s.conditionalVariation x)^2 ≤ 2*s.conditionalEntropy x := by
  let π₁ := fun y => s.conditional s.p₁ (x,y)
  let π₂ := fun y => s.conditional s.p₂ (x,y)
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have cπ₁ : Continuous π₁ := (s.c₁.continuous.comp cs).div_const (s.price x)
  have cπ₂ : Continuous π₂ := (s.c₂.continuous.comp cs).div_const (s.price x)
  have hπ₁ (y : ℝ) : 0 < π₁ y := div_pos (s.h₁ (x,y)) (s.price_pos x)
  have hπ₂ (y : ℝ) : 0 < π₂ y := div_pos (s.h₂ (x,y)) (s.price_pos x)
  have hi : IntegrableOn (fun y => π₁ y*Real.log (π₁ y/π₂ y)) (Icc 0 d.Ly) :=
    (cπ₁.mul ((cπ₁.div cπ₂ (fun y => (hπ₂ y).ne')).log
      (fun y => (div_pos (hπ₁ y) (hπ₂ y)).ne'))).integrableOn_Icc
  exact CommonMarginal.conditional_pinsker π₁ π₂ cπ₁.measurable cπ₂.measurable
    cπ₁.integrableOn_Icc cπ₂.integrableOn_Icc (ae_of_all _ (fun y => (hπ₁ y).le))
    (ae_of_all _ hπ₂) (s.conditional_mass s.p₁ rfl x) (s.conditional_mass s.p₂ s.common.symm x) hi

/-- At each classical price fibre the four remainders satisfy the
estimate preceding (15.33), with the sharp conditional Pinsker bound. -/
theorem fibre_remainder_bound (x D B m V : ℝ) (hD : 6 ≤ D) (hB : 1 ≤ B)
    (hm : 0 < m) (haD : d.a x ≤ D)
    (hD₁ : 2*V/m ≤ D) (hD₂ : Real.sqrt (V/m) ≤ D)
    (hD₃ : V/(2*m*Real.sqrt m) ≤ D) (hD₄ : (Real.sqrt m)⁻¹ ≤ D)
    (hv : ∀ y ∈ Icc 0 d.Ly, d.V (x,y) ∈ Icc m V)
    (hf : ∀ y ∈ Icc 0 d.Ly, |partialX s.p₂ (x,y)/s.p₂ (x,y)| ≤ B)
    (hl : ∀ y ∈ Icc 0 d.Ly, |partialX d.V (x,y)/d.V (x,y)| ≤ B)
    (hL₀ : ∀ y ∈ Icc 0 d.Ly, |s.L₀ (x,y)| ≤ B)
    (ha : |deriv d.a x/d.a x| ≤ B)
    (hJ : ∀ y ∈ Icc 0 d.Ly, |s.J (x,y)| ≤ B) :
    let K := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D)
    0 ≤ s.scoreVariance x ∧ (s.conditionalVariation x)^2 ≤ 2*s.conditionalEntropy x ∧
      s.remainder x ≤ K*s.price x*(B*s.conditionalVariation x*Real.sqrt (s.scoreVariance x)+
        B^2*(s.conditionalVariation x)^2) := by
  intro K
  let μ := volume.restrict (Icc 0 d.Ly)
  let π₁ := fun y => s.conditional s.p₁ (x,y)
  let π₂ := fun y => s.conditional s.p₂ (x,y)
  let κ := fun y => s.tilt s.p₁ (x,y)
  let v := fun y => d.V (x,y)
  let h := fun y => s.hx (x,y)
  let A₀ := fun y => s.L₀ (x,y)
  let A₂ := fun y => s.L₂ (x,y)
  let J := fun y => s.J (x,y)
  have cs : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have cp₁ := s.c₁.continuous.comp cs
  have cp₂ := s.c₂.continuous.comp cs
  have cv : Continuous v := d.sV.continuous.comp cs
  have cπ₁ : Continuous π₁ := cp₁.div_const (s.price x)
  have cπ₂ : Continuous π₂ := cp₂.div_const (s.price x)
  have cκ : Continuous κ := (cv.mul cp₁).div_const (marginal d.Ly (fun z => d.V z*s.p₁ z) x)
  have pπ₁ (y : ℝ) : 0 < π₁ y := div_pos (s.h₁ (x,y)) (s.price_pos x)
  have pπ₂ (y : ℝ) : 0 < π₂ y := div_pos (s.h₂ (x,y)) (s.price_pos x)
  have cfx₁ := ((continuous_partialX_of_contDiff_one _ (s.c₁.of_le (by norm_num))).comp cs).div
    cp₁ (fun y => (s.h₁ (x,y)).ne')
  have cfx₂ := ((continuous_partialX_of_contDiff_one _ (s.c₂.of_le (by norm_num))).comp cs).div
    cp₂ (fun y => (s.h₂ (x,y)).ne')
  have cfy₂ := ((continuous_partialY_of_contDiff_one _ (s.c₂.of_le (by norm_num))).comp cs).div
    cp₂ (fun y => (s.h₂ (x,y)).ne')
  have cℓ := ((smooth_partialX _ d.sV).continuous.comp cs).div cv (fun y => (d.pV (x,y)).ne')
  have ch : Continuous h := cfx₁.sub cfx₂
  have cA₀ : Continuous A₀ := cfx₂.add cℓ
  have cA₂ : Continuous A₂ :=
    ((((cfx₂.sub (continuous_const (y := s.m s.p₂ x))).add
      (continuous_const (y := deriv d.a x/d.a x))).add cℓ).add (continuous_const (y := (1:ℝ))))
  have cK := d.classicalMixedKernel_regular.1
  have cJ : Continuous J := ((continuous_partialY_of_contDiff_one _ (cK.of_le (by norm_num))).comp cs).add
    ((cK.continuous.comp cs).mul cfy₂)
  have hM₁ := s.moment_integral s.p₁ rfl x
  have hM₂ := s.moment_integral s.p₂ s.common.symm x
  have ht₁ (y : ℝ) : v y*π₁ y/s.M s.p₁ x=κ y :=
    (s.tilt_eq_conditional s.p₁ rfl (x,y)).symm
  have ht₂ (y : ℝ) : v y*π₂ y/s.M s.p₂ x=s.tilt s.p₂ (x,y) :=
    (s.tilt_eq_conditional s.p₂ s.common.symm (x,y)).symm
  have hmix : (∫ y, π₁ y*s.C (x,y)*s.hy (x,y) ∂μ) =
      -(Real.sqrt (s.M s.p₁ x))⁻¹*(∫ y, (π₁ y-π₂ y)*J y ∂μ) :=
    s.mixed_remainder_cancellation x
  have hiκ : Integrable (fun y => (v y*π₁ y/(∫ z, v z*π₁ z ∂μ))*h y) μ := by
    rw [show (∫ y, v y*π₁ y ∂μ)=s.M s.p₁ x from hM₁]
    simp_rw [ht₁]
    exact (cκ.mul ch).integrableOn_Icc
  have hivar : let κ₁ := fun y => v y*π₁ y/(∫ z, v z*π₁ z ∂μ)
      let c := ∫ y, κ₁ y*h y ∂μ
      Integrable (fun y => κ₁ y*(h y-c)^2) μ := by
    dsimp only
    rw [show (∫ y, v y*π₁ y ∂μ)=s.M s.p₁ x from hM₁]
    simp_rw [ht₁]
    exact (cκ.mul ((ch.sub (continuous_const (y := s.mean x))).pow 2)).integrableOn_Icc
  have bv : ∀ᵐ y ∂μ, v y ∈ Icc m V := (ae_restrict_mem measurableSet_Icc).mono hv
  have bA₀ : ∀ᵐ y ∂μ, ‖A₀ y‖ ≤ B := (ae_restrict_mem measurableSet_Icc).mono
    (fun y hy => by rw [Real.norm_eq_abs]; exact hL₀ y hy)
  have bA₂ : ∀ᵐ y ∂μ, ‖A₂ y‖ ≤ D*B := (ae_restrict_mem measurableSet_Icc).mono (fun y hy => by
    rw [Real.norm_eq_abs]
    exact (s.comparison_drift_bound x B hB hf hl hL₀ ha y hy).trans
      (mul_le_mul_of_nonneg_right hD (by linarith)))
  have bJ : ∀ᵐ y ∂μ, ‖J y‖ ≤ B := (ae_restrict_mem measurableSet_Icc).mono
    (fun y hy => by rw [Real.norm_eq_abs]; exact hJ y hy)
  have hm₁ := s.conditional_mass s.p₁ rfl x
  have hm₂ := s.conditional_mass s.p₂ s.common.symm x
  have h := CommonMarginal.relative_fibre_remainders_estimate (d.a x) (s.price x) D B m V v π₁ π₂ h A₀ A₂ J
    (d.pa x).le (s.price_pos x).le (by linarith) haD (by linarith) hm hD₁ hD₂ hD₃ hD₄
    cv.aestronglyMeasurable bv cπ₁.integrableOn_Icc cπ₂.integrableOn_Icc
    (ae_of_all _ (fun y => (pπ₁ y).le)) (ae_of_all _ (fun y => (pπ₂ y).le)) hm₁ hm₂
    ch.aestronglyMeasurable cA₀.aestronglyMeasurable cA₂.aestronglyMeasurable cJ.aestronglyMeasurable
    bA₀ bA₂ bJ (cπ₁.mul ch).integrableOn_Icc (s.conditional_price_score_mean_bound x B hf)
    hiκ hivar
  dsimp only at h
  rw [show (∫ y, v y*π₁ y ∂μ)=s.M s.p₁ x from hM₁,
    show (∫ y, v y*π₂ y ∂μ)=s.M s.p₂ x from hM₂] at h
  simp_rw [ht₁,ht₂] at h
  rw [← hmix] at h
  refine ⟨h.1,s.conditionalVariation_sq_le x,?_⟩
  convert h.2 using 1
  · dsimp only [remainder,delta,deltaRoot,e,mean,marginal]
    ring
  · rfl

end LSV.ClassicalRelativePair
