/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalRelativeEntropyDissipation
import LSV.RectangleFisherL1

/-! The integrated relative entropy estimate for two classical spatial
slices with the same price marginal. -/

open MeasureTheory Set Filter

noncomputable section

namespace LSV.ClassicalRelativePair

variable {d : PeriodicLSVCoefficients} (s : ClassicalRelativePair d)

def entropy : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => s.p₁ (x,y)*Real.log (s.p₁ (x,y)/s.p₂ (x,y)))

def rateIntegrand (z : ℝ × ℝ) : ℝ :=
  -s.hx z*(d.classicalXCurrent s.p₁ z-(s.p₁ z/s.p₂ z)*d.classicalXCurrent s.p₂ z)-
    s.hy z*(d.classicalYCurrent s.p₁ z-(s.p₁ z/s.p₂ z)*d.classicalYCurrent s.p₂ z)

def entropyRate : ℝ := rectIntegral d.Lx d.Ly (fun x y => s.rateIntegrand (x,y))

theorem continuous_rateIntegrand : Continuous s.rateIntegrand := by
  obtain ⟨_,_,_,_,cX₁,_,cY₁,_⟩ := d.classicalCurrents_regular s.p₁ s.c₁ s.h₁ s.per₁
  obtain ⟨_,_,_,_,cX₂,_,cY₂,_⟩ := d.classicalCurrents_regular s.p₂ s.c₂ s.h₂ s.per₂
  have cr := s.c₁.continuous.div s.c₂.continuous (fun z => (s.h₂ z).ne')
  exact (s.continuous_hx.neg.mul (cX₁.continuous.sub (cr.mul cX₂.continuous))).sub
    (s.continuous_hy.mul (cY₁.continuous.sub (cr.mul cY₂.continuous)))

/-- The time Leibniz integrand of the relative entropy, after substitution
of the forward equations, gives exactly the integrated current pairing. -/
theorem entropyRate_eq_forward :
    (∫ z, d.classicalForward s.p₁ z*(1+Real.log (s.p₁ z/s.p₂ z))-
      s.p₁ z/s.p₂ z*d.classicalForward s.p₂ z ∂rectangleMeasure d.Lx d.Ly) = s.entropyRate := by
  obtain ⟨_,_,_,_,cX₁,perX₁,cY₁,perY₁⟩ := d.classicalCurrents_regular s.p₁ s.c₁ s.h₁ s.per₁
  obtain ⟨_,_,_,_,cX₂,perX₂,cY₂,perY₂⟩ := d.classicalCurrents_regular s.p₂ s.c₂ s.h₂ s.per₂
  let R := fun z => s.p₁ z/s.p₂ z
  let H := fun z => 1+Real.log (R z)
  let F₁ := d.classicalForward s.p₁
  let F₂ := d.classicalForward s.p₂
  have cR : Continuous R := s.c₁.continuous.div s.c₂.continuous (fun z => (s.h₂ z).ne')
  have cH : Continuous H :=
    continuous_const.add (cR.log (fun z => (div_pos (s.h₁ z) (s.h₂ z)).ne'))
  have cF₁ : Continuous F₁ := (continuous_partialX_of_contDiff_one _ cX₁).add
    (continuous_partialY_of_contDiff_one _ cY₁)
  have cF₂ : Continuous F₂ := (continuous_partialX_of_contDiff_one _ cX₂).add
    (continuous_partialY_of_contDiff_one _ cY₂)
  let X := fun z => s.hx z*(d.classicalXCurrent s.p₁ z-R z*d.classicalXCurrent s.p₂ z)
  let Y := fun z => s.hy z*(d.classicalYCurrent s.p₁ z-R z*d.classicalYCurrent s.p₂ z)
  have cX : Continuous X := s.continuous_hx.mul (cX₁.continuous.sub (cR.mul cX₂.continuous))
  have cY : Continuous Y := s.continuous_hy.mul (cY₁.continuous.sub (cR.mul cY₂.continuous))
  have h := rectangular_relative_flux_pairing d.Lx d.Ly d.hLx.le d.hLy.le
    s.p₁ s.p₂ _ _ _ _ s.h₁ s.h₂ s.per₁ s.per₂ perX₁.1 perX₂.1 perY₁.2 perY₂.2
    (s.c₁.of_le (by norm_num)) (s.c₂.of_le (by norm_num)) cX₁ cX₂ cY₁ cY₂
  change (∫ z, F₁ z*H z-R z*F₂ z ∂rectangleMeasure d.Lx d.Ly) = _
  have hi : rectIntegral d.Lx d.Ly (fun x y => F₁ (x,y)*H (x,y)-R (x,y)*F₂ (x,y)) =
      ∫ z, F₁ z*H z-R z*F₂ z ∂rectangleMeasure d.Lx d.Ly :=
    rectIntegral_eq_product_integral _ _ (fun z => F₁ z*H z-R z*F₂ z) ((cF₁.mul cH).sub (cR.mul cF₂))
  rw [← hi]
  change rectIntegral d.Lx d.Ly (fun x y => F₁ (x,y)*H (x,y)-R (x,y)*F₂ (x,y)) =
    rectIntegral d.Lx d.Ly (fun x y => s.rateIntegrand (x,y))
  rw [show (fun x y => s.rateIntegrand (x,y)) =
      (fun x y => (-1:ℝ)*X (x,y)+(-1:ℝ)*Y (x,y)) by funext x y; dsimp [rateIntegrand,X,Y,R]; ring]
  rw [rectIntegral_add d.Lx d.Ly (fun x y => (-1:ℝ)*X (x,y)) (fun x y => (-1:ℝ)*Y (x,y))
    (cX.const_mul (-1:ℝ)) (cY.const_mul (-1:ℝ)),
    rectIntegral_const_mul,rectIntegral_const_mul]
  simpa only [neg_one_mul, sub_eq_add_neg, F₁, F₂, PeriodicLSVCoefficients.classicalForward,
    H, R, X, Y, hx, hy] using h

/-- Decomposition of the spatial relative entropy into the conditional
relative entropies with their common price density. -/
theorem entropy_eq_conditional :
    s.entropy = ∫ x in Icc 0 d.Lx, s.price x*s.conditionalEntropy x := by
  unfold entropy rectIntegral conditionalEntropy marginal
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  change (∫ y in Icc 0 d.Ly, s.p₁ (x,y)*Real.log (s.p₁ (x,y)/s.p₂ (x,y))) =
    s.price x*(∫ y in Icc 0 d.Ly,
      s.conditional s.p₁ (x,y)*Real.log (s.conditional s.p₁ (x,y)/s.conditional s.p₂ (x,y)))
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  unfold conditional
  have hq := (s.price_pos x).ne'
  have hπ : s.p₁ (x,y)/s.price x/(s.p₂ (x,y)/s.price x)=s.p₁ (x,y)/s.p₂ (x,y) := by
    field_simp [hq,(s.h₂ (x,y)).ne']
  change s.p₁ (x,y)*Real.log (s.p₁ (x,y)/s.p₂ (x,y)) =
    s.price x*((s.p₁ (x,y)/s.price x)*
      Real.log (s.p₁ (x,y)/s.price x/(s.p₂ (x,y)/s.price x)))
  rw [hπ,← mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ hq]

theorem entropy_nonnegative : 0 ≤ s.entropy := by
  rw [s.entropy_eq_conditional]
  refine integral_nonneg (fun x => mul_nonneg (s.price_pos x).le ?_)
  have h := s.conditionalVariation_sq_le x
  linarith only [h,sq_nonneg (s.conditionalVariation x)]

theorem density_eq_of_entropy_zero (hL : s.entropy=0) :
    ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, s.p₁ z=s.p₂ z := by
  rw [s.entropy_eq_conditional] at hL
  have hnon (x : ℝ) : 0 ≤ s.conditionalEntropy x := by
    have h := s.conditionalVariation_sq_le x
    linarith only [h,sq_nonneg (s.conditionalVariation x)]
  have hi : IntegrableOn (fun x => s.price x*s.conditionalEntropy x) (Icc 0 d.Lx) :=
    (s.continuous_price.mul s.continuous_conditionalEntropy).integrableOn_Icc
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (s.price_pos x).le (hnon x)) hi).mp hL
  have h := hz.mono (fun x hx => (mul_eq_zero.mp hx).resolve_left (s.price_pos x).ne')
  have h' : ∀ᵐ x ∂volume.restrict (Icc 0 d.Lx), ∀ y ∈ Icc 0 d.Ly, s.p₁ (x,y)=s.p₂ (x,y) := by
    filter_upwards [h] with x hx
    have hsq := s.conditionalVariation_sq_le x
    change s.conditionalEntropy x=0 at hx
    rw [hx,mul_zero] at hsq
    have hv := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    let f := fun y => |s.conditional s.p₁ (x,y)-s.conditional s.p₂ (x,y)|
    have hc : Continuous f :=
      (((s.continuous_conditional s.p₁ s.c₁.continuous).sub
        (s.continuous_conditional s.p₂ s.c₂.continuous)).abs).comp
          (continuous_const.prodMk continuous_id)
    have hfv : (∫ y in Icc 0 d.Ly, f y)=0 := hv
    have hfy := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hc.integrableOn_Icc).mp hfv
    have hpair : (fun y => s.p₁ (x,y)) =ᵐ[volume.restrict (Icc 0 d.Ly)] (fun y => s.p₂ (x,y)) := by
      filter_upwards [hfy] with y hy
      change |s.p₁ (x,y)/s.price x-s.p₂ (x,y)/s.price x|=0 at hy
      exact (div_left_inj' (s.price_pos x).ne').mp (sub_eq_zero.mp (abs_eq_zero.mp hy))
    exact Measure.eqOn_Icc_of_ae_eq volume d.hLy.ne hpair
      (s.c₁.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (s.c₂.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  intro z hz
  have hpair : (fun x => s.p₁ (x,z.2)) =ᵐ[volume.restrict (Icc 0 d.Lx)] (fun x => s.p₂ (x,z.2)) :=
    h'.mono (fun x hx => hx z.2 hz.2)
  exact (Measure.eqOn_Icc_of_ae_eq volume d.hLx.ne hpair
    (s.c₁.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (s.c₂.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) hz.1

/-- The full fibre estimate yields the integrated differential bound
used for classical relative-entropy uniqueness. -/
theorem entropyRate_bound (ρstar a₀ D B m V : ℝ)
    (hρstar : ρstar < 1)
    (ha₀ : 0 < a₀) (ha : ∀ x ∈ Icc 0 d.Lx, a₀ ≤ d.a x)
    (hD : 6 ≤ D) (hB : 1 ≤ B) (hm : 0 < m) (haD : ∀ x ∈ Icc 0 d.Lx, d.a x ≤ D)
    (hD₁ : 2*V/m ≤ D) (hD₂ : Real.sqrt (V/m) ≤ D)
    (hD₃ : V/(2*m*Real.sqrt m) ≤ D) (hD₄ : (Real.sqrt m)⁻¹ ≤ D)
    (hρ : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, |d.rho z| ≤ ρstar)
    (hv : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, d.V z ∈ Icc m V)
    (hf : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, |partialX s.p₂ z/s.p₂ z| ≤ B)
    (hl : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, |partialX d.V z/d.V z| ≤ B)
    (hL₀ : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, |s.L₀ z| ≤ B)
    (hax : ∀ x ∈ Icc 0 d.Lx, |deriv d.a x/d.a x| ≤ B)
    (hJ : ∀ z ∈ Icc 0 d.Lx ×ˢ Icc 0 d.Ly, |s.J z| ≤ B) :
    let α := 1-ρstar
    let K := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D)
    s.entropyRate ≤ 2*(K+K^2/(α*a₀))*B^2*s.entropy := by
  intro α K
  let C := 2*(K+K^2/(α*a₀))*B^2
  have cL : Continuous (fun x => marginal d.Ly s.rateIntegrand x) :=
    continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun x y => s.rateIntegrand (x,y)) s.continuous_rateIntegrand
      (isCompact_Icc (a := (0:ℝ)) (b := d.Ly))
  have cR : Continuous (fun x => C*(s.price x*s.conditionalEntropy x)) :=
    (s.continuous_price.mul s.continuous_conditionalEntropy).const_mul C
  have iL : IntegrableOn (fun x => marginal d.Ly s.rateIntegrand x) (Icc 0 d.Lx) :=
    cL.integrableOn_Icc
  have iR : IntegrableOn (fun x => C*(s.price x*s.conditionalEntropy x)) (Icc 0 d.Lx) :=
    cR.integrableOn_Icc
  have h := integral_mono_ae iL iR (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hf' := s.fibre_entropy_dissipation x ρstar a₀ D B m V hρstar
      (fun y hy => hρ (x,y) ⟨hx,hy⟩) ha₀ (ha x hx) hD hB hm (haD x hx) hD₁ hD₂ hD₃ hD₄
      (fun y hy => hv (x,y) ⟨hx,hy⟩) (fun y hy => hf (x,y) ⟨hx,hy⟩)
      (fun y hy => hl (x,y) ⟨hx,hy⟩) (fun y hy => hL₀ (x,y) ⟨hx,hy⟩)
      (hax x hx) (fun y hy => hJ (x,y) ⟨hx,hy⟩)
    have hV : 0 ≤ s.scoreVariance x := by
      apply integral_nonneg
      intro y
      have hM := (classicalConditionalMoment_regular d.Lx d.Ly d.hLy s.p₁ d.V s.c₁
        (d.sV.of_le (by simp)) s.h₁ d.pV s.per₁ d.per_V).2.2 x
      have ht : 0 ≤ s.tilt s.p₁ (x,y) := by
        rw [s.tilt_eq_conditional s.p₁ rfl]
        exact div_nonneg (mul_nonneg (d.pV (x,y)).le
          (div_nonneg (s.h₁ (x,y)).le (s.price_pos x).le)) hM.le
      exact mul_nonneg ht (sq_nonneg _)
    have hx₀ := mul_nonneg (div_nonneg (sub_nonneg.mpr hρstar.le) (by norm_num : (0:ℝ) ≤ 4))
      (mul_nonneg (mul_nonneg (d.pa x).le (s.price_pos x).le) hV)
    have hy₀ : 0 ≤ marginal d.Ly (fun z => s.p₁ z*(d.eta z.2)^2*(s.hy z)^2) x :=
      integral_nonneg (fun y => mul_nonneg (mul_nonneg (s.h₁ (x,y)).le (sq_nonneg _)) (sq_nonneg _))
    have hz₀ := mul_nonneg (div_nonneg (sub_nonneg.mpr hρstar.le) (by norm_num : (0:ℝ) ≤ 2)) hy₀
    change marginal d.Ly s.rateIntegrand x ≤ C*(s.price x*s.conditionalEntropy x)
    have hb : marginal d.Ly s.rateIntegrand x = -marginal d.Ly s.production x/2+s.remainder x :=
      s.fibre_balance x
    rw [hb]
    dsimp only [C,α,K]
    dsimp only at hf'
    linarith only [hf',hx₀,hz₀])
  rw [integral_const_mul] at h
  change s.entropyRate ≤ C*s.entropy
  rw [s.entropy_eq_conditional]
  exact h

end LSV.ClassicalRelativePair
