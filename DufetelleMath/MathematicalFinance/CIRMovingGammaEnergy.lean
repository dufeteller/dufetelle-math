/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TiltedGammaMoments
import Foundations.Analysis.IntegratedDissipativeEnergy
import Foundations.MeasureTheory.CenteredDensityEnergy
import Foundations.Probability.GammaHardy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Horizontal, vertical and time terms of the moving gamma energy estimate. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Uniform horizontal coercivity on the moving gamma pivot.
The state remains centered against the original reference density.
The energy uses the normalized factor against the tilted density. -/
theorem gammaTilt_horizontal_centered_energy_le
    {ν rate α : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hα : 0 ≤ α) (hA : α ≤ rate/4)
    (f : ℝ → ℝ) (mean : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hfπ : IntegrableOn (fun y => gammaPDFReal ν rate y*f y) (Ioi (0 : ℝ)))
    (hCenter : (∫ y in Ioi (0 : ℝ), gammaPDFReal ν rate y*f y) = 0)
    (hfK : IntegrableOn (fun y => gammaPDFReal (ν+1) (rate-α) y*f y) (Ioi (0 : ℝ)))
    (hMean : (∫ y in Ioi (0 : ℝ), gammaPDFReal (ν+1) (rate-α) y*f y) = mean)
    (hf₂ : IntegrableOn (fun y => gammaPDFReal (ν+1) (rate-α) y*(f y)^2) (Ioi (0 : ℝ))) :
    (∫ y in Ioi (0 : ℝ), (rate*y/ν)*gammaPDFReal ν (rate-α) y*(f y)^2) ≤
      (ν/(ν-1)*(4/3:ℝ)^(ν+1))*
        ∫ y in Ioi (0 : ℝ), (rate*y/ν)*gammaPDFReal ν (rate-α) y*(f y-mean)^2 := by
  let S := volume.restrict (Ioi (0 : ℝ))
  let π := gammaPDFReal ν rate
  let K := gammaPDFReal (ν+1) (rate-α)
  let d := rate/(rate-α)
  let C := ν/(ν-1)*(4/3:ℝ)^(ν+1)
  have hR : 0 < rate-α := by linarith
  have hV : 0 < ν := by linarith
  have hπ₁ : (∫ y, π y ∂S) = 1 := integral_gammaPDFReal_positive_eq_one hV hr
  have hK₁ : (∫ y, K y ∂S) = 1 := integral_gammaPDFReal_positive_eq_one (by positivity) hR
  have hπI : Integrable π S := by
    by_contra h
    rw [integral_undef h] at hπ₁
    norm_num at hπ₁
  have hKI : Integrable K S := by
    by_contra h
    rw [integral_undef h] at hK₁
    norm_num at hK₁
  have hSupp : ∀ᵐ y ∂S, 0 < y :=
    self_mem_ae_restrict (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hKpos : ∀ᵐ y ∂S, 0 < K y := hSupp.mono fun y hy => by
    change 0 < gammaPDFReal (ν+1) (rate-α) y
    rw [gammaPDFReal,ite_eq_left hy.le]
    positivity
  obtain ⟨hJ,hJS⟩ := integral_gammaPDFReal_sq_div_sizeBiasedTilt hν hr hα hA
  change (∫ y, (π y)^2/K y ∂S) = _ at hJ
  change (∫ y, (π y)^2/K y ∂S) ≤ C at hJS
  have hJI : Integrable (fun y => (π y)^2/K y) S := by
    by_contra h
    rw [integral_undef h] at hJ
    have hp : 0 < ν/(ν-1)*(rate/(rate-α))^(ν+1)*(rate/(rate+α))^(ν-1) :=
      mul_pos (mul_pos (div_pos hV (by linarith)) (Real.rpow_pos_of_pos (div_pos hr hR) _))
        (Real.rpow_pos_of_pos (div_pos hr (by linarith only [hr,hα])) _)
    exact hp.ne' hJ.symm
  have hP := (DufetelleMath.MeasureTheory.tiltedDensity_projection_coercivity S π K f mean hπI hπ₁ hKI hK₁
    hKpos hf hfπ hCenter hfK hMean hf₂ hJI).2
  have hE₀ : 0 ≤ ∫ y, K y*(f y-mean)^2 ∂S :=
    integral_nonneg_of_ae (hKpos.mono fun y hy => mul_nonneg hy.le (sq_nonneg _))
  have hJK : (∫ y, K y*(f y)^2 ∂S) ≤ C*∫ y, K y*(f y-mean)^2 ∂S :=
    hP.trans (mul_le_mul_of_nonneg_right hJS hE₀)
  have hd : 0 ≤ d := div_nonneg hr.le hR.le
  have hW (y : ℝ) (hy : 0 < y) :
      (rate*y/ν)*gammaPDFReal ν (rate-α) y = d*K y :=
    gammaPDFReal_tilted_normalizedFactor hV hr hR hy
  have he (g : ℝ → ℝ) :
      (∫ y, (rate*y/ν)*gammaPDFReal ν (rate-α) y*g y ∂S)
        = d*(∫ y, K y*g y ∂S) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hSupp] with y hy
    change (rate*y/ν)*gammaPDFReal ν (rate-α) y*g y = d*(K y*g y)
    rw [hW y hy,mul_assoc]
  change (∫ y, (rate*y/ν)*gammaPDFReal ν (rate-α) y*(f y)^2 ∂S) ≤
    C*∫ y, (rate*y/ν)*gammaPDFReal ν (rate-α) y*(f y-mean)^2 ∂S
  rw [he (fun y => (f y)^2),he (fun y => (f y-mean)^2)]
  exact (mul_le_mul_of_nonneg_left hJK hd).trans_eq (by ring)

open DufetelleMath.Probability

/-- On the gamma compact test core the vertical rank-one term can
be integrated by parts. Its coefficient has squared norm exactly
the shape parameter under the normalized gamma law. -/
theorem gammaTilt_vertical_rankOne_abs_le
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hS : HasCompactSupport u)
    (hSupp : tsupport u ⊆ Ioi 0) (hU : MemLp u 2 (gammaMeasure ν rate)) :
    |∫ y, y*gammaPDFReal ν rate y*deriv u y| ≤
      Real.sqrt ν * Real.sqrt (∫ y, (u y)^2 ∂gammaMeasure ν rate) := by
  let μ := gammaMeasure ν rate
  let φ := fun y : ℝ => rate*y-ν
  let m := fun y : ℝ => rate*y/ν
  have hν₀ : 0 < ν := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  obtain ⟨hM₁,hM₂,-⟩ := gammaMeasure_normalizedFactor_moments hν hr
  have hm : Integrable m μ := by
    by_contra h
    rw [integral_undef h] at hM₁
    norm_num at hM₁
  have hm₂ : Integrable (fun y => (m y)^2) μ := by
    by_contra h
    rw [integral_undef h] at hM₂
    exact (ne_of_gt (show 0 < 1+1/ν by positivity)) hM₂.symm
  have hφ (y : ℝ) : (φ y)^2 = ν^2*((m y)^2-2*m y+1) := by
    dsimp only [φ,m]
    field_simp [hν₀.ne']
    ring
  have hIφ : Integrable (fun y => (φ y)^2) μ := by
    have hi : Integrable (fun y => (m y)^2-2*m y+1) μ :=
      (hm₂.sub (hm.const_mul 2)).add (integrable_const 1)
    simpa only [hφ] using hi.const_mul (ν^2)
  have hIφEq : (∫ y, (φ y)^2 ∂μ) = ν := calc
    _ = ν^2*((∫ y, (m y)^2 ∂μ)-2*(∫ y, m y ∂μ)+(∫ _ : ℝ, (1 : ℝ) ∂μ)) := by
      have hsub : (∫ y, (m y)^2-2*m y ∂μ) = (∫ y, (m y)^2 ∂μ)-2*(∫ y, m y ∂μ) := by
        rw [integral_sub hm₂ (hm.const_mul 2),integral_const_mul]
      have hsum : (∫ y, (m y)^2-2*m y+1 ∂μ) = (∫ y, (m y)^2-2*m y ∂μ) +
          ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_add (hm₂.sub (hm.const_mul 2)) (integrable_const 1)
      simp_rw [hφ]
      rw [integral_const_mul,hsum,hsub]
    _ = _ := by
      rw [hM₂,hM₁,integral_const,probReal_univ,smul_eq_mul]
      field_simp [hν₀.ne']
      ring
  have hφM : AEStronglyMeasurable φ μ := by unfold φ; fun_prop
  have hφlp := (memLp_two_iff_integrable_sq hφM).mpr hIφ
  have hφAbs : MemLp (fun y => |φ y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) hφlp.abs
  have hUAbs : MemLp (fun y => |u y|) 2 μ := MemLp.ae_eq (ae_of_all _ fun _ => rfl) hU.abs
  have hCS : (∫ y, |φ y| * |u y| ∂μ) ≤
      Real.sqrt (∫ y, (φ y)^2 ∂μ)*Real.sqrt (∫ y, (u y)^2 ∂μ) := by
    simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (ae_of_all μ fun y => abs_nonneg (φ y)) (ae_of_all μ fun y => abs_nonneg (u y))
        (by simpa using hφAbs) (by simpa using hUAbs)
  rw [hIφEq] at hCS
  rw [integral_gammaPDFReal_centered_current_cancel u hu hS hSupp]
  have hEq :
      (∫ y, φ y*u y ∂μ) = ∫ y, (rate*y-ν)*gammaPDFReal ν rate y*u y := by
    dsimp only [μ]
    rw [gammaMeasure,show gammaPDF ν rate = fun y => ENNReal.ofReal (gammaPDFReal ν rate y) from rfl,
      integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal ν rate).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun y => φ y*u y)]
    simp_rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν₀ hr _),smul_eq_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [φ]; ring
  rw [← hEq]
  exact abs_integral_le_integral_abs.trans (by simp_rw [abs_mul]; exact hCS)

/-- The vertical crossed mean costs any prescribed fraction ζ of
the horizontal mean budget, with a remaining zeroth-order term.
The coefficient features the gamma shape, independent of the tilt rate. -/
theorem gammaTilt_vertical_rankOne_young
    {ν rate ζ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hζ : 0 < ζ)
    (k c : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hS : HasCompactSupport u) (hSupp : tsupport u ⊆ Ioi 0)
    (hU : MemLp u 2 (gammaMeasure ν rate)) :
    |k*c*(∫ y, y*gammaPDFReal ν rate y*deriv u y)| ≤
      ζ*k^2+(c^2*ν/(4*ζ))*(∫ y, (u y)^2 ∂gammaMeasure ν rate) := by
  let U := ∫ y, (u y)^2 ∂gammaMeasure ν rate
  let b := |c| * Real.sqrt ν * Real.sqrt U
  have hU₀ : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hb : b^2 = c^2*ν*U := by
    dsimp only [b]
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by linarith : 0 ≤ ν),Real.sq_sqrt hU₀]
  have hY : |k| *b ≤ ζ*k^2+b^2/(4*ζ) := by
    apply (le_of_mul_le_mul_right _ (show 0 < 4*ζ by positivity))
    have h := sq_nonneg (2*ζ* |k|-b)
    rw [show ∀ x y : ℝ, (x-y)^2 = x^2-2*x*y+y^2 by intros; ring] at h
    have hK : |k|^2 = k^2 := sq_abs k
    have hK' : (2*ζ* |k|)^2 = (2*ζ)^2*k^2 := by rw [mul_pow,hK]
    rw [hK'] at h
    rw [add_mul,div_mul_cancel₀ _ (show 4*ζ ≠ 0 by positivity)]
    nlinarith only [h]
  calc
    _ ≤ |k| *b := by
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (gammaTilt_vertical_rankOne_abs_le hν hr u hu hS hSupp hU)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by dsimp only [b,U]; ring)
    _ ≤ _ := hY
    _ = _ := by rw [hb]; dsimp only [U]; ring

/-- On the stated short time interval, the moving tilt consumes at
most half its initial value. The tilted gamma rate stays in its
fixed compact range. -/
theorem gammaMovingTilt_stays_in_range {a L t rate : ℝ}
    (ha : 0 ≤ a) (hL : 0 < L) (ht : 0 ≤ t) (hT : t ≤ a/(2*L)) :
    a/2 ≤ a-L*t ∧ a-L*t ≤ a ∧ rate-a ≤ rate-(a-L*t) ∧ rate-(a-L*t) ≤ rate := by
  have hLt : L*t ≤ a/2 := by
    have h := (le_div_iff₀ (show 0 < 2*L by positivity)).1 hT
    linarith only [h]
  have hLt₀ : 0 ≤ L*t := mul_nonneg hL.le ht
  constructor
  · linarith only [hLt]
  · exact ⟨by linarith only [hLt₀],by linarith only [hLt₀],by linarith only [hLt,ha]⟩

/-- Differentiating the moving gamma pivot produces the positive
weighted mass term with coefficient L. The identity keeps the
original reference measure in the integral. -/
theorem gammaMovingTilt_hasDerivAt_energy
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (factor : Y → ℝ) (u du : ℝ → Y → ℝ)
    (a L t₀ : ℝ) (S : Set ℝ) (hS : S ∈ 𝓝 t₀)
    (hY : ∀ᵐ y ∂μ, 0 ≤ factor y)
    (hDiff : ∀ᵐ y ∂μ, ∀ t ∈ S, HasDerivAt (u · y) (du t y) t)
    (D : Y → ℝ) (hD : Integrable D μ)
    (hMeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun y => Real.exp ((a-L*t)*factor y)*(u t y)^2) μ)
    (hInt : Integrable (fun y => Real.exp ((a-L*t₀)*factor y)*(u t₀ y)^2) μ)
    (hMixed : Integrable (fun y => Real.exp ((a-L*t₀)*factor y)*u t₀ y*du t₀ y) μ)
    (hMass : Integrable (fun y => Real.exp ((a-L*t₀)*factor y)*
      (Real.sqrt (factor y)*u t₀ y)^2) μ)
    (hDom : ∀ᵐ y ∂μ, ∀ t ∈ S,
      ‖2*(Real.exp ((a-L*t)*factor y)*u t y*du t y) -
        L*(Real.exp ((a-L*t)*factor y)*(Real.sqrt (factor y)*u t y)^2)‖ ≤ D y) :
    HasDerivAt (fun t => ∫ y, Real.exp ((a-L*t)*factor y)*(u t y)^2 ∂μ)
      (2*(∫ y, Real.exp ((a-L*t₀)*factor y)*u t₀ y*du t₀ y ∂μ)-
        L*(∫ y, Real.exp ((a-L*t₀)*factor y)*(Real.sqrt (factor y)*u t₀ y)^2 ∂μ)) t₀ := by
  let F := fun t y => Real.exp ((a-L*t)*factor y)*(u t y)^2
  let G := fun t y => 2*(Real.exp ((a-L*t)*factor y)*u t y*du t y) -
    L*(Real.exp ((a-L*t)*factor y)*(Real.sqrt (factor y)*u t y)^2)
  have hG : Integrable (G t₀) μ := (hMixed.const_mul 2).sub (hMass.const_mul L)
  have hPoint : ∀ᵐ y ∂μ, ∀ t ∈ S, HasDerivAt (F · y) (G t y) t := by
    filter_upwards [hY,hDiff] with y hy hd
    intro t ht
    have hAffine : HasDerivAt (fun s : ℝ => (a-L*s)*factor y) ((-L)*factor y) t := by
      simpa only [Pi.sub_apply,id_eq,mul_one,zero_sub] using
        ((hasDerivAt_const t a).sub ((hasDerivAt_id t).const_mul L)).mul_const (factor y)
    have hU : HasDerivAt (fun s => (u s y)^2) (du t y*u t y+u t y*du t y) t := by
      convert (hd t ht).mul (hd t ht) using 1
      funext q
      simp only [pow_two,Pi.mul_apply]
    have h := hAffine.exp.mul hU
    refine h.congr_deriv ?_
    dsimp only [F,G]
    rw [mul_pow,Real.sq_sqrt hy]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hS hMeas hInt hG.aestronglyMeasurable hDom hD hPoint).2
  refine h.congr_deriv ?_
  change (∫ y, G t₀ y ∂μ) = _
  dsimp only [G]
  rw [integral_sub (hMixed.const_mul 2) (hMass.const_mul L),integral_const_mul,integral_const_mul]

/-- The moving-pivot time term absorbs the variance-weighted mass
in the differential estimate while keeping both dissipative
integrals and the initial trace. -/
theorem gammaMovingTilt_integrated_energy_bound
    {s T : ℝ} (hsT : s ≤ T) (E state gradient mass source : ℝ → ℝ)
    {L c₀ c₁ g : ℝ} (hc₀ : 0 ≤ c₀) (hg : 0 ≤ g) (hL : 2*c₁ ≤ L)
    (hE : ContinuousOn E (Icc s T))
    (hG : Continuous gradient) (hM : Continuous mass) (hF : Continuous source)
    (hG₀ : ∀ t ∈ Icc s T, 0 ≤ gradient t) (hM₀ : ∀ t ∈ Icc s T, 0 ≤ mass t)
    (hF₀ : ∀ t ∈ Icc s T, 0 ≤ source t)
    (hDiff : ∀ t ∈ Ioo s T, HasDerivAt E (2*state t-L*mass t) t)
    (hFlux : ∀ t ∈ Ioo s T, state t+g*gradient t ≤ c₀*E t+c₁*mass t+source t) :
    ∀ t ∈ Icc s T,
      E t+2*g*(∫ z in s..t, gradient z)+(L-2*c₁)*(∫ z in s..t, mass z) ≤
        Real.exp (2*c₀*(t-s))*(E s+2*∫ z in s..t, source z) := by
  let D := fun t => 2*g*gradient t+(L-2*c₁)*mass t
  have hD : Continuous D := (continuous_const.mul hG).add (continuous_const.mul hM)
  have hD₀ (t : ℝ) (ht : t ∈ Icc s T) : 0 ≤ D t := by
    dsimp only [D]
    have hM' := hM₀ t ht
    have hG' := hG₀ t ht
    have hL' : 0 ≤ L-2*c₁ := sub_nonneg.mpr hL
    positivity
  have hb (t : ℝ) (ht : t ∈ Ioo s T) :
      ∃ d, HasDerivAt E d t ∧ d+1*D t ≤ (2*c₀)*E t+2*source t := by
    refine ⟨_,hDiff t ht,?_⟩
    dsimp only [D]
    linarith only [hFlux t ht]
  intro t ht
  have h := DufetelleMath.Analysis.dissipative_energy_le hsT E D source
    (show 0 ≤ 2*c₀ by positivity) zero_le_one zero_le_two hE hD.continuousOn hF.continuousOn
    hD₀ hF₀ hb t ht
  have hDint : (∫ z in s..t, D z) =
      2*g*(∫ z in s..t, gradient z)+(L-2*c₁)*(∫ z in s..t, mass z) := by
    have h₁ := (hG.intervalIntegrable (μ := volume) s t).const_mul (2*g)
    have h₂ := (hM.intervalIntegrable (μ := volume) s t).const_mul (L-2*c₁)
    exact (intervalIntegral.integral_add h₁ h₂).trans (by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul])
  rw [one_mul,hDint] at h
  linarith only [h]

private theorem cirCoupledQuadratic_lower {r ρ X Y : ℝ} (hr : |ρ| ≤ r) :
    (1-r)/2 * (X^2+Y^2) ≤ X^2/2 + ρ*X*Y + Y^2/2 := by
  have hr₀ := (abs_nonneg ρ).trans hr
  have hxy : |X*Y| ≤ (X^2+Y^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|X|-|Y|), sq_abs X, sq_abs Y]
  have hAbs : |ρ*X*Y| ≤ r*((X^2+Y^2)/2) := by
    rw [mul_assoc, abs_mul]
    exact mul_le_mul hr hxy (abs_nonneg _) hr₀
  have hNeg := (neg_le_neg hAbs).trans (neg_abs_le _)
  linarith only [hNeg]

/-- The principal correlated form on the moving gamma pivot retains the
margin `1-r` after controlling the centered horizontal energy by the
explicit gamma likelihood ratio. -/
theorem gammaTilt_principal_coercivity
    {ν rate α a ξ ρ r : ℝ} (hν : 1 < ν) (hrate : 0 < rate) (hα : 0 ≤ α) (hA : α ≤ rate/4)
    (ha : 0 ≤ a) (hρ : |ρ| ≤ r) (hr : r ≤ 1)
    (f g : ℝ → ℝ) (mean : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hfπ : IntegrableOn (fun y => gammaPDFReal ν rate y*f y) (Ioi (0 : ℝ)))
    (hCenter : (∫ y in Ioi (0 : ℝ), gammaPDFReal ν rate y*f y) = 0)
    (hfK : IntegrableOn (fun y => gammaPDFReal (ν+1) (rate-α) y*f y) (Ioi (0 : ℝ)))
    (hMean : (∫ y in Ioi (0 : ℝ), gammaPDFReal (ν+1) (rate-α) y*f y) = mean)
    (hf₂ : IntegrableOn (fun y => gammaPDFReal (ν+1) (rate-α) y*(f y)^2) (Ioi (0 : ℝ)))
    (hg₂ : IntegrableOn (fun y => gammaPDFReal ν (rate-α) y*(y*(g y)^2)) (Ioi (0 : ℝ))) :
    let density := gammaPDFReal ν (rate-α)
    let m (y : ℝ) := rate*y/ν
    let J := ν/(ν-1)*(4/3:ℝ)^(ν+1)
    (1-r)/2 * (a/J*(∫ y in Ioi (0 : ℝ), m y*density y*(f y)^2) +
      ξ^2*(∫ y in Ioi (0 : ℝ), density y*(y*(g y)^2))) ≤
    ∫ y in Ioi (0 : ℝ), density y *
      (a/2*m y*(f y-mean)^2 +
        ρ*ξ*Real.sqrt (a*rate/ν)*y*(f y-mean)*g y + ξ^2/2*y*(g y)^2) := by
  intro density m J
  let S := volume.restrict (Ioi (0 : ℝ))
  let K := gammaPDFReal (ν+1) (rate-α)
  let X y := Real.sqrt (a*m y)*(f y-mean)
  let Y y := ξ*Real.sqrt y*g y
  have hR : 0 < rate-α := by linarith
  have hν₀ : 0 < ν := by linarith
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hnonneg (y : ℝ) : 0 ≤ density y := gammaPDFReal_nonneg hν₀ hR y
  have hsupp : ∀ᵐ y ∂S, 0 < y := self_mem_ae_restrict (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hKInt : Integrable K S := by
    have hK₁ : (∫ y, K y ∂S) = 1 := integral_gammaPDFReal_positive_eq_one (by positivity) hR
    by_contra hn
    rw [integral_undef hn] at hK₁
    norm_num at hK₁
  have hKf : Integrable (fun y => K y*(f y-mean)^2) S := by
    have hE (y : ℝ) : K y*(f y-mean)^2 = K y*(f y)^2 - 2*mean*(K y*f y) + mean^2*K y := by ring
    exact ((hf₂.sub (hfK.const_mul (2*mean))).add (hKInt.const_mul (mean^2))).congr
      (Eventually.of_forall (fun y => (hE y).symm))
  have hX (y : ℝ) (hy : 0 < y) : density y*(X y)^2 = a*(m y*density y*(f y-mean)^2) := by
    have hm : 0 ≤ m y := div_nonneg (mul_nonneg hrate.le hy.le) hν₀.le
    dsimp only [X]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hm)]
    ring
  have hY (y : ℝ) (hy : 0 < y) : density y*(Y y)^2 = ξ^2*(density y*(y*(g y)^2)) := by
    dsimp only [Y]
    rw [mul_pow, mul_pow, Real.sq_sqrt hy.le]
    ring
  have hXY (y : ℝ) (hy : 0 < y) :
      ρ*X y*Y y = ρ*ξ*Real.sqrt (a*rate/ν)*y*(f y-mean)*g y := by
    dsimp only [X,Y]
    rw [show a*m y = (a*rate/ν)*y by dsimp only [m]; ring,
      Real.sqrt_mul (by positivity : 0 ≤ a*rate/ν)]
    calc
      _ = ρ*ξ*Real.sqrt (a*rate/ν)*(Real.sqrt y)^2*(f y-mean)*g y := by ring
      _ = _ := by rw [Real.sq_sqrt hy.le]
  have hEnergy : Integrable (fun y => m y*density y*(f y-mean)^2) S := by
    refine (hKf.const_mul (rate/(rate-α))).congr (hsupp.mono (fun y hy => ?_))
    change (rate/(rate-α))*(K y*(f y-mean)^2) = m y*density y*(f y-mean)^2
    rw [show m y*density y = (rate/(rate-α))*K y from
      gammaPDFReal_tilted_normalizedFactor hν₀ hrate hR hy, mul_assoc]
  have iX : Integrable (fun y => density y*(X y)^2) S :=
    (hEnergy.const_mul a).congr (hsupp.mono (fun y hy => (hX y hy).symm))
  have iY : Integrable (fun y => density y*(Y y)^2) S :=
    (hg₂.const_mul (ξ^2)).congr (hsupp.mono (fun y hy => (hY y hy).symm))
  have hmMeas : Measurable m := by unfold m; fun_prop
  have hXMeas : AEStronglyMeasurable X S :=
    ((by fun_prop : Measurable (fun y => Real.sqrt (a*m y))).aestronglyMeasurable).mul
      (hf.sub aestronglyMeasurable_const)
  have hYMeas : AEStronglyMeasurable Y S :=
    ((Real.continuous_sqrt.measurable.const_mul ξ).aestronglyMeasurable).mul hg
  have iCross := (DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le S density X Y
    (measurable_gammaPDFReal _ _).aestronglyMeasurable hXMeas hYMeas
    (Eventually.of_forall hnonneg) iX iY).1
  let Q y := density y*( (X y)^2/2 + ρ*X y*Y y + (Y y)^2/2)
  have iQ : Integrable Q S := by
    refine (((iX.const_mul (1/2)).add (iCross.const_mul ρ)).add (iY.const_mul (1/2))).congr
      (Eventually.of_forall (fun y => ?_))
    simp only [Pi.add_apply, Q]
    ring
  let C := (1-r)/2
  have hQ : (∫ y, C*(density y*(X y)^2+density y*(Y y)^2) ∂S) ≤ ∫ y, Q y ∂S := by
    refine integral_mono_ae ((iX.add iY).const_mul C) iQ (Eventually.of_forall (fun y => ?_))
    have hp := mul_le_mul_of_nonneg_left
      (cirCoupledQuadratic_lower (X := X y) (Y := Y y) hρ) (hnonneg y)
    convert hp using 1
    simp only [C]
    ring
  have hPrincipal : (fun y => Q y) =ᵐ[S]
      fun y => density y*(a/2*m y*(f y-mean)^2 +
        ρ*ξ*Real.sqrt (a*rate/ν)*y*(f y-mean)*g y + ξ^2/2*y*(g y)^2) := by
    filter_upwards [hsupp] with y hy
    have hm : 0 ≤ m y := div_nonneg (mul_nonneg hrate.le hy.le) hν₀.le
    dsimp only [Q]
    rw [hXY y hy]
    dsimp only [X,Y]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hm), mul_pow, mul_pow, Real.sq_sqrt hy.le]
    ring
  rw [integral_const_mul, integral_add iX iY, integral_congr_ae (hsupp.mono hX), integral_const_mul,
    integral_congr_ae (hsupp.mono hY), integral_const_mul, integral_congr_ae hPrincipal] at hQ
  have HX : (∫ y, m y*density y*(f y)^2 ∂S) ≤ J*(∫ y, m y*density y*(f y-mean)^2 ∂S) :=
    gammaTilt_horizontal_centered_energy_le hν hrate hα hA f mean hf hfπ hCenter hfK hMean hf₂
  have HX' : a/J*(∫ y, m y*density y*(f y)^2 ∂S) ≤ a*(∫ y, m y*density y*(f y-mean)^2 ∂S) := by
    exact (mul_le_mul_of_nonneg_left HX (div_nonneg ha hJ.le)).trans_eq (by field_simp [hJ.ne'])
  have hC : 0 ≤ C := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add HX' le_rfl) hC).trans hQ

end DufetelleMath.MathematicalFinance
