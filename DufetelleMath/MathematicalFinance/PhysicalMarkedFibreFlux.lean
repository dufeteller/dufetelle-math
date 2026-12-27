/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FibreMassFluxDefect

/-! Return the weak flux remainders to the original density units. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

/-- The diagonal, crossed and CIR-weighted crossed forms of the exact density
remainder after subtraction of their fixed-surface linear variations. The
marks are expressed here in units of the original marginal `q`. In a CIR
product reference, `m` is the factor divided by its stationary mean and `c`
is the square root of that mean times the CIR diffusion multiplier. -/
theorem physicalMarkedFibreFlux_remainders_eq {q U W m f f' c : ℝ}
    (hq : 0 < q) (hU : 0 < U) (hW : 0 < W) (hm : 0 ≤ m) :
    let s := Real.sqrt U * Real.sqrt W
    let m' := m * (U / W)
    let K := m * (f / q)
    let K' := m * (f' / q) / W
    let H := Real.sqrt m * (f / q)
    let H' := Real.sqrt m * (f' / q) / s
    m' * f' - m * f - (m * (f'-f) + (U-W) * (m*f)) =
        q * (U*K'-K-(W*K'-K+(U-W)*K)) ∧
      Real.sqrt m' * f' - Real.sqrt m * f -
          (Real.sqrt m * (f'-f) + (U-W) * (Real.sqrt m*f)/2) =
        q * (U*H'-H-(s*H'-H+(U-W)*H/2)) ∧
      (c * Real.sqrt m) * (Real.sqrt m' * f' - Real.sqrt m * f -
          (Real.sqrt m * (f'-f) + (U-W) * (Real.sqrt m*f)/2)) =
        c * q * (s*K'-K-(W*K'-K+(U-W)*K/2)) := by
  intro s m' K K' H H'
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hU) (Real.sqrt_pos.mpr hW)
  have hrootW : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hroot' : Real.sqrt m' = Real.sqrt m * (Real.sqrt U / Real.sqrt W) := by
    change Real.sqrt (m*(U/W)) = _
    rw [Real.sqrt_mul hm,Real.sqrt_div hU.le]
  have hDiag : m*f = q*K := by dsimp only [K]; field_simp
  have hDiag' : m'*f' = q*U*K' := by dsimp only [m',K']; field_simp
  have hFix : m*f' = q*W*K' := by dsimp only [K']; field_simp
  have hCross : Real.sqrt m*f = q*H := by dsimp only [H]; field_simp
  have hCross' : Real.sqrt m'*f' = q*U*H' := by
    rw [hroot']
    dsimp only [H',s]
    field_simp [Real.sqrt_ne_zero'.mpr hU]
    rw [Real.sq_sqrt hU.le]
    ring
  have hCrossFix : Real.sqrt m*f' = q*s*H' := by dsimp only [H']; field_simp
  have hWeightedCross' : Real.sqrt m * (Real.sqrt m'*f') = q*s*K' := by
    rw [hroot']
    dsimp only [K',s]
    field_simp
    simp only [Real.sq_sqrt hm, Real.sq_sqrt hW.le]
    ring
  have hWeighted : Real.sqrt m * (Real.sqrt m*f) = m*f := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt hm]
  have hWeightedFix : Real.sqrt m * (Real.sqrt m*f') = m*f' := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt hm]
  refine ⟨?_,?_,?_⟩
  · rw [mul_sub,hDiag,hFix,hDiag']; ring
  · rw [mul_sub,hCross,hCrossFix,hCross']; ring
  · calc
      _ = c * (Real.sqrt m * (Real.sqrt m'*f') - Real.sqrt m * (Real.sqrt m*f) -
          (Real.sqrt m * (Real.sqrt m*f') - Real.sqrt m * (Real.sqrt m*f) +
            (U-W) * (Real.sqrt m * (Real.sqrt m*f))/2)) := by ring
      _ = _ := by rw [hWeightedCross', hWeighted, hWeightedFix, hDiag, hFix]; ring

/-- The factor multiplier in terms of its variance coefficient `ξ`,
including the endpoint `y = 0`. -/
theorem cirMultiplier_eq_normalizedProduct {ξ θ y : ℝ} (hξ : 0 ≤ ξ)
    (hθ : 0 < θ) (hy : 0 ≤ y) :
    Real.sqrt (ξ*y) = Real.sqrt (ξ*θ) * Real.sqrt (y/θ) := by
  rw [Real.sqrt_mul hξ, Real.sqrt_mul hξ, Real.sqrt_div hy]
  field_simp [Real.sqrt_ne_zero'.mpr hθ]

/-- The CIR normalization in terms of the diffusion coefficient `ξ` of
`ξ √y dW`. The constant multiplying the normalized square root is `ξ √θ`. -/
theorem cirDiffusionMultiplier_eq_normalizedProduct {ξ θ y : ℝ}
    (hθ : 0 < θ) (hy : 0 ≤ y) :
    ξ * Real.sqrt y = (ξ * Real.sqrt θ) * Real.sqrt (y/θ) := by
  rw [Real.sqrt_div hy]
  field_simp [Real.sqrt_ne_zero'.mpr hθ]

/-- Normalizing the variance factor by the new conditional mean changes its
reference value by the ratio of the two relative masses. -/
theorem calibratedBumpedFactorWeight_eq {q q' A A' value : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hA : 0 < A) (hA' : 0 < A') :
    value / (A'/q') = (value / (A/q)) * ((q'/q)/(A'/A)) := by
  field_simp

/-- The factor variation estimates in the original density units. Both
input densities and both signed marks have been divided by the original
price marginal `q`. The CIR coefficient `c` may be zero. At a CIR product
reference it is `ξ √θ`, which restores the physical `ξ √y` factor in the
third remainder via `cirDiffusionMultiplier_eq_normalizedProduct`. -/
theorem physicalMarkedFibreFlux_integral_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m p p' f f' : Ω → ℝ) {q c G : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (hmMeas : AEMeasurable m μ) (hfMeas : AEMeasurable f μ) (hf'Meas : AEMeasurable f' μ)
    (hm : ∀ᵐ x ∂μ, 0 ≤ m x) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (hp'₀ : ∀ᵐ x ∂μ, 0 ≤ p' x)
    (hp : Integrable p μ) (hp' : Integrable p' μ)
    (hTilt : Integrable (fun x => m x*p x) μ) (hTilt' : Integrable (fun x => m x*p' x) μ)
    (hP : (∫ x, p x ∂μ) = 1) (hM : (∫ x, m x*p x ∂μ) = 1)
    (hU : 0 < ∫ x, p' x ∂μ) (hW : 0 < ∫ x, m x*p' x ∂μ) (hG : 0 ≤ G)
    (hMark : ∀ᵐ x ∂μ, |f x| ≤ G*p x) (hMark' : ∀ᵐ x ∂μ, |f' x| ≤ G*p' x)
    (hDelta : Integrable (fun x => (1+m x)*|f' x-f x|) μ) :
    let U := ∫ x, p' x ∂μ
    let W := ∫ x, m x*p' x ∂μ
    let z := ∫ x, (1+m x)*|p' x-p x| ∂μ
    let zi := ∫ x, (1+m x)*|f' x-f x| ∂μ
    let nb := fun x => m x * (U/W)
    let P := fun x => q*f x
    let P' := fun x => q*f' x
    let RF := fun x => nb x * P' x - m x * P x -
      (m x * (P' x-P x) + (U-W) * (m x*P x))
    let RL := fun x => Real.sqrt (nb x) * P' x - Real.sqrt (m x) * P x -
      (Real.sqrt (m x) * (P' x-P x) + (U-W) * (Real.sqrt (m x)*P x)/2)
    (∫ x, |RF x| ∂μ) ≤ q*z*(zi+3*G*z) ∧
      (∫ x, |RL x| ∂μ) ≤ q*z*(zi/2+5*G*z) ∧
      (∫ x, |(c*Real.sqrt (m x))*RL x| ∂μ) ≤ c*q*z*(zi+5*G*z) := by
  intro U W z zi nb P P' RF RL
  let s := Real.sqrt U*Real.sqrt W
  let k := fun x => m x*f x
  let k' := fun x => m x*f' x/W
  let h := fun x => Real.sqrt (m x)*f x
  let h' := fun x => Real.sqrt (m x)*f' x/s
  let d := fun x => U*k' x-k x-(W*k' x-k x+(U-W)*k x)
  let l := fun x => U*h' x-h x-(s*h' x-h x+(U-W)*h x/2)
  let r := fun x => s*k' x-k x-(W*k' x-k x+(U-W)*k x/2)
  have he (x : Ω) (hx : 0 ≤ m x) :
      RF x = q*d x ∧ RL x = q*l x ∧ (c*Real.sqrt (m x))*RL x = c*q*r x := by
    have hqf : P x/q = f x := by dsimp only [P]; field_simp
    have hqf' : P' x/q = f' x := by dsimp only [P']; field_simp
    simpa only [hqf,hqf'] using
      physicalMarkedFibreFlux_remainders_eq (f := P x) (f' := P' x) (c := c) hq hU hW hx
  obtain ⟨_,_,hd,hl,hr,_,_,_⟩ := normalizedMarkedFibreFlux_integral_bounds μ m p p' f f' G
    hmMeas hfMeas hf'Meas hm hp₀ hp'₀ hp hp' hTilt hTilt' hP hM hU hW hG hMark hMark' hDelta
  have hqD := mul_le_mul_of_nonneg_left hd hq.le
  have hqL := mul_le_mul_of_nonneg_left hl hq.le
  have hcq : 0 ≤ c*q := mul_nonneg hc hq.le
  have hcR := mul_le_mul_of_nonneg_left hr hcq
  refine ⟨?_,?_,?_⟩
  · rw [integral_congr_ae (hm.mono fun x hx => congrArg abs (he x hx).1)]
    simp_rw [abs_mul,abs_of_pos hq,integral_const_mul]
    rw [mul_assoc q z]
    exact hqD
  · rw [integral_congr_ae (hm.mono fun x hx => congrArg abs (he x hx).2.1)]
    simp_rw [abs_mul,abs_of_pos hq,integral_const_mul]
    rw [mul_assoc q z]
    exact hqL
  · rw [integral_congr_ae (hm.mono fun x hx => congrArg abs (he x hx).2.2)]
    simp_rw [abs_mul,abs_of_pos hq,abs_of_nonneg hc,integral_const_mul]
    rw [mul_assoc (c*q) z]
    exact hcR

/-- The factor variation of the crossed flux tested with the actual CIR
volatility multiplier `ξ √y`. The factor fibre measure is supported on
nonnegative values and the reference factor mean is `θ`. -/
theorem cirMarkedFibreFlux_integral_bound
    (μ : Measure ℝ) (p p' f f' : ℝ → ℝ) {q ξ θ G : ℝ}
    (hq : 0 < q) (hξ : 0 ≤ ξ) (hθ : 0 < θ) (hy : ∀ᵐ y ∂μ, 0 ≤ y)
    (hfMeas : AEMeasurable f μ) (hf'Meas : AEMeasurable f' μ)
    (hp₀ : ∀ᵐ y ∂μ, 0 ≤ p y) (hp'₀ : ∀ᵐ y ∂μ, 0 ≤ p' y)
    (hp : Integrable p μ) (hp' : Integrable p' μ)
    (hTilt : Integrable (fun y => (y/θ)*p y) μ) (hTilt' : Integrable (fun y => (y/θ)*p' y) μ)
    (hP : (∫ y, p y ∂μ) = 1) (hM : (∫ y, (y/θ)*p y ∂μ) = 1)
    (hU : 0 < ∫ y, p' y ∂μ) (hW : 0 < ∫ y, (y/θ)*p' y ∂μ) (hG : 0 ≤ G)
    (hMark : ∀ᵐ y ∂μ, |f y| ≤ G*p y) (hMark' : ∀ᵐ y ∂μ, |f' y| ≤ G*p' y)
    (hDelta : Integrable (fun y => (1+y/θ)*|f' y-f y|) μ) :
    let U := ∫ y, p' y ∂μ
    let W := ∫ y, (y/θ)*p' y ∂μ
    let z := ∫ y, (1+y/θ)*|p' y-p y| ∂μ
    let zi := ∫ y, (1+y/θ)*|f' y-f y| ∂μ
    let bump := fun y => (y/θ)*(U/W)
    let RL := fun y => Real.sqrt (bump y)*(q*f' y) - Real.sqrt (y/θ)*(q*f y) -
      (Real.sqrt (y/θ)*(q*f' y-q*f y) + (U-W)*(Real.sqrt (y/θ)*(q*f y))/2)
    (∫ y, |(ξ*Real.sqrt y)*RL y| ∂μ) ≤ ξ*Real.sqrt θ*q*z*(zi+5*G*z) := by
  intro U W z zi bump RL
  have hm : AEMeasurable (fun y : ℝ => y/θ) μ := (measurable_id.div_const θ).aemeasurable
  have hm₀ := hy.mono fun y hy => div_nonneg hy hθ.le
  have hc : 0 ≤ ξ*Real.sqrt θ := mul_nonneg hξ (Real.sqrt_nonneg θ)
  have he : (fun y => |(ξ*Real.sqrt y)*RL y|) =ᵐ[μ]
      fun y => |((ξ*Real.sqrt θ)*Real.sqrt (y/θ))*RL y| := by
    filter_upwards [hy] with y hy
    rw [cirDiffusionMultiplier_eq_normalizedProduct hθ hy]
  rw [integral_congr_ae he]
  exact (physicalMarkedFibreFlux_integral_bounds μ (fun y => y/θ) p p' f f' hq hc
    hm hfMeas hf'Meas hm₀ hp₀ hp'₀ hp hp' hTilt hTilt' hP hM hU hW hG hMark hMark' hDelta).2.2

end DufetelleMath.MathematicalFinance
