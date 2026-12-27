/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalFluxMaps
import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy

/-! Closed stationary CIR fluxes and their bounded variational spatial form. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- The square roots of the normalized factor and of its inverse are
square integrable under both stationary gamma pivot measures. -/
theorem cirRankOneFactorProfiles_memLp {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool) :
    let m (y : ℝ) := rate*y/ν
    let γ := (gammaMeasure ν rate).withDensity
      (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
    MemLp (fun y => Real.sqrt (m y)) 2 γ ∧ MemLp (fun y => (Real.sqrt (m y))⁻¹) 2 γ := by
  intro m γ
  let σ (y : ℝ) := if heavy then 1+y else 1
  let τ := gammaMeasure ν rate
  let K (y : ℝ) := (1+m y)^2/m y
  have hcσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hcm : Continuous m := by unfold m; fun_prop
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure τ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass τ := by unfold τ gammaMeasure; infer_instance
  have hpos : ∀ᵐ y ∂τ, 0 < m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, τ.ae_ne (0 : ℝ)] with y h₀ hy
    exact div_pos (mul_pos hr (lt_of_le_of_ne h₀ hy.symm)) hν₀
  have hAC : γ ≪ τ := withDensity_absolutelyContinuous τ _
  have hμpos : ∀ᵐ y ∂γ, 0 < m y := hAC.ae_le hpos
  have hσ₀ : ∀ᵐ y ∂τ, 0 ≤ σ y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy => by
    cases heavy <;> simp [σ]
    positivity
  have iK : Integrable K γ := by
    change Integrable K (τ.withDensity (fun y => ENNReal.ofReal (σ y)))
    rw [integrable_withDensity_iff hcσ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have i : Integrable (fun y => σ y * K y) τ := by
      cases heavy
      · simpa only [σ, Bool.false_eq_true, ↓reduceIte, one_mul] using
          (integral_gammaMeasure_rankOneKernel_moments hν hr).1
      · exact (integral_gammaMeasure_rankOneKernel_moments hν hr).2.2.1
    apply i.congr
    filter_upwards [hσ₀] with y hy
    rw [ENNReal.toReal_ofReal hy, mul_comm]
  have hb : Continuous (fun y => Real.sqrt (m y)) := Real.continuous_sqrt.comp hcm
  refine ⟨(memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr ?_,
    (memLp_two_iff_integrable_sq hb.measurable.inv.aestronglyMeasurable).mpr ?_⟩
  · apply iK.mono' (hb.pow 2).aestronglyMeasurable
    filter_upwards [hμpos] with y hy
    change ‖(Real.sqrt (m y))^2‖ ≤ K y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt hy.le]
    apply (le_div_iff₀ hy).mpr
    change m y*m y ≤ (1+m y)^2
    nlinarith only [hy.le]
  · have hm : AEStronglyMeasurable (fun y => ((Real.sqrt (m y))⁻¹)^2) γ :=
      hb.measurable.inv.aestronglyMeasurable.pow 2
    apply iK.mono' hm
    filter_upwards [hμpos] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow, Real.sq_sqrt hy.le]
    apply (le_div_iff₀ hy).mpr
    rw [inv_mul_cancel₀ hy.ne']
    nlinarith only [hy.le, sq_nonneg (m y)]

/-- Tensor lift of a price profile with the square root or the inverse square
root of the normalized factor. -/
noncomputable def cirRankOneFactorLift {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy inverse : Bool) :
    Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)) →L[ℝ]
      Lp ℝ 2 (cirEnergyMeasure ν rate j heavy) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let τ := γ.withDensity (fun y => ENNReal.ofReal (σ y))
  let m (y : ℝ) := rate*y/ν
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal hW
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure τ := IsLocallyFiniteMeasure.withDensity_ofReal hσ
  have h : MemLp (fun y => if inverse then (Real.sqrt (m y))⁻¹ else Real.sqrt (m y)) 2 τ := by
    cases inverse
    · exact (cirRankOneFactorProfiles_memLp hν hr heavy).1
    · exact (cirRankOneFactorProfiles_memLp hν hr heavy).2
  exact DufetelleMath.MeasureTheory.productL2TensorRight w h

/-- The bounded factor lift is the ordinary tensor product of the price
profile and the chosen factor weight almost everywhere. -/
theorem cirRankOneFactorLift_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy inverse : Bool)
    (u : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    cirRankOneFactorLift hν hr j heavy inverse u =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => u z.1 * (if inverse then (Real.sqrt (rate*z.2/ν))⁻¹ else Real.sqrt (rate*z.2/ν)) := by
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure (γ.withDensity (fun y => ENNReal.ofReal (σ y))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by cases heavy <;> simp [σ] <;> fun_prop)
  unfold cirRankOneFactorLift
  exact DufetelleMath.MeasureTheory.productL2TensorRight_ae _ _ u

/-- Horizontal rank-one update formed from the two actual gamma moments.
The three coefficients multiply the gradient lift, inverse-factor lift,
and direct factor lift respectively. -/
noncomputable def cirRankOneHorizontalFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖c z‖ ≤ C) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  let m := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let dx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
  let t := cirRankOneFactorLift hν hr j heavy false
  let i := cirRankOneFactorLift hν hr j heavy true
  (boundedRealLpMultiplier ha hA).comp (t.comp dx) +
    (boundedRealLpMultiplier hb hB).comp (i.comp m) + (boundedRealLpMultiplier hc hC).comp (t.comp m)

/-- The three bounded tensor lifts paired with price moments give the
pointwise normalized rank-one current. -/
theorem cirRankOneFluxFromMoments_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool)
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖c z‖ ≤ C)
    (k kx : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    let tx := cirRankOneFactorLift hν hr j heavy false kx
    let tk := cirRankOneFactorLift hν hr j heavy false k
    let ik := cirRankOneFactorLift hν hr j heavy true k
    ((boundedRealLpMultiplier ha hA tx + boundedRealLpMultiplier hb hB ik +
        boundedRealLpMultiplier hc hC tk : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
      : (ℝ × ℝ) → ℝ) =ᵐ[cirEnergyMeasure ν rate j heavy] fun z =>
        a z*kx z.1*Real.sqrt (rate*z.2/ν) +
          b z*k z.1*(Real.sqrt (rate*z.2/ν))⁻¹ + c z*k z.1*Real.sqrt (rate*z.2/ν) := by
  intro tx tk ik
  let ax := boundedRealLpMultiplier ha hA tx
  let bk := boundedRealLpMultiplier hb hB ik
  let ck := boundedRealLpMultiplier hc hC tk
  change (ax+bk+ck : Lp ℝ 2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (ax+bk) ck, Lp.coeFn_add ax bk,
    boundedRealLpMultiplier_ae ha hA tx, boundedRealLpMultiplier_ae hb hB ik,
    boundedRealLpMultiplier_ae hc hC tk, cirRankOneFactorLift_ae hν hr j heavy false kx,
    cirRankOneFactorLift_ae hν hr j heavy true k, cirRankOneFactorLift_ae hν hr j heavy false k]
    with z h₀ h₁ hax hbk hck htx hik htk
  change tx z = kx z.1 * Real.sqrt (rate*z.2/ν) at htx
  change ik z = k z.1 * (Real.sqrt (rate*z.2/ν))⁻¹ at hik
  change tk z = k z.1 * Real.sqrt (rate*z.2/ν) at htk
  rw [h₀, Pi.add_apply, h₁, Pi.add_apply, hax, hbk, hck, htx, hik, htk]
  ring

/-- The physical rank-one flux evaluates as the sum of the three
coefficient-weighted moment lifts, at either weight. -/
theorem cirRankOneHorizontalFlux_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b c : ℝ × ℝ → ℝ} {A B C : ℝ}
    (ha : AEStronglyMeasurable a (cirEnergyMeasure ν rate j heavy))
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hc : AEStronglyMeasurable c (cirEnergyMeasure ν rate j heavy))
    (hA : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖a z‖ ≤ A)
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (hC : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖c z‖ ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u
    let kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 u
    cirRankOneHorizontalFlux hν hr j heavy ha hb hc hA hB hC u
      =ᵐ[cirEnergyMeasure ν rate j heavy] fun z =>
        a z*kx z.1*Real.sqrt (rate*z.2/ν) +
          b z*k z.1*(Real.sqrt (rate*z.2/ν))⁻¹ + c z*k z.1*Real.sqrt (rate*z.2/ν) := by
  intro k kx
  exact cirRankOneFluxFromMoments_ae hν hr j heavy ha hb hc hA hB hC k kx

private theorem ae_norm_boundedLp {μ : Measure (ℝ × ℝ)} (b : Lp ℝ ⊤ μ) :
    ∀ᵐ z ∂μ, ‖b z‖ ≤ ‖b‖ := by
  have h : ∀ᵐ z ∂μ, ‖b z‖ₑ ≤ ‖b‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
    exact ae_le_eLpNormEssSup
  exact h.mono fun z hz => by
    rw [← toReal_enorm, ← toReal_enorm]
    exact ENNReal.toReal_mono (by simp) hz

private noncomputable def cirHorizontalLpMul {μ : Measure (ℝ × ℝ)} (b : Lp ℝ ⊤ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  boundedRealLpMultiplier (Lp.aestronglyMeasurable b) (ae_norm_boundedLp b)

/-- The local normalized horizontal current with the rank-one moment
terms moved to the supplied source. -/
noncomputable def cirLocalHorizontalFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  let μ := cirEnergyMeasure ν rate j heavy
  let U := cirClosedEnergyGraph_component ν rate μ 1
  let V := cirClosedEnergyGraph_component ν rate μ 2
  let A : Lp ℝ ⊤ μ := (1/2 : ℝ) • a
  let B : Lp ℝ ⊤ μ := ν • c
  let C : Lp ℝ ⊤ μ := (rate/ν) • D - rate • c
  let T := cirAffineHorizontalFlux hν hr j heavy
    (Lp.aestronglyMeasurable B) (Lp.aestronglyMeasurable C) (ae_norm_boundedLp B) (ae_norm_boundedLp C)
  (cirHorizontalLpMul A).comp U + (Real.sqrt (rate/ν))⁻¹ • (cirHorizontalLpMul c).comp V + T

/-- The original gamma moment terms of the normalized horizontal
linearization, to be treated as a known source at the heavy weight. -/
noncomputable def cirLinearizedRankOneFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  let μ := cirEnergyMeasure ν rate j heavy
  let A : Lp ℝ ⊤ μ := (1/2 : ℝ) • a
  let P : Lp ℝ ⊤ μ := (ν/2) • c
  let Q : Lp ℝ ⊤ μ := D-P
  cirRankOneHorizontalFlux hν hr j heavy (Lp.aestronglyMeasurable A)
    (Lp.aestronglyMeasurable P) (Lp.aestronglyMeasurable Q)
    (ae_norm_boundedLp A) (ae_norm_boundedLp P) (ae_norm_boundedLp Q)

/-- The true normalized horizontal current subtracts the rank-one
corrections from the local current. -/
noncomputable def cirLinearizedHorizontalFlux {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  cirLocalHorizontalFlux hν hr j heavy a D c - cirLinearizedRankOneFlux hν hr j heavy a D c

/-- The local normalized current keeps the price gradient, covariance,
and affine drift but uses only the jet of the supplied state. -/
theorem cirLocalHorizontalFlux_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let U := cirClosedEnergyGraph_component ν rate μ 1 u
    let V := cirClosedEnergyGraph_component ν rate μ 2 u
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    cirLocalHorizontalFlux hν hr j heavy a D c u =ᵐ[μ] fun z =>
      a z/2*U z + c z/Real.sqrt (rate/ν)*V z +
        (D z*m z.2+c z*(ν-rate*z.2))*S z/Real.sqrt (m z.2) := by
  intro μ m U V S
  let A : Lp ℝ ⊤ μ := (1/2 : ℝ) • a
  let B : Lp ℝ ⊤ μ := ν • c
  let C : Lp ℝ ⊤ μ := (rate/ν) • D - rate • c
  let T := cirAffineHorizontalFlux hν hr j heavy
    (Lp.aestronglyMeasurable B) (Lp.aestronglyMeasurable C) (ae_norm_boundedLp B) (ae_norm_boundedLp C) u
  let F := cirHorizontalLpMul A U
  let H := cirHorizontalLpMul c V
  let d := Real.sqrt (rate/ν)
  change (F+d⁻¹ • H+T : Lp ℝ 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (F+d⁻¹ • H) T, Lp.coeFn_add F (d⁻¹ • H), Lp.coeFn_smul d⁻¹ H,
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable A) (ae_norm_boundedLp A) U,
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (ae_norm_boundedLp c) V,
    cirAffineHorizontalFlux_ae hν hr j heavy (Lp.aestronglyMeasurable B)
      (Lp.aestronglyMeasurable C) (ae_norm_boundedLp B) (ae_norm_boundedLp C) u,
    Lp.coeFn_smul (1/2 : ℝ) a, Lp.coeFn_smul ν c,
    Lp.coeFn_sub ((rate/ν) • D) (rate • c), Lp.coeFn_smul (rate/ν) D, Lp.coeFn_smul rate c]
    with z h₁ h₂ h₃ hF hH hT hA hB hC hD hc
  change F z = A z*U z at hF
  change H z = c z*V z at hH
  change T z = (B z+C z*z.2)*S z/Real.sqrt (m z.2) at hT
  change A z = _ at hA
  change B z = _ at hB
  change C z = _ at hC
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.smul_apply, hF, hH, hT,
    hA, hB, hC, Pi.sub_apply, hD, hc, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [smul_eq_mul, div_eq_mul_inv, m, d]
  ring

/-- In the closed energy graph the true horizontal current has its local
diffusion, covariance, affine drift and rank-one corrections, with the
original gamma moment and its normalized weak price derivative. -/
theorem cirLinearizedHorizontalFlux_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let U := cirClosedEnergyGraph_component ν rate μ 1 u
    let V := cirClosedEnergyGraph_component ν rate μ 2 u
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u
    let kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1 u
    cirLinearizedHorizontalFlux hν hr j heavy a D c u =ᵐ[μ] fun z =>
      a z/2 * (U z - Real.sqrt (m z.2)*kx z.1) + c z / Real.sqrt (rate/ν) * V z +
        ((D z*m z.2+c z*(ν-rate*z.2))*S z -
          (D z*m z.2+c z*(ν-rate*z.2)/2)*k z.1)/Real.sqrt (m z.2) := by
  intro μ m U V S k kx
  let A : Lp ℝ ⊤ μ := (1/2 : ℝ) • a
  let B : Lp ℝ ⊤ μ := ν • c
  let C : Lp ℝ ⊤ μ := (rate/ν) • D - rate • c
  let P : Lp ℝ ⊤ μ := (ν/2) • c
  let Q : Lp ℝ ⊤ μ := D-P
  let T := cirAffineHorizontalFlux hν hr j heavy
    (Lp.aestronglyMeasurable B) (Lp.aestronglyMeasurable C) (ae_norm_boundedLp B) (ae_norm_boundedLp C) u
  let R := cirRankOneHorizontalFlux hν hr j heavy (Lp.aestronglyMeasurable A)
    (Lp.aestronglyMeasurable P) (Lp.aestronglyMeasurable Q)
    (ae_norm_boundedLp A) (ae_norm_boundedLp P) (ae_norm_boundedLp Q) u
  let L := cirHorizontalLpMul A U
  let H := cirHorizontalLpMul c V
  let d := Real.sqrt (rate/ν)
  change (L + d⁻¹ • H + T - R : Lp ℝ 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (L+d⁻¹ • H+T) R, Lp.coeFn_add (L+d⁻¹ • H) T,
    Lp.coeFn_add L (d⁻¹ • H), Lp.coeFn_smul d⁻¹ H,
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable A) (ae_norm_boundedLp A) U,
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (ae_norm_boundedLp c) V,
    cirAffineHorizontalFlux_ae hν hr j heavy (Lp.aestronglyMeasurable B)
      (Lp.aestronglyMeasurable C) (ae_norm_boundedLp B) (ae_norm_boundedLp C) u,
    cirRankOneHorizontalFlux_ae hν hr j heavy (Lp.aestronglyMeasurable A)
      (Lp.aestronglyMeasurable P) (Lp.aestronglyMeasurable Q)
      (ae_norm_boundedLp A) (ae_norm_boundedLp P) (ae_norm_boundedLp Q) u,
    Lp.coeFn_smul (1/2 : ℝ) a, Lp.coeFn_smul ν c,
    Lp.coeFn_sub ((rate/ν) • D) (rate • c), Lp.coeFn_smul (rate/ν) D, Lp.coeFn_smul rate c,
    Lp.coeFn_smul (ν/2) c, Lp.coeFn_sub D P, cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy]
    with z h₁ h₂ h₃ h₄ hL hH hT hR hA hB hC hD hc hP hQ hz
  change L z = A z * U z at hL
  change H z = c z * V z at hH
  change T z = (B z + C z*z.2) * S z / Real.sqrt (m z.2) at hT
  change R z = A z*kx z.1*Real.sqrt (m z.2) + P z*k z.1*(Real.sqrt (m z.2))⁻¹ +
    Q z*k z.1*Real.sqrt (m z.2) at hR
  rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, Pi.smul_apply, hL, hH, hT, hR]
  change A z = _ at hA
  change B z = _ at hB
  change C z = _ at hC
  change P z = _ at hP
  change Q z = _ at hQ
  rw [hA, hB, hC, hP, hQ, Pi.sub_apply, hD, hc, Pi.smul_apply, Pi.smul_apply,
    Pi.sub_apply, hP, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [smul_eq_mul]
  have hm : 0 < m z.2 := div_pos (mul_pos hr hz) (by linarith)
  have hd : d ≠ 0 := (Real.sqrt_pos.2 (div_pos hr (by linarith))).ne'
  generalize h : Real.sqrt (m z.2) = s
  change _ = a z/2 * (U z - s*kx z.1) + c z/d * V z +
    ((D z*m z.2+c z*(ν-rate*z.2))*S z - (D z*m z.2+c z*(ν-rate*z.2)/2)*k z.1)/s
  have hs : s ≠ 0 := h ▸ (Real.sqrt_pos.2 hm).ne'
  have hsq : s^2 = m z.2 := h ▸ Real.sq_sqrt hm.le
  field_simp [hd, hs, show ν ≠ 0 by linarith]
  simp only [m] at hsq ⊢
  simp only [hsq]
  field_simp [show ν ≠ 0 by linarith]
  ring_nf
  rw [hsq]
  field_simp [show ν ≠ 0 by linarith]

/-- A bounded normalized flux pair defines a continuous bilinear energy
form when paired with bounded graph test coordinates. -/
noncomputable def cirEnergyFluxForm
    {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]
    (F G X Y : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :
    cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ :=
  let V := ↥(cirClosedEnergyGraph ν rate μ)
  let H := ↥(Lp ℝ 2 μ)
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let pair := (ContinuousLinearMap.compL ℝ V H ℝ).flip
  ((pair X).comp I).comp F + ((pair Y).comp I).comp G

/-- The variational form is exactly the integral of the two weighted
flux-coordinate products. -/
theorem cirEnergyFluxForm_integral
    {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]
    (F G X Y : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ)
    (u v : cirClosedEnergyGraph ν rate μ) :
    cirEnergyFluxForm F G X Y u v = ∫ z, (F u z * X v z + G u z * Y v z) ∂μ := by
  have hX := (Lp.memLp (F u)).integrable_mul (Lp.memLp (X v))
  have hY := (Lp.memLp (G u)).integrable_mul (Lp.memLp (Y v))
  change ⟪F u, X v⟫_ℝ + ⟪G u, Y v⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]
  simp only [Real.inner_apply]
  exact (integral_add (f := fun z => F u z * X v z) (g := fun z => G u z * Y v z) hX hY).symm

/-- The test-coordinate corrections come from the logarithmic price
weight and the derivative of the factor weight. -/
noncomputable def cirEnergyFluxTestCoordinate {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy vertical : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {b : ℝ × ℝ → ℝ} {B : ℝ}
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B) :
    let μ := cirEnergyMeasure ν rate j heavy
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  let μ := cirEnergyMeasure ν rate j heavy
  let S := (boundedRealLpMultiplier hb hB).comp (cirClosedEnergyGraph_hardyMul hν hr j heavy false)
  let i : Fin 3 := if vertical then 2 else 1
  cirClosedEnergyGraph_component ν rate μ i + (if vertical then 1 else Real.sqrt (rate/ν)) • S

/-- The corrected price or factor test coordinate is the actual weighted
derivative plus the indicated bounded coefficient times the weighted state. -/
theorem cirEnergyFluxTestCoordinate_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy vertical : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {b : ℝ × ℝ → ℝ} {B : ℝ}
    (hb : AEStronglyMeasurable b (cirEnergyMeasure ν rate j heavy))
    (hB : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, ‖b z‖ ≤ B)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let i : Fin 3 := if vertical then 2 else 1
    let q (y : ℝ) := if vertical then Real.sqrt y else Real.sqrt (rate*y/ν)
    cirEnergyFluxTestCoordinate hν hr j heavy vertical hb hB u =ᵐ[μ]
      fun z => cirClosedEnergyGraph_component ν rate μ i u z +
        b z * q z.2 * cirClosedEnergyGraph_component ν rate μ 0 u z := by
  intro μ i q
  let U := cirClosedEnergyGraph_hardyMul hν hr j heavy false u
  let S := boundedRealLpMultiplier hb hB U
  let C := cirClosedEnergyGraph_component ν rate μ i u
  let d := if vertical then 1 else Real.sqrt (rate/ν)
  change (C + d • S : Lp ℝ 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add C (d • S), Lp.coeFn_smul d S,
    boundedRealLpMultiplier_ae hb hB U,
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z h₁ h₂ h₃ h₄
  change U z = Real.sqrt z.2 * cirClosedEnergyGraph_component ν rate μ 0 u z at h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]
  cases vertical
  · simp only [q, d, Bool.false_eq_true, ↓reduceIte]
    rw [show rate*z.2/ν = (rate/ν)*z.2 by ring, Real.sqrt_mul (div_nonneg hr.le (by linarith))]
    ring
  · simp only [q, d, ↓reduceIte, one_mul, mul_assoc, C]

private noncomputable def addRealEnergyForms {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ := A+B

private noncomputable def cirEnergyFluxReactionForm
    {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]
    (F G X Y P Q : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ) :
    cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ :=
  addRealEnergyForms (cirEnergyFluxForm F G X Y) (cirEnergyFluxForm P 0 Q 0)

private noncomputable def cirSpatialFormFromHorizontal {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (F : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    V →L[ℝ] V →L[ℝ] ℝ :=
  let μ := cirEnergyMeasure ν rate j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
  let X := cirEnergyFluxTestCoordinate hν hr j heavy false
    (Lp.aestronglyMeasurable priceScore) (ae_norm_boundedLp priceScore)
  let Y := cirEnergyFluxTestCoordinate hν hr j heavy true
    (Lp.aestronglyMeasurable factorScore) (ae_norm_boundedLp factorScore)
  let M := (cirHorizontalLpMul reaction).comp S
  cirEnergyFluxReactionForm (ν := ν) (rate := rate) (μ := μ) F G X Y M S

/-- The spatial variational form of the normalized stationary CIR linearization.
The price test uses the negative relative log-weight score. The factor
test uses the relative log-factor-weight derivative. A bounded scalar
reaction can include the relative time derivative of the reference. -/
noncomputable def cirLinearizedSpatialForm {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    V →L[ℝ] V →L[ℝ] ℝ :=
  cirSpatialFormFromHorizontal hν hr ξ j heavy
    (cirLinearizedHorizontalFlux hν hr j heavy a D c) priceScore factorScore reaction

/-- The variational form of the local CIR equation, with the moment
current kept in the source. -/
noncomputable def cirLocalSpatialForm {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    V →L[ℝ] V →L[ℝ] ℝ :=
  cirSpatialFormFromHorizontal hν hr ξ j heavy
    (cirLocalHorizontalFlux hν hr j heavy a D c) priceScore factorScore reaction

private theorem cirSpatialFormFromHorizontal_integral {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (F : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let U := cirClosedEnergyGraph_component ν rate μ 1
    let V := cirClosedEnergyGraph_component ν rate μ 2
    cirSpatialFormFromHorizontal hν hr ξ j heavy F priceScore factorScore reaction u v =
      (∫ z, F u z *
        (U v z + priceScore z * Real.sqrt (m z.2) * S v z) +
        (ξ^2/2 * V u z) * (V v z + factorScore z * Real.sqrt z.2 * S v z) ∂μ) +
      ∫ z, reaction z * S u z * S v z ∂μ := by
  intro μ m S U V
  let G := (ξ^2/2) • V
  let X := cirEnergyFluxTestCoordinate hν hr j heavy false
    (Lp.aestronglyMeasurable priceScore) (ae_norm_boundedLp priceScore)
  let Y := cirEnergyFluxTestCoordinate hν hr j heavy true
    (Lp.aestronglyMeasurable factorScore) (ae_norm_boundedLp factorScore)
  let M := (cirHorizontalLpMul reaction).comp S
  change cirEnergyFluxForm F G X Y u v + cirEnergyFluxForm M 0 S 0 u v = _
  rw [cirEnergyFluxForm_integral]
  have hZero : cirEnergyFluxForm M 0 S 0 u v = ⟪M u, S v⟫_ℝ := by
    change ⟪M u, S v⟫_ℝ + ⟪(0 : Lp ℝ 2 μ), (0 : Lp ℝ 2 μ)⟫_ℝ = _
    simp
  rw [hZero, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j heavy false
      (Lp.aestronglyMeasurable priceScore) (ae_norm_boundedLp priceScore) v,
      cirEnergyFluxTestCoordinate_ae hν hr j heavy true
        (Lp.aestronglyMeasurable factorScore) (ae_norm_boundedLp factorScore) v,
      Lp.coeFn_smul (ξ^2/2) (V u)] with z hx hy hg
    change X v z = U v z + priceScore z * Real.sqrt (m z.2) * S v z at hx
    change Y v z = V v z + factorScore z * Real.sqrt z.2 * S v z at hy
    change G u z = _ at hg
    change F u z * X v z + G u z * Y v z = _
    rw [hx, hy, hg, Pi.smul_apply, smul_eq_mul]
  · apply integral_congr_ae
    filter_upwards [DufetelleMath.MeasureTheory.boundedRealLpMultiplier_ae
      (Lp.aestronglyMeasurable reaction) (ae_norm_boundedLp reaction) (S u)] with z hz
    change M u z = reaction z * S u z at hz
    change ⟪M u z, S v z⟫_ℝ = _
    rw [hz, Real.inner_apply]

/-- The form pairs the normalized horizontal and vertical currents with
the corresponding weighted tests and the reaction with the density test. -/
theorem cirLinearizedSpatialForm_integral {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let U := cirClosedEnergyGraph_component ν rate μ 1
    let V := cirClosedEnergyGraph_component ν rate μ 2
    cirLinearizedSpatialForm hν hr ξ j heavy a D c priceScore factorScore reaction u v =
      (∫ z, cirLinearizedHorizontalFlux hν hr j heavy a D c u z *
        (U v z + priceScore z * Real.sqrt (m z.2) * S v z) +
        (ξ^2/2 * V u z) * (V v z + factorScore z * Real.sqrt z.2 * S v z) ∂μ) +
      ∫ z, reaction z * S u z * S v z ∂μ :=
  cirSpatialFormFromHorizontal_integral hν hr ξ j heavy
    (cirLinearizedHorizontalFlux hν hr j heavy a D c) priceScore factorScore reaction u v

/-- The local form pairs the normalized horizontal and vertical currents with
the corresponding weighted tests and the reaction with the density test. -/
theorem cirLocalSpatialForm_integral {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (ξ j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c priceScore factorScore reaction : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u v : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let U := cirClosedEnergyGraph_component ν rate μ 1
    let V := cirClosedEnergyGraph_component ν rate μ 2
    cirLocalSpatialForm hν hr ξ j heavy a D c priceScore factorScore reaction u v =
      (∫ z, cirLocalHorizontalFlux hν hr j heavy a D c u z *
        (U v z + priceScore z * Real.sqrt (m z.2) * S v z) +
        (ξ^2/2 * V u z) * (V v z + factorScore z * Real.sqrt z.2 * S v z) ∂μ) +
      ∫ z, reaction z * S u z * S v z ∂μ :=
  cirSpatialFormFromHorizontal_integral hν hr ξ j heavy
    (cirLocalHorizontalFlux hν hr j heavy a D c) priceScore factorScore reaction u v

end DufetelleMath.MathematicalFinance
