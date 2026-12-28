/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLowerFluxBudgets

/-! Diagonal energy decomposition of the physical light CIR variational form. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- At the light stationary weight the true form separates into the
principal energy, two affine gradient pairings, three score pairings,
and the bounded time reaction. All pairings use the closed spatial jet. -/
theorem cirLightLinearizedSpatialForm_diagonal {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    {a₀ : ℝ} (ha : a =ᵐ[cirEnergyMeasure ν rate j false] fun _ => a₀)
    (T K : Lp ℝ 2 (cirEnergyMeasure ν rate j false))
    (hT : let μ := cirEnergyMeasure ν rate j false
      T =ᵐ[μ] fun z => (D z*(rate*z.2/ν)+c z*(ν-rate*z.2))*
        cirClosedEnergyGraph_component ν rate μ 0 u z / Real.sqrt (rate*z.2/ν))
    (hK : let μ := cirEnergyMeasure ν rate j false
      let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
      K =ᵐ[μ] fun z => (D z*(rate*z.2/ν)+c z*(ν-rate*z.2)/2)*k z.1 / Real.sqrt (rate*z.2/ν)) :
    let μ := cirEnergyMeasure ν rate j false
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    let R := X-cirRankOneFactorLift hν hr j false false kx
    let d (z : ℝ × ℝ) := a₀/2*R z + c z/Real.sqrt (rate/ν)*Y z
    let s (z : ℝ × ℝ) := L z*(Real.sqrt (rate*z.2/ν)*S z)
    cirLinearizedSpatialForm hν hr ξ j false a D c L 0 q u u =
      (∫ z, d z*X z+ξ^2/2*(Y z)^2 ∂μ) +
      (⟪T, X⟫_ℝ-⟪K, X⟫_ℝ) +
      ((∫ z, d z*s z ∂μ)+ (∫ z, T z*s z ∂μ) - (∫ z, K z*s z ∂μ)) +
      ∫ z, q z*(S z)^2 ∂μ := by
  intro μ S X Y kx R d s
  let H := cirClosedEnergyGraph_hardyMul hν hr j false false u
  let Q := cirRankOneFactorLift hν hr j false false kx
  have hH : H =ᵐ[μ] fun z => Real.sqrt z.2*S z :=
    cirClosedEnergyGraph_hardyMul_ae hν hr j false false u
  have hR : R =ᵐ[μ] fun z => X z-Real.sqrt (rate*z.2/ν)*kx z.1 := by
    filter_upwards [Lp.coeFn_sub X Q, cirRankOneFactorLift_ae hν hr j false false kx]
      with z hz hq
    change Q z = kx z.1*Real.sqrt (rate*z.2/ν) at hq
    rw [hz, Pi.sub_apply, hq, mul_comm (kx z.1)]
  have hD (f : Lp ℝ ⊤ μ) : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖f‖ := by
    have h : ∀ᵐ z ∂μ, ‖f z‖ₑ ≤ ‖f‖ₑ := by
      rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      exact ae_le_eLpNormEssSup
    exact h.mono fun z hz => by
      rw [← toReal_enorm, ← toReal_enorm]
      exact ENNReal.toReal_mono (by simp) hz
  let B := (Real.sqrt (rate/ν))⁻¹ • boundedRealLpMultiplier (Lp.aestronglyMeasurable c) (hD c) Y
  let A := (a₀/2) • R
  have hAB : (A+B : Lp ℝ 2 μ) =ᵐ[μ] d := by
    filter_upwards [Lp.coeFn_add A B, Lp.coeFn_smul (a₀/2) R,
      Lp.coeFn_smul (Real.sqrt (rate/ν))⁻¹
        (boundedRealLpMultiplier (Lp.aestronglyMeasurable c) (hD c) Y),
      boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable c) (hD c) Y]
      with z hz hA hB hb
    change A z = _ at hA
    change B z = _ at hB
    rw [hz, Pi.add_apply, hA, hB, Pi.smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul, hb, d, div_eq_mul_inv]
    ring
  let Ls := Real.sqrt (rate/ν) • boundedRealLpMultiplier (Lp.aestronglyMeasurable L) (hD L) H
  have hLs : (Ls : Lp ℝ 2 μ) =ᵐ[μ] s := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (rate/ν))
      (boundedRealLpMultiplier (Lp.aestronglyMeasurable L) (hD L) H),
      boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable L) (hD L) H, hH] with z hz hl hh
    change Ls z = _ at hz
    rw [hz, Pi.smul_apply]
    simp only [smul_eq_mul, hl, hh, s]
    rw [show rate*z.2/ν = (rate/ν)*z.2 by ring, Real.sqrt_mul (div_nonneg hr.le (by linarith))]
    ring
  have id₂ : MemLp d 2 μ := (Lp.memLp (A+B)).ae_eq hAB
  have is₂ : MemLp s 2 μ := (Lp.memLp Ls).ae_eq hLs
  have hF : cirLinearizedHorizontalFlux hν hr j false a D c u =ᵐ[μ]
      fun z => d z+T z-K z := by
    filter_upwards [cirLinearizedHorizontalFlux_ae hν hr j false a D c u, ha, hR, hT, hK]
      with z hz ha' hR' hT' hK'
    change R z = X z-Real.sqrt (rate*z.2/ν)*kx z.1 at hR'
    rw [hz, ha', show T z = _ from hT', show K z = _ from hK']
    dsimp only [d]
    rw [hR']
    ring
  have hSplit := cirLinearizedSpatialForm_integral hν hr ξ j false a D c L 0 q u u
  rw [hSplit]
  congr 1
  · have hPt : (fun z => cirLinearizedHorizontalFlux hν hr j false a D c u z *
        (X z+L z*Real.sqrt (rate*z.2/ν)*S z) +
        (ξ^2/2*Y z)*(Y z+(0 : Lp ℝ ⊤ μ) z*Real.sqrt z.2*S z)) =ᵐ[μ]
      ((d * (X : (ℝ × ℝ) → ℝ) + fun z => ξ^2/2*(Y z)^2) +
        ((T : (ℝ × ℝ) → ℝ)*(X : (ℝ × ℝ) → ℝ)-(K : (ℝ × ℝ) → ℝ)*(X : (ℝ × ℝ) → ℝ))) +
        (d*s+(T : (ℝ × ℝ) → ℝ)*s-(K : (ℝ × ℝ) → ℝ)*s) := by
      filter_upwards [hF, Lp.coeFn_zero ℝ ⊤ μ] with z hz h0
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      rw [hz, h0, Pi.zero_apply]
      dsimp only [s]
      ring
    change (∫ z, cirLinearizedHorizontalFlux hν hr j false a D c u z *
        (X z+L z*Real.sqrt (rate*z.2/ν)*S z) +
        (ξ^2/2*Y z)*(Y z+(0 : Lp ℝ ⊤ μ) z*Real.sqrt z.2*S z) ∂μ) = _
    have i0 := (id₂.integrable_mul (Lp.memLp X)).add ((Lp.memLp Y).integrable_sq.const_mul (ξ^2/2))
    have iT := (Lp.memLp T).integrable_mul (Lp.memLp X)
    have iK := (Lp.memLp K).integrable_mul (Lp.memLp X)
    have ids := id₂.integrable_mul is₂
    have iTs := (Lp.memLp T).integrable_mul is₂
    have iKs := (Lp.memLp K).integrable_mul is₂
    have h0 := integral_add (i0.add (iT.sub iK)) ((ids.add iTs).sub iKs)
    have h1 := integral_add i0 (iT.sub iK)
    have h2 := integral_sub iT iK
    have h3 := integral_sub (ids.add iTs) iKs
    have h4 := integral_add ids iTs
    rw [integral_congr_ae hPt]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h0 h1 h2 h3 h4 ⊢
    rw [h0, h1, h2, h3, h4, L2.inner_def, L2.inner_def]
    have hInner (p r : ℝ) : ⟪p, r⟫_ℝ = p*r := by rw [Real.inner_apply, mul_comm]
    simp only [hInner]
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by change q z*S z*S z = q z*(S z)^2; ring

end DufetelleMath.MathematicalFinance
