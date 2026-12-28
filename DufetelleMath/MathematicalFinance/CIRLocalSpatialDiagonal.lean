/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! The diagonal of the local CIR form at either stationary weight. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- The local diagonal separates its true principal and affine
gradient terms from the two score tests and the scalar reaction. The
identity holds on the full closed spatial graph at either weight. -/
theorem cirLocalSpatialForm_diagonal {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c L σ q : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (T : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
    (hT : let μ := cirEnergyMeasure ν rate j heavy
      T =ᵐ[μ] fun z => (D z*(rate*z.2/ν)+c z*(ν-rate*z.2))*
        cirClosedEnergyGraph_component ν rate μ 0 u z / Real.sqrt (rate*z.2/ν)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let d (z : ℝ × ℝ) := a z/2*X z + c z/Real.sqrt (rate/ν)*Y z
    let s (z : ℝ × ℝ) := L z*(Real.sqrt (rate*z.2/ν)*S z)
    let p (z : ℝ × ℝ) := σ z*Real.sqrt z.2*S z
    cirLocalSpatialForm hν hr ξ j heavy a D c L σ q u u =
      (∫ z, d z*X z+ξ^2/2*(Y z)^2 ∂μ) + ⟪T, X⟫_ℝ +
      ((∫ z, d z*s z ∂μ)+(∫ z, T z*s z ∂μ)+(∫ z, (ξ^2/2*Y z)*p z ∂μ)) +
      ∫ z, q z*(S z)^2 ∂μ := by
  intro μ S X Y d s p
  let F := cirLocalHorizontalFlux hν hr j heavy a D c u
  have hD : (F : Lp ℝ 2 μ) =ᵐ[μ] fun z => d z+T z := by
    filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy a D c u, hT] with z hz ht
    change F z = _ at hz
    rw [hz, ht]
  have hd : (F-T : Lp ℝ 2 μ) =ᵐ[μ] d := by
    filter_upwards [hD, Lp.coeFn_sub F T] with z hz ht
    rw [ht, Pi.sub_apply, hz, add_sub_cancel_right]
  have hBound (b : Lp ℝ ⊤ μ) : ∀ᵐ z ∂μ, ‖b z‖ ≤ ‖b‖ := by
    have h : ∀ᵐ z ∂μ, ‖b z‖ₑ ≤ ‖b‖ₑ := by
      rw [Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
      exact ae_le_eLpNormEssSup
    exact h.mono fun z hz => by
      rw [← toReal_enorm, ← toReal_enorm]
      exact ENNReal.toReal_mono (by simp) hz
  let Xs := cirEnergyFluxTestCoordinate hν hr j heavy false
    (Lp.aestronglyMeasurable L) (hBound L) u
  let Ys := cirEnergyFluxTestCoordinate hν hr j heavy true
    (Lp.aestronglyMeasurable σ) (hBound σ) u
  have hs : (Xs-X : Lp ℝ 2 μ) =ᵐ[μ] s := by
    filter_upwards [Lp.coeFn_sub Xs X, cirEnergyFluxTestCoordinate_ae hν hr j heavy false
      (Lp.aestronglyMeasurable L) (hBound L) u] with z hz hx
    change Xs z = _ at hx
    rw [hz, Pi.sub_apply, hx]
    dsimp [s]
    ring
  have hp : (Ys-Y : Lp ℝ 2 μ) =ᵐ[μ] p := by
    filter_upwards [Lp.coeFn_sub Ys Y, cirEnergyFluxTestCoordinate_ae hν hr j heavy true
      (Lp.aestronglyMeasurable σ) (hBound σ) u] with z hz hy
    change Ys z = _ at hy
    rw [hz, Pi.sub_apply, hy]
    dsimp [p]
    ring
  have id₂ : MemLp d 2 μ := (Lp.memLp (F-T)).ae_eq hd
  have is₂ : MemLp s 2 μ := (Lp.memLp (Xs-X)).ae_eq hs
  have ip₂ : MemLp p 2 μ := (Lp.memLp (Ys-Y)).ae_eq hp
  rw [cirLocalSpatialForm_integral]
  congr 1
  · have hPt : (fun z => F z*(X z+L z*Real.sqrt (rate*z.2/ν)*S z) +
        (ξ^2/2*Y z)*(Y z+σ z*Real.sqrt z.2*S z)) =ᵐ[μ]
      ((d * (X : (ℝ × ℝ) → ℝ) + fun z => ξ^2/2*(Y z)^2) +
        ((T : (ℝ × ℝ) → ℝ)*(X : (ℝ × ℝ) → ℝ))) +
        (d*s+(T : (ℝ × ℝ) → ℝ)*s+fun z => ξ^2/2*(Y z*p z)) := by
      filter_upwards [hD] with z hz
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [hz]
      dsimp [s,p]
      ring
    change (∫ z, F z*(X z+L z*Real.sqrt (rate*z.2/ν)*S z) +
      (ξ^2/2*Y z)*(Y z+σ z*Real.sqrt z.2*S z) ∂μ) = _
    have i0 := (id₂.integrable_mul (Lp.memLp X)).add ((Lp.memLp Y).integrable_sq.const_mul (ξ^2/2))
    have iT := (Lp.memLp T).integrable_mul (Lp.memLp X)
    have ids := id₂.integrable_mul is₂
    have iTs := (Lp.memLp T).integrable_mul is₂
    have iYp := ((Lp.memLp Y).integrable_mul ip₂).const_mul (ξ^2/2)
    have h0 := integral_add (i0.add iT) ((ids.add iTs).add iYp)
    have h1 := integral_add i0 iT
    have h2 := integral_add (ids.add iTs) iYp
    have h3 := integral_add ids iTs
    rw [integral_congr_ae hPt]
    simp only [Pi.add_apply, Pi.mul_apply] at h0 h1 h2 h3 ⊢
    rw [h0, h1, h2, h3, L2.inner_def]
    have hInner (x y : ℝ) : ⟪x, y⟫_ℝ = x*y := by rw [Real.inner_apply, mul_comm]
    simp only [hInner, mul_assoc]
    rfl
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by change q z*S z*S z = q z*(S z)^2; ring

end DufetelleMath.MathematicalFinance
