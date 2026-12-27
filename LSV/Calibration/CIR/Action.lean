/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Generator

/-!
# Identity of the reconstructed field with the generator in (1.1)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open V5 (Regular dx dy priceTest factorTest)
open scoped BoundedContinuousFunction
variable (D : Market) (m : ℕ)

def action (φ : smoothCompactTests) (z : A.Site D) (y : ℝ) :=
  let w := A.point D m z
  let p := (z.2.2,y)
  let a := D.a (z.1,z.2.2)
  let r := D.ρ (z.1,z.2.2)
  a*y/A.M w/2 * (dx (dx φ) p - dx φ p) + A.P.drift y * dy φ p +
    A.P.σ^2*y/2 * dy (dy φ) p + r*A.P.σ*y*√(a/A.M w) * dy (dx φ) p

theorem tilt_eq (f : ℝ × ℝ →ᵇ ℝ) (w : Inputs ι) (c : ℝ) :
    c * A.tilt f w = ∫ y, c/A.M w * ((A.slice w).u y * (y * f (w.2.2,y))) ∂ray := by
  rw [tilt,integral_const_mul]
  ring

theorem generator_eq (φ : smoothCompactTests) (z : A.Site D) :
    let w := A.point D m z
    let F := fun y => (A.slice w).u y * A.action D m φ z y
    Integrable F ray ∧ A.generator D m φ z = ∫ y, F y ∂ray := by
  intro w F
  let a := D.a (z.1,z.2.2)
  let r := D.ρ (z.1,z.2.2)
  have hM := A.M_pos w
  have ha : 0 < a := D.H.positive.trans_le (D.H.bounds _ (Ioc_subset_Icc_self z.1.2) _).1
  have hs : √(a*A.M w) = √(a/A.M w)*A.M w := by
    have h : a*A.M w = a/A.M w*(A.M w)^2 := by field_simp
    rw [h,sqrt_mul (div_pos ha hM).le,sqrt_sq hM.le]
  have hb := (A.mean_integrable (boundedTest (dy φ)) w).const_mul (A.P.κ*A.P.θ)
  have hc := (A.tilt_integrable (boundedTest (dy φ)) w).const_mul ((-A.P.κ)*A.M w/A.M w)
  have hd := (A.tilt_integrable (factorTest φ) w).const_mul (A.P.σ^2*A.M w/A.M w)
  have he := (A.tilt_integrable (priceTest φ) w).const_mul (a/A.M w)
  have hf := (A.tilt_integrable (boundedTest (dy (dx φ))) w).const_mul
    (r*A.P.σ*√(a*A.M w)/A.M w)
  have hi := (((hb.add hc).add hd).add he).add hf
  unfold generator
  dsimp only
  simp only [A.tilt_eq,mean,← integral_const_mul]
  rw [← integral_add' hb hc,← integral_add' (hb.add hc) hd,
    ← integral_add' ((hb.add hc).add hd) he,← integral_add' (((hb.add hc).add hd).add he) hf]
  have aux {g : ℝ → ℝ} (hi : Integrable g ray) (hh : g = F) :
      Integrable F ray ∧ (∫ y, g y ∂ray) = ∫ y, F y ∂ray := by
    subst g
    exact ⟨hi,rfl⟩
  apply aux hi
  funext y
  let p := (z.2.2,y)
  let u := (A.slice w).u y
  change A.P.κ*A.P.θ * (u * dy φ p) +
    (-A.P.κ)*A.M w/A.M w * (u * (y * dy φ p)) +
    A.P.σ^2*A.M w/A.M w * (u * (y * ((2:ℝ)⁻¹ * dy (dy φ) p))) +
    a/A.M w * (u * (y * ((2:ℝ)⁻¹ * (dx (dx φ) p - dx φ p)))) +
    r*A.P.σ*√(a*A.M w)/A.M w * (u * (y * dy (dx φ) p)) =
      u * (a*y/A.M w/2 * (dx (dx φ) p - dx φ p) + A.P.drift y * dy φ p +
        A.P.σ^2*y/2 * dy (dy φ) p + r*A.P.σ*y*√(a/A.M w) * dy (dx φ) p)
  rw [hs,Parameters.drift]
  field_simp
  ring

end Stage

end
end LSV.Calibration.CIR
