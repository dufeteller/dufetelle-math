/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicRegular

/-!
# Absorbing the regular log quotient against the signed time derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}

variable {M J X ℒ G : Ω → ℝ} {a x y z : ℝ}


theorem bilinear (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a^2 ≤ x*y) (he : 0 < ε) :
    |a| ≤ ε*x + ε⁻¹*y := by
  have hh : (ε*x+ε⁻¹*y)^2 = (ε*x-ε⁻¹*y)^2+4*(x*y) := by
    field_simp
    ring
  exact le_of_sq_le_sq (by rw [sq_abs,hh]; nlinarith [sq_nonneg (ε*x-ε⁻¹*y)])
    (by positivity)

theorem regular_small (hp : 1 < p) (hk : 0 < K) (he : 0 < ε) :
    ∃ C : ℝ, ∀ {N : ℝ}, 1 ≤ N → ∀ {μ : Measure Ω} {X W G : Ω → ℝ},
      Budget μ X N → Budget μ W (K*N^(1/p)) → AEStronglyMeasurable G μ →
      (∀ᵐ z ∂μ, 0 ≤ X z ∧ 0 ≤ W z ∧ G z ^ 2 ≤ X z * W z) →
      Integrable G μ ∧ |∫ z, G z ∂μ| ≤ ε*N+C := by
  have hp₀ := zero_lt_one.trans hp
  let a := ε/2
  have ha := half_pos he
  have ha' : 0 < a := ha
  obtain ⟨C,hC,hh⟩ := sublinear (by positivity : 0 < 1/p)
    ((div_lt_iff₀ hp₀).mpr (by linarith)) (by positivity : 0 < a⁻¹*K) ha
  refine ⟨C,fun {N} hn {μ X W G} hx hw hg hu => ?_⟩
  have hi := (hx.scale ha'.le).add (hw.scale (inv_pos.mpr ha').le)
  obtain ⟨hj,hj'⟩ := hi.dominate hg (hu.mono fun _ h => bilinear h.1 h.2.1 h.2.2 ha')
  have hf := hh N hn
  unfold a at *
  exact ⟨hj,hj'.trans (by linarith)⟩

theorem dispersion_budget (hc : 0 ≤ c)
    (ht : Budget μ (fun _ => 1) K) (hj : Budget μ (fun z => J z^2) K)
    (hm : Budget μ (fun z => M z^2) K)
    (h : ∀ᵐ z ∂μ, 0 ≤ J z ∧ 0 ≤ M z ∧ 0 < ℒ z ∧ M z/ℒ z ≤ 1+c*M z)
    (he : AEStronglyMeasurable (fun z => J z*M z/ℒ z) μ) :
    Budget μ (fun z => J z*M z/ℒ z) (2*(1+c)*K) := by
  have hi := (ht.add hj).add ((hj.add hm).scale hc)
  obtain ⟨hu,hv⟩ := hi.dominate he (by
    filter_upwards [h] with z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    rw [abs_of_nonneg (by positivity),mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left h₄ h₁).trans
    have hh : J z*M z ≤ J z^2+M z^2 := by nlinarith [sq_nonneg (J z-M z)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hc,sq_nonneg (J z-1),h₁])
  exact ⟨hu,((le_abs_self _).trans hv).trans (le_of_eq (by ring))⟩

end Dynamic

end
end LSV.Calibration.CIR
