/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBudget

/-!
# Testing the density and flux differences against an Lᵖ function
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

namespace Tuning
variable (S : Tuning p w ξ)


def Test (μ : Measure Ω) (g : Ω → ℝ) (K L : ℝ) :=
  Budget μ (fun z => (|g z|/L)^S.P) K

def Localized (p A B : ℝ) (D f u v : Ω → ℝ) (μ : Measure Ω) :=
  ∀ᵐ z ∂μ, 0 ≤ v z ∧ u z ∈ Icc (0:ℝ) 1 ∧ |D z| ≤ A*|f z| *u z ∧
    (D z ≠ 0 → B^p ≤ v z)

theorem pairing (hn : 0 < N) (hr : 0 < r) (hb : 0 < B) (hL : 0 < L)
    (ha : 0 ≤ A) (hf : Budget μ (fun z => f z^2) (K*N))
    (hu : Budget μ (fun z => u z^2) (K*r^ξ))
    (hv : Budget μ v (K*N)) (hg : S.Test μ g K L)
    (hd : Localized p A B D f u v μ) (hm : AEStronglyMeasurable (fun z => g z * D z) μ) :
    Integrable (fun z => g z * D z) μ ∧
    |∫ z, g z * D z ∂μ| ≤ 4*K * A * √N * S.delta N r B * L := by
  let H := fun z => f z^2/N+(|g z|/L)^S.P+u z^2/r^ξ+v z/N
  have hh : Budget μ H (K+K+K+K) :=
    (((hf.divide hn).add hg).add (hu.divide (rpow_pos_of_pos hr _))).add (hv.divide hn)
  have he := rpow_pos_of_pos hb (-p)
  have hp : 0 < S.delta N r B := by unfold delta; positivity
  have hi := hh.scale (show 0 ≤ A*(√N*L*S.delta N r B) by positivity)
  have hs : ∀ᵐ z ∂μ, |g z*D z| ≤ A*(√N*L*S.delta N r B)*H z := by
    filter_upwards [hd] with z hz
    obtain ⟨hz,hu',hd',hb'⟩ := hz
    have h₁ : 0 ≤ f z^2/N := by positivity
    have h₂ : 0 ≤ (|g z|/L)^S.P := by positivity
    have h₃ : 0 ≤ u z^2/r^ξ := by positivity
    have h₄ : 0 ≤ v z/N := by positivity
    by_cases h : D z = 0
    · rw [h,mul_zero,abs_zero]
      unfold H
      positivity
    have hf' : 1/(N*B^(-p)) ≤ H z := by
      have hh' : 1/(N*B^(-p)) = B^p/N := by rw [rpow_neg hb.le]; field_simp
      rw [hh']
      exact (div_le_div_of_nonneg_right (hb' h) hn.le).trans (by unfold H; linarith)
    have h₅ := S.normalized (f := f z) (g := g z) hn hr hb hL hu'
      (by unfold H; linarith) (by unfold H; linarith) (by unfold H; linarith) hf'
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left h₅ ha,mul_le_mul_of_nonneg_left hd' (abs_nonneg (g z))]
  obtain ⟨hj,hj'⟩ := hi.dominate hm hs
  exact ⟨hj,hj'.trans (le_of_eq (by ring))⟩

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
