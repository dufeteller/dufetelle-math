/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxExpense

/-!
# A time-local form of Lemma 4, uniform in every test family and dual vector
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
open V5.Parabolic (Field)
namespace Flux
variable {T p s ε : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {J : Field} {m : ℕ}


namespace Approximation
variable (G : Approximation T Q J m)

def tolerance (P : Parameters) (ε : ℝ) := ε/(factor G.p G.s P.ν * weight P)
def remainder (P : Parameters) (ε t : ℝ) :=
  price G.p (G.tolerance P ε) * G.source t

theorem remainder_integrable (P : Parameters) (ε : ℝ) :
    IntegrableOn (G.remainder P ε) (Ioc 0 T) :=
  G.estimates.1.const_mul _

end Approximation

/-- A single integrable remainder works for almost every time and every rank.
Integrating on any subinterval gives the interval estimate with the same constant. -/
theorem lemma_four (D : Market) (P : Parameters) (G : Approximation D.T Q J m) (hε : 0 < ε) :
    IntegrableOn (G.remainder P ε) (Ioc 0 D.T) ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 D.T), ∀ ht : s ∈ Ioc 0 D.T,
    ∀ (ι : Type) [Fintype ι] (A : Stage ι), A.P = P →
      ∀ (B : Barrier A.P A.U), B.Polynomial → A.U.mode = .plain →
      ∀ v : ι → ℝ, let t : D.Time := ⟨s,ht⟩
      s^m * |∫ x, J (s,x)*(A.horizontal (D.temp m t) v).logM x ∂(Q s : Measure ℝ)| ≤
        ε*((∫ x, A.plainAt D m v t B x ∂(Q s : Measure ℝ)) +
          s^m * A.totalMean (Q s) (D.temp m t) v) + G.remainder P ε s := by
  refine ⟨G.remainder_integrable P ε,?_⟩
  filter_upwards [G.estimates.2] with s h ht ι _ A hp B hb hw v
  intro t
  subst P
  have hf := factor_pos G.p G.s A.P.positive
  have hu := weight_pos A.P
  have he : 0 < G.tolerance A.P ε := div_pos hε (mul_pos hf hu)
  obtain ⟨hi,hl⟩ := total_bound A D v t B (Q s) m hb hw
  have hh := h.pairing A (D.temp m t) v B G.exponent G.gain he hw hb hi
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.1.le m)).trans ?_
  rw [mul_add,mul_left_comm (s^m),mul_left_comm (s^m)]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left hl (mul_pos he hf).le).trans_eq ?_
  rw [← mul_assoc,Approximation.tolerance,div_mul_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc ε,mul_div_cancel_right₀ _ (mul_pos hf hu).ne']

end Flux

end
end LSV.Calibration.CIR
