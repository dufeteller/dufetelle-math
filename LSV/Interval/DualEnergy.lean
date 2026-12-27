/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Projection

/-!
# Scaled log-partition and corrected energy

The functions integrated against the price law are integrable even for a
heavy left tail. Two supporting inequalities suffice for the bounds and
the dual identity. Neither the price entropy nor a price moment enters.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section
namespace Family

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable (A : Family P ι) (Q : ProbabilityMeasure ℝ)

def psi (θ : ι → ℝ) (x : ℝ) := A.scale * log (A.fibre θ x).Z

def free (θ : ι → ℝ) (x : ℝ) :=
  A.scale * (A.fibre θ x).entropy + A.L * (A.fibre θ x).cost

def potential (ε : ℝ) (θ : ι → ℝ) :=
  (∫ x, A.psi θ x ∂(Q : Measure ℝ)) + ε / 2 * ∑ i, (θ i)^2

def energy (ε : ℝ) (θ : ι → ℝ) :=
  (∫ x, A.free θ x ∂(Q : Measure ℝ)) + ε / 2 * ∑ i, (θ i)^2

theorem psi_zero (x : ℝ) : A.psi 0 x = A.psi 0 0 := by
  simp only [psi,Fibre.Z,Fibre.exponent,fibre,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero]

theorem psi_continuous (θ : ι → ℝ) : Continuous (A.psi θ) := by
  have hc : Continuous (fun x => (A.fibre θ x).Z) := by
    simpa only [Function.comp_def] using A.continuous_Z.comp
      (show Continuous (fun x : ℝ => (θ,x)) from continuous_const.prodMk continuous_id)
  exact continuous_const.mul (hc.log (fun x => (A.fibre θ x).Z_pos.ne'))

theorem pairing_integrable (θ v : ι → ℝ) :
    Integrable (fun x => ∑ i, v i * A.conditional θ x i) (Q : Measure ℝ) :=
  integrable_finsetSum _ fun i _ => (A.conditional_integrable Q θ i).const_mul (v i)

theorem pairing_integral (θ v : ι → ℝ) :
    (∫ x, ∑ i, v i * A.conditional θ x i ∂(Q : Measure ℝ)) = ∑ i, v i * A.raw Q θ i := by
  rw [integral_finsetSum _ (fun i _ => (A.conditional_integrable Q θ i).const_mul (v i))]
  simp only [integral_const_mul,raw]

theorem psi_integrable (θ : ι → ℝ) :
    Integrable (A.psi θ) (Q : Measure ℝ) := by
  apply integrable_of_le_of_le (A.psi_continuous θ).aestronglyMeasurable _ _
    ((integrable_const (A.psi 0 0)).add (A.pairing_integrable Q 0 θ))
    ((integrable_const (A.psi 0 0)).sub (A.pairing_integrable Q θ (-θ)))
  · apply ae_of_all
    intro x
    have h := A.conditional_support 0 θ x
    simp only [Pi.zero_apply,sub_zero,mul_sub] at h
    rw [Pi.add_apply, ← A.psi_zero x]
    unfold psi
    linarith
  · apply ae_of_all
    intro x
    have h := A.conditional_support θ 0 x
    simp only [Pi.zero_apply,zero_sub,mul_sub] at h
    simp only [Pi.sub_apply,Pi.neg_apply]
    rw [← A.psi_zero x]
    unfold psi
    linarith

theorem free_eq (θ : ι → ℝ) (x : ℝ) :
    A.free θ x = (∑ i, θ i * A.conditional θ x i) - A.psi θ x := by
  have h := congrArg (fun z => A.scale * z) (A.fibre θ x).dual_identity
  rw [A.z_average,mul_add,mul_sub,← mul_assoc] at h
  have hs : A.scale * (A.fibre θ x).a = A.L := by
    change A.scale * (A.L / A.scale) = A.L
    exact mul_div_cancel₀ _ A.scale_pos.ne'
  rw [hs,mul_div_cancel₀ _ A.scale_pos.ne'] at h
  exact h

theorem free_integrable (θ : ι → ℝ) :
    Integrable (A.free θ) (Q : Measure ℝ) := by
  simp_rw [show A.free θ = fun x => _ from funext (A.free_eq θ)]
  exact (A.pairing_integrable Q θ θ).sub (A.psi_integrable Q θ)

theorem raw_energy (θ : ι → ℝ) :
    (∫ x, A.free θ x ∂(Q : Measure ℝ)) =
      (∑ i, θ i * A.raw Q θ i) - ∫ x, A.psi θ x ∂(Q : Measure ℝ) := by
  simp_rw [A.free_eq]
  rw [integral_sub (A.pairing_integrable Q θ θ) (A.psi_integrable Q θ),
    A.pairing_integral]

/-- The extra quadratic term has positive sign on the energy side. -/
theorem dual_identity (ε : ℝ) (θ : ι → ℝ) :
    A.energy Q ε θ =
      (∑ i, θ i * corrected (A.raw Q) ε θ i) - A.potential Q ε θ := by
  have h : (∑ i, θ i * corrected (A.raw Q) ε θ i) =
      (∑ i, θ i * A.raw Q θ i) + ε * ∑ i, (θ i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold corrected; ring
  rw [energy,potential,A.raw_energy,h]
  ring

theorem potential_support (ε : ℝ) (θ ψ : ι → ℝ) :
    (∑ i, (ψ i - θ i) * corrected (A.raw Q) ε θ i) +
      ε / 2 * (∑ i, (ψ i - θ i)^2) ≤ A.potential Q ε ψ - A.potential Q ε θ := by
  have hs : (fun x => ∑ i, (ψ i - θ i) * A.conditional θ x i) ≤
      (fun x => A.psi ψ x - A.psi θ x) := by
    intro x
    simpa only [psi,mul_sub] using A.conditional_support θ ψ x
  have hi := integral_mono (A.pairing_integrable Q θ (ψ - θ))
    ((A.psi_integrable Q ψ).sub (A.psi_integrable Q θ)) hs
  simp only [Pi.sub_apply] at hi
  rw [A.pairing_integral,integral_sub (A.psi_integrable Q ψ) (A.psi_integrable Q θ)] at hi
  have he : (∑ i, (ψ i - θ i) * corrected (A.raw Q) ε θ i) +
      ε / 2 * (∑ i, (ψ i - θ i)^2) =
      (∑ i, (ψ - θ) i * A.raw Q θ i) +
        (ε / 2 * (∑ i, (ψ i)^2) - ε / 2 * (∑ i, (θ i)^2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by unfold corrected; ring
  rw [he,potential,potential]
  simp only [Pi.sub_apply]
  linarith

/-- For the projected parameter, comparison with any parameter at the
same prescribed moment. This is the exact inequality needed by a
difference-quotient proof along absolutely continuous moment curves. -/
theorem project_optimal {ε : ℝ} (hε : 0 < ε) (m ψ : ι → ℝ) :
    (∑ i, ψ i * m i) - A.potential Q ε ψ +
      ε / 2 * (∑ i, (ψ i - A.project Q ε m i)^2) ≤
        A.energy Q ε (A.project Q ε m) := by
  have h := A.potential_support Q ε (A.project Q ε m) ψ
  rw [A.project_spec Q hε m] at h
  simp only [sub_mul,Finset.sum_sub_distrib] at h
  rw [A.dual_identity,A.project_spec Q hε m]
  linarith

end Family
end
end LSV.Interval
