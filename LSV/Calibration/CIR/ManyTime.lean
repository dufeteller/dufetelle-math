/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyTrace

/-!
# Integrating a homogeneous variation along absolutely continuous mass traces
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {o : ι} {p q : ι → ℝ} {φ : (ι → ℝ) → ℝ} {α : ι → (ι → ℝ) → ℝ}


theorem Trace.integrate {P D : ℝ → ι → ℝ} {ψ η : ℝ → ℝ}
    (ht : Trace a b o c d P D) (hs : Law a b L o φ α) (hcd : c ≤ d) (hp : TimeTest c d ψ η) :
    (∫ t, ∑ i, ((η t * α i (quot (P t) o))*P t i + (ψ t * α i (quot (P t) o))*D t i)
      ∂spanTime c d) = 0 := by
  obtain ⟨f,hf,he,ha⟩ := ht.reps
  have hc := hp.ac.fun_mul (hs.toBounds.ac hf he)
  have hz : (∫ t, deriv (fun s => ψ s * lift φ o (f s)) t ∂spanTime c d) = 0 := by
    rw [spanTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd,
      hc.integral_deriv_eq_sub,hp.left,hp.right,zero_mul,zero_mul,sub_zero]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [ha,hp.dt] with t ht hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  rw [← h₁] at h₂ h₃
  have hw := (hu.fun_mul (hs.derivative f t (D t) h₂ h₃ h₄)).deriv
  rw [hw,← h₁,hs.euler _ h₂ h₃,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  simp only [mul_assoc]

variable {P F R : ι → Field} {B : ℝ × ℝ → ι → ℝ} {ψ η : Field}

def smeared (P : ι → Field) (n : ℕ) (z : ℝ × ℝ) (i : ι) :=
  smear (scalarScaledBump (radius n)) (P i) z

def rates (F R : ι → Field) (n : ℕ) (z : ℝ × ℝ) (i : ι) := rate (F i) (R i) n z

def contribution (ψ η : Field) (o : ι) (α : ι → (ι → ℝ) → ℝ)
    (P F R : ι → Field) (n : ℕ) (i : ι) :=
  side ψ η (α i) P (P o) (P i) (F i) (R i) n

omit [Fintype ι] in
theorem contribution_eq (n : ℕ) (i : ι) (z : ℝ × ℝ) :
    contribution ψ η o α P F R n i z =
      (η z*α i (quot (smeared P n z) o))*smeared P n z i +
      (ψ z*α i (quot (smeared P n z) o))*rates F R n z i := by
  simp only [contribution,side,mass,flux,pair,coeff,smear,Pi.add_apply,Pi.sub_apply,
    rates,rate,smeared,mul_sub]
  rfl

end Chain.Many
end
end LSV.Calibration.CIR
