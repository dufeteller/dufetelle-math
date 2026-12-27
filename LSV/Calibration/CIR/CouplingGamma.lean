/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerObstruction
import LSV.Calibration.CIR.Cutoff

/-!
# A stationary gamma marginal and its dilations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}


def relative (ν δ y : ℝ) := shrink δ y / δ^ν
def thin (ν δ y : ℝ) := gamma ν y * relative ν δ y

theorem relative_pos (hd : 0 < δ) (ν y : ℝ) : 0 < relative ν δ y :=
  div_pos (exp_pos _) (rpow_pos_of_pos hd _)

theorem thin_pos (hν : 0 < ν) (hd : 0 < δ) (hy : 0 < y) : 0 < thin ν δ y :=
  mul_pos (gamma_pos hν hy) (relative_pos hd ν y)

theorem mass (hν : 0 < ν) (hd : 0 < δ) :
    Integrable (thin ν δ) ray ∧ (∫ y, thin ν δ y ∂ray) = 1 := by
  obtain ⟨hi,hi'⟩ := Layer.zeroth hν hd
  have he : thin ν δ = fun y => (gamma ν y * shrink δ y)/δ^ν := by
    funext y
    rw [thin,relative,mul_div_assoc]
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,hi',div_self (by positivity)]

theorem first (hν : 0 < ν) (hd : 0 < δ) :
    Integrable (fun y => thin ν δ y*y) ray ∧ (∫ y, thin ν δ y*y ∂ray) = ν*δ := by
  obtain ⟨hi,hi'⟩ := Layer.first hν hd
  have he : (fun y => thin ν δ y*y) = fun y => (gamma ν y*y*shrink δ y)/δ^ν := by
    funext y
    unfold thin relative
    ring
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,hi']
  field_simp

theorem second (hν : 0 < ν) (hd : 0 < δ) :
    Integrable (fun y => thin ν δ y*y^2) ray ∧
    (∫ y, thin ν δ y*y^2 ∂ray) = ν*(ν+1)*δ^2 := by
  obtain ⟨hi,hi'⟩ := Layer.mixed hν hd (show (0:ℝ) ≤ 2 by norm_num)
  rw [rpow_add hd,show ν+2=ν+1+1 by ring,Gamma_add_one (by positivity),Gamma_add_one hν.ne'] at hi'
  simp only [rpow_two] at hi hi'
  have he : (fun y => thin ν δ y*y^2) = fun y => (gamma ν y*y^2*shrink δ y)/δ^ν := by
    funext y
    unfold thin relative
    ring
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,hi']
  have := Gamma_pos_of_pos hν
  field_simp

theorem gamma_second (hν : 0 < ν) :
    Integrable (fun y => gamma ν y*y^2) ray ∧
    (∫ y, gamma ν y*y^2 ∂ray) = ν*(ν+1) := by
  simpa [thin,relative,Layer.shrink] using second hν one_pos

theorem gamma_power (hp : 0 < ν+p) :
    Integrable (fun y => gamma ν y*y^p) ray ∧
    (∫ y, gamma ν y*y^p ∂ray) = Gamma (ν+p)/Gamma ν := by
  have hh : (fun y => gamma ν y*y^p) =ᵐ[ray] fun y =>
      y^(ν+p-1)*exp (-(1*y))/Gamma ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : 0 < y := hy
    rw [Layer.gamma,show ν+p-1=ν-1+p by ring,rpow_add hu,one_mul]
    ring
  refine ⟨(integrable_congr hh).mpr
    ((HestonPreparation.gamma_scaled_integrable _ _ hp one_pos).div_const _),?_⟩
  rw [integral_congr_ae hh,integral_div]
  unfold ray
  rw [integral_rpow_mul_exp_neg_mul_Ioi hp one_pos]
  simp

/-- Zero probability flux at equilibrium for κ = 1, σ² = 2, θ = ν. -/
theorem stationary (ν : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => z*gamma ν z) ((ν-y)*gamma ν y) y := by
  have hh := ((((hasDerivAt_id' y).rpow_const (p := ν) (Or.inl hy.ne')).mul
    (hasDerivAt_id' y).neg.exp).div_const (Gamma ν))
  have hd := hh.congr_of_eventuallyEq (f₁ := fun z => z*gamma ν z) (by
    filter_upwards [lt_mem_nhds hy] with z hz
    have hp : 0 < z := hz
    simp only [Layer.gamma,rpow_sub_one hp.ne',Pi.neg_apply,Pi.mul_apply]
    field_simp)
  convert hd using 1
  simp only [Layer.gamma,rpow_sub_one hy.ne',Pi.neg_apply]
  field_simp; ring

end Coupling

end
end LSV.Calibration.CIR
