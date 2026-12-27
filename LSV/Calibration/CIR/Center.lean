/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Powers

/-!
# Price-score centering for the vanishing weight in (5.1)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def Slice.M := fun S : Slice => ∫ y, S.u y * y ∂ray

theorem Slice.first_integrable (S : Slice) : Integrable (fun y => S.u y * y) ray := by
  simpa only [Real.rpow_one,mul_comm _ (S.u _)] using
    S.power_integrable (p := 1) (add_pos S.shape one_pos)

theorem Slice.M_pos (S : Slice) : 0 < S.M :=
  Slice.positive_integral S.first_integrable fun _ hy => mul_pos (S.u_pos hy) hy

/-- A score centered under the size-biased probability. No boundedness
or pointwise section derivative is required for the identities. -/
structure Center (S : Slice) where
  weighted : S.mode = .weighted
  H : ℝ → ℝ
  price : Integrable (fun y => S.u y*y*H y) ray
  mass : (∫ y, S.u y*y*H y ∂ray) = 0
  weight : Integrable (fun y => S.mode.w y*S.u y*H y) ray
  square : Integrable (fun y => S.u y*y*S.mode.w y*H y^2) ray

namespace Center
variable {S : Slice} (F : Center S)

def d := (∫ y, S.mode.w y*S.u y*F.H y ∂ray)/S.L
def X := (∫ y, S.u y*y*S.mode.w y*F.H y^2 ∂ray)/S.M
def Z := S.L/S.M*F.d^2
def biased (S : Slice) (f : ℝ → ℝ) :=
  (∫ y, S.u y*y*S.mode.w y*f y ∂ray)/S.M

theorem X_nonneg : 0 ≤ F.X := by
  apply div_nonneg _ S.M_pos.le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (mul_nonneg (mul_pos (S.u_pos hy) hy).le (S.mode.bounds hy).1.le)
    (sq_nonneg _)

theorem Z_nonneg : 0 ≤ F.Z := mul_nonneg (div_pos S.L_pos S.M_pos).le (sq_nonneg _)

theorem identity {y : ℝ} (hy : 0 < y) (hw : S.mode = .weighted) :
    S.u y*y*S.mode.w y = S.u y*y-S.mode.w y*S.u y := by
  rw [hw,Mode.w]
  field_simp
  ring

theorem weighted_mass (hw : S.mode = .weighted) :
    Integrable (fun y => S.u y*y*S.mode.w y) ray ∧
      (∫ y, S.u y*y*S.mode.w y ∂ray) = S.M-S.L := by
  have he : (fun y => S.u y*y*S.mode.w y) =ᵐ[ray] fun y => S.u y*y - S.mode.w y*S.u y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => identity hy hw
  refine ⟨(S.first_integrable.sub S.weighted_integrable).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub S.first_integrable S.weighted_integrable,← S.mean_weight]
  rfl

theorem centered_mass :
    Integrable (fun y => S.u y*y*S.mode.w y*F.H y) ray ∧
      (∫ y, S.u y*y*S.mode.w y*F.H y ∂ray) = -S.L*F.d := by
  have he : (fun y => S.u y*y*S.mode.w y*F.H y) =ᵐ[ray]
      fun y => S.u y*y*F.H y - S.mode.w y*S.u y*F.H y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [identity hy F.weighted,sub_mul]
  refine ⟨(F.price.sub F.weight).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub F.price F.weight,F.mass,d,neg_mul,
    mul_div_cancel₀ _ S.L_pos.ne',zero_sub]

theorem centered_d :
    Integrable (fun y => S.u y*y*S.mode.w y*(F.H y-F.d)) ray ∧
      (∫ y, S.u y*y*S.mode.w y*(F.H y-F.d) ∂ray) = -S.M*F.d := by
  obtain ⟨hi,he⟩ := weighted_mass F.weighted
  obtain ⟨hi',he'⟩ := F.centered_mass
  simp only [mul_sub]
  refine ⟨hi'.sub (hi.mul_const _),?_⟩
  rw [integral_sub hi' (hi.mul_const _),integral_mul_const,he,he']
  ring

theorem covariance :
    Integrable (fun y => S.u y*y*S.mode.w y*(F.H y*(F.H y-F.d))) ray ∧
      (∫ y, S.u y*y*S.mode.w y*(F.H y*(F.H y-F.d)) ∂ray) = S.M*(F.X+F.Z) := by
  have he (y : ℝ) : S.u y*y*S.mode.w y*(F.H y*(F.H y-F.d)) =
      S.u y*y*S.mode.w y*F.H y^2 - S.u y*y*S.mode.w y*F.H y*F.d := by ring
  simp_rw [he]
  refine ⟨F.square.sub (F.centered_mass.1.mul_const _),?_⟩
  rw [integral_sub F.square (F.centered_mass.1.mul_const _),integral_mul_const,
    F.centered_mass.2,X,Z]
  have := S.M_pos
  field_simp
  ring

theorem identities :
    biased S F.H = -(S.L/S.M)*F.d ∧
    biased S (fun y => F.H y-F.d) = -F.d ∧
    biased S (fun y => F.H y*(F.H y-F.d)) = F.X + F.Z := by
  unfold biased
  rw [F.centered_mass.2,F.centered_d.2,F.covariance.2]
  have := S.M_pos
  constructor
  · ring
  constructor <;> field_simp

end Center

end
end LSV.Calibration.CIR
