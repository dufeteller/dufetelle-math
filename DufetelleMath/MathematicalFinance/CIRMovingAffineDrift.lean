/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingStateRank

/-! The conjugating weight is independent of price. Thus the original
closed-graph affine transport estimate applies without any tilt loss. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformEnergyMapGraphGroup cirUniformEnergyMapGraphSpace

variable {ν rate B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] (d : CIRMovingDriftAt B)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "I" => cirClosedEnergyGraph_hardyMul hν hr j heavy true

private theorem meas_affine_constant : Measurable (fun x => ν*d.c x) :=
  measurable_const.mul d.smooth_c.continuous.measurable

private theorem meas_affine_linear : Measurable (fun x => rate/ν*d.D x-rate*d.c x) :=
  (measurable_const.mul d.smooth_D.continuous.measurable).sub
    (measurable_const.mul d.smooth_c.continuous.measurable)

local notation "P" => cirMovingPriceMap μ (meas_affine_constant d) (d.affine_constant_bound hν)
local notation "Q" => cirMovingPriceMap μ (meas_affine_linear d) (d.affine_linear_bound hν hr)

noncomputable def cirMovingAffineDrift : V →L[ℝ] H :=
  (Real.sqrt (rate/ν))⁻¹ • ((P).comp I + (Q).comp M)

local notation "T" => cirMovingAffineDrift hν hr j heavy d

theorem cirMovingAffineDrift_ae (u : V) :
    T u =ᵐ[μ] fun z => (d.D z.1*(rate*z.2/ν)+d.c z.1*(ν-rate*z.2))*S u z/
      Real.sqrt (rate*z.2/ν) := by
  have ha : AEStronglyMeasurable (fun z => ν*d.c z.1) μ := ((meas_affine_constant (ν := ν) d).comp measurable_fst).aestronglyMeasurable
  have hb : AEStronglyMeasurable (fun z => rate/ν*d.D z.1-rate*d.c z.1) μ := ((meas_affine_linear (ν := ν) (rate := rate) d).comp measurable_fst).aestronglyMeasurable
  have hA : ∀ᵐ z ∂μ, ‖ν*d.c z.1‖ ≤ ν*B :=
    ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact d.affine_constant_bound hν z.1
  have hB : ∀ᵐ z ∂μ, ‖rate/ν*d.D z.1-rate*d.c z.1‖ ≤ rate/ν*B+rate*B :=
    ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact d.affine_linear_bound hν hr z.1
  refine (cirAffineHorizontalFlux_ae hν hr j heavy ha hb hA hB u).trans ?_
  exact ae_of_all _ fun z => by dsimp only [Function.comp_apply]; ring

/-- Only the mass and the first factor moment are charged for the
affine transport. The actual closed current is identified by its values. -/
theorem cirMovingAffineDrift_diagonal (u : V) :
    |⟪T u,X u⟫_ℝ| ≤ (B*ν)/2*‖S u‖^2 + (B*rate/ν+B*rate)/2*‖M u‖^2 := by
  obtain ⟨U,hu,h⟩ := exists_cirLocalizedAffineTransport_bound hν hr j heavy d.D d.c
    d.smooth_D d.smooth_c d.bound_D d.bound_c
  have he : T u = U u := Lp.ext ((cirMovingAffineDrift_ae hν hr j heavy d u).trans (hu u).symm)
  rw [he]
  exact h u

noncomputable def cirMovingAffineBudget (ν rate B : ℝ) :=
  (Real.sqrt (rate/ν))⁻¹ * (ν*B*Real.sqrt (2*rate/(ν-1)+4/(ν-1)^2) +
    (rate/ν*B+rate*B)*Real.sqrt (2*(ν+1)/rate+4/rate^2))

theorem norm_cirMovingAffineDrift_le : ‖T‖ ≤ cirMovingAffineBudget ν rate B := by
  have hi := cirMovingComp_norm_le
    (norm_cirMovingPriceMap_le μ (meas_affine_constant d) (d.affine_constant_bound hν))
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy true)
  have hm := cirMovingComp_norm_le
    (norm_cirMovingPriceMap_le μ (meas_affine_linear d) (d.affine_linear_bound hν hr))
    (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false)
  unfold cirMovingAffineDrift cirMovingAffineBudget
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hi hm)) (by positivity)

end DufetelleMath.MathematicalFinance
