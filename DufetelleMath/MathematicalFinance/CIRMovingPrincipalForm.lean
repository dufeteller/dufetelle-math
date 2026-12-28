/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSurfaceAt

/-! Bounded bilinear principal form after conjugation. A rank operator
is inserted at the light level, and the heavy local form uses zero. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
noncomputable local instance cirMovingPrincipalFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingPrincipalFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr j heavy

variable (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (J : Lp ℝ 2 (cirEnergyMeasure ν rate j heavy) →L[ℝ] Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))

/-- The trial derivative has negative shift while the test derivative
has positive shift. The rank operator acts on the horizontal gradient. -/
noncomputable def cirMovingPrincipalForm (α : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  cirEnergyFluxForm ((s.halfMap μ).comp (X-J.comp X) + (s.crossMap μ ξ).comp (G α))
    ((ξ^2/2) • G α) X (G (-α))

local notation "A" => cirMovingPrincipalForm hν hr j heavy s ξ J

theorem cirMovingPrincipalForm_apply (α : ℝ) (u v : V) :
    A α u v =
      ⟪s.halfMap μ (X u - J (X u)),X v⟫_ℝ + ⟪s.crossMap μ ξ (G α u),X v⟫_ℝ +
      ξ^2/2 * ⟪G α u,G (-α) v⟫_ℝ := by
  change ⟪s.halfMap μ (X u - J (X u)) + s.crossMap μ ξ (G α u),X v⟫_ℝ +
    ⟪(ξ^2/2) • G α u,G (-α) v⟫_ℝ = _
  rw [inner_add_left,real_inner_smul_left]

/-- At fixed rank operator, zero vertical shift recovers exactly the
unshifted principal energy in integral form. -/
theorem cirMovingPrincipalForm_base (u : V) :
    A 0 u u = ∫ z, s.a z.1/2*(X u-J (X u)) z*X u z +
      s.ρ z.1*Real.sqrt (s.a z.1)*ξ*X u z*Y u z + ξ^2/2*(Y u z)^2 ∂μ := by
  have hz : G 0 u = Y u := by
    change Y u - ((0 : ℝ)/2) • M u = _
    rw [zero_div,zero_smul,sub_zero]
  let F := s.halfMap μ (X u-J (X u))
  let C := s.crossMap μ ξ (Y u)
  have iF : Integrable (fun z => F z * X u z) μ :=
    (Lp.memLp F).integrable_mul (Lp.memLp (X u))
  have iC : Integrable (fun z => C z * X u z) μ :=
    (Lp.memLp C).integrable_mul (Lp.memLp (X u))
  have iFC : Integrable (fun z => F z * X u z + C z * X u z) μ := iF.add iC
  have iY : Integrable (fun z => ξ^2/2 * (Y u z * Y u z)) μ :=
    ((Lp.memLp (Y u)).integrable_mul (Lp.memLp (Y u))).const_mul _
  rw [cirMovingPrincipalForm_apply,neg_zero,hz]
  change ⟪F,X u⟫_ℝ + ⟪C,X u⟫_ℝ + _ = _
  simp only [L2.inner_def,Real.inner_apply]
  rw [←integral_const_mul,←integral_add iF iC,←integral_add iFC iY]
  apply integral_congr_ae
  filter_upwards [s.halfMap_ae μ (X u-J (X u)),s.crossMap_ae μ ξ (Y u)] with z hf hc
  change F z = _ at hf
  change C z = _ at hc
  rw [hf,hc]
  ring

/-- Only the shifted mixed covariance and the exact quadratic tail
defect separate the conjugated and unshifted forms. -/
theorem cirMovingPrincipalForm_shift (α : ℝ) (u : V) :
    A α u u = A 0 u u - α/2 * ⟪s.crossMap μ ξ (M u),X u⟫_ℝ -
      ξ^2/2*(α/2)^2*‖M u‖^2 := by
  have hg (b : ℝ) : G b u = Y u - (b/2) • M u := rfl
  rw [cirMovingPrincipalForm_apply,cirMovingPrincipalForm_apply,
    cirMovingClosedVerticalGradient_inner_opposite,
    cirMovingClosedVerticalGradient_inner_opposite,hg α,hg 0,
    zero_div,zero_smul,sub_zero,map_sub (s.crossMap μ ξ),map_smul (s.crossMap μ ξ),inner_sub_left,real_inner_smul_left]
  ring

end DufetelleMath.MathematicalFinance
