/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightFluxEquation
import DufetelleMath.MathematicalFinance.CIRLocalMarginalSpatialForm

/-! The physical mass test annihilates the light currents on the full graph. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "X[" L "," w "," z "]" => S[1] w z + L z * Real.sqrt (rate*z.2/ν) * S[0] w z

private theorem massTestCoordinates (L : B) (w : V)
    (hX : ∀ᵐ z ∂μ, S[1] w z = -L z * Real.sqrt (rate*z.2/ν) * S[0] w z)
    (hY : S[2] w = 0) :
    ∀ᵐ z ∂μ, X[L,w,z] = 0 ∧ S[2] w z = 0 ∧ (0 : B) z = 0 := by
  have hy : S[2] w =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) := hY ▸ Lp.coeFn_zero ℝ 2 μ
  filter_upwards [hX,hy,Lp.coeFn_zero ℝ ⊤ μ] with z hx hz hzero
  refine ⟨?_,hz,hzero⟩
  rw [hx,neg_mul,neg_mul,neg_add_cancel]

private theorem massTestFluxIntegral (L : B) (w : V)
    (hX : ∀ᵐ z ∂μ, S[1] w z = -L z * Real.sqrt (rate*z.2/ν) * S[0] w z)
    (hY : S[2] w = 0) (F G : ℝ × ℝ → ℝ) :
    (∫ z, F z * (X[L,w,z]) + G z * (S[2] w z + (0 : B) z * Real.sqrt z.2 * S[0] w z) ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [massTestCoordinates j L w hX hY] with z hz
  rw [hz.1,hz.2.1,hz.2.2,zero_mul,zero_mul,zero_add,mul_zero,mul_zero,zero_add]
  rfl

private theorem massTestReactionIntegral (r : B) (w : V) (v : H)
    (hv : ∀ᵐ z ∂μ, v z = r z * S[0] w z) (u : V) :
    (∫ z, r z * S[0] u z * S[0] w z ∂μ) = ⟪S[0] u, v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [Real.inner_apply,hz]
  ring

/-- On a test with vanishing corrected gradient the only surviving term
of the complete light form is the reaction, including on noncentered states. -/
theorem cirFullLinearizedSpatialForm_mass_pairing (ξ : ℝ) (a b c L r : B) (u w : V) (v : H)
    (hX : ∀ᵐ z ∂μ, S[1] w z = -L z * Real.sqrt (rate*z.2/ν) * S[0] w z)
    (hY : S[2] w = 0) (hv : ∀ᵐ z ∂μ, v z = r z * S[0] w z) :
    cirFullLinearizedSpatialForm hν hr j ξ a b c L r u w = ⟪S[0] u, v⟫_ℝ := by
  let P := cirClosedConstantMeanLift hν hr j false
  let x := u - P u
  let y := P u
  have h₁ : cirLinearizedSpatialForm hν hr ξ j false a b c L 0 r x w = ⟪S[0] x, v⟫_ℝ := by
    refine (cirLinearizedSpatialForm_integral hν hr ξ j false a b c L 0 r x w).trans ?_
    exact (congrArg₂ (· + ·)
      (massTestFluxIntegral j L w hX hY (cirLinearizedHorizontalFlux hν hr j false a b c x)
        (fun z => ξ^2/2 * S[2] x z)) (massTestReactionIntegral j r w v hv x)).trans (zero_add _)
  have h₂ : cirLocalSpatialForm hν hr ξ j false a b c L 0 r y w = ⟪S[0] y, v⟫_ℝ := by
    refine (cirLocalSpatialForm_integral hν hr ξ j false a b c L 0 r y w).trans ?_
    exact (congrArg₂ (· + ·)
      (massTestFluxIntegral j L w hX hY (cirLocalHorizontalFlux hν hr j false a b c y)
        (fun z => ξ^2/2 * S[2] y z)) (massTestReactionIntegral j r w v hv y)).trans (zero_add _)
  have hxy : x + y = u := sub_add_cancel u (P u)
  exact (congrArg₂ (· + ·) h₁ h₂).trans ((inner_add_left (S[0] x) (S[0] y) v).symm.trans
    (congrArg (fun p : H => ⟪p,v⟫_ℝ) ((map_add S[0] x y).symm.trans (congrArg S[0] hxy))))

/-- Physical mass balance at a single date. The flux pair may be arbitrary
and no centering condition on the perturbation is used. -/
theorem cirFullLinearizedSpatialForm_mass_test (ξ : ℝ) (a b c L r : B) (u w : V)
    (du : V →L[ℝ] ℝ) (f : H × H) (v : H)
    (hX : ∀ᵐ z ∂μ, S[1] w z = -L z * Real.sqrt (rate*z.2/ν) * S[0] w z)
    (hY : S[2] w = 0)
    (he : du + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u =
      cirPhysicalFluxPairSource hν hr j false L 0 f)
    (hv : ∀ᵐ z ∂μ, v z = r z * S[0] w z) :
    du w + ⟪S[0] u, v⟫_ℝ = 0 := by
  have hzero : cirPhysicalFluxPairSource hν hr j false L 0 f w = 0 := by
    refine (cirPhysicalFluxPairSource_light_integral hν hr j L f w).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [massTestCoordinates j L w hX hY] with z hz
    rw [hz.1,hz.2.1,mul_zero,mul_zero,zero_add]
    rfl
  have hb := cirFullLinearizedSpatialForm_mass_pairing hν hr j ξ a b c L r u w v hX hY hv
  exact (congrArg (du w + ·) hb.symm).trans ((DFunLike.congr_fun he w).trans hzero)

end DufetelleMath.MathematicalFinance
