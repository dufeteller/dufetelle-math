/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightFluxDecomposition
import DufetelleMath.MathematicalFinance.CIRFrozenLightEquation
import DufetelleMath.MathematicalFinance.CIRFrozenClasses
import DufetelleMath.MathematicalFinance.CIRFrozenRelativeGarding

/-! Reconstruction of the frozen local equation and its light energy estimate. -/

open Filter MeasureTheory
open scoped ENNReal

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
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc[" ξ "]" => cirLocalSpatialForm hν hr ξ j false

/-- The spatial form of the full density at a single date. The new
coefficients represent multiplication by the relative factors and the
additional price derivative in the drift. -/
theorem IsCIRLightFluxDecomposition.frozen (ξ a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    (a b c L r : B) (U u : V) (du : V →L[ℝ] ℝ) (center f : H × H)
    (ha : ∀ᵐ z ∂μ, a z = a₀) (hb : ∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1))
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hl : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hB : ∀ x, |q x| ≤ M ∧ |c₀ x| ≤ M ∧ |deriv c₀ x| ≤ M ∧
      |w x| ≤ M ∧ |deriv w x| ≤ M ∧ |p x| ≤ M ∧ |deriv p x| ≤ M)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0)
    (hcenter : R[L] center = Loc[ξ] a b c L 0 r U)
    (hpair : IsCIRLightFluxDecomposition hν hr j a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center f)
    (hu : du + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u = R[L] f) :
    ∃ a' b' c' : B,
      (∀ᵐ z ∂μ, a' z = a z * (1+w z.1) ∧
        b' z = b z * (1+w z.1) + a z/2 * deriv w z.1 ∧ c' z = c z * (1+p z.1)) ∧
      du + Loc[ξ] a' b' c' L 0 r (U+u) = 0 := by
  obtain ⟨a',b',c',E,D,hi,hD,hE,hD',ha',hb',hc'⟩ :=
    exists_cirFrozenClasses (ν := ν) (rate := rate) j a₀ q c₀ w p a b c ha hb hc hq hc₀ hw hp hB
  have he := hpair U hU hX a b c D (a'-a) (b'-b) (c'-c) E
    (ha.and (hb.and (hc.and hD'))) hi
  refine ⟨a',b',c',ha'.and (hb'.and hc'),?_⟩
  refine cirFrozenLightEquation_of_signed_pairs hν hr j ξ a b c a' b' c' D E L r U u du center f
    (k := fun x => c₀ x / 2) (p := c₀ * p) (q := q)
    (hc₀.div_const 2) (hc₀.mul hp) hq ?_ hD ?_ hE hl hcenter he hu
  · filter_upwards [Lp.coeFn_smul (1/2 : ℝ) c,hc] with z h h'
    rw [h,Pi.smul_apply,smul_eq_mul,h']
    ring
  · exact hi.mono fun _ hz => hz.2.2.1

/-- A fixed energy margin for the frozen coefficients, on the full light
graph. The two controlled increments are w = R − 1 and p = √R − 1. -/
theorem cirFrozenLight_garding (ξ : ℝ) (a b c L r a' b' c' : B)
    (w p : ℝ → ℝ) {M ε δ κ β : ℝ}
    (hm : 0 ≤ M) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hb : ‖(a,b,c)‖ ≤ M) (hL : ‖L‖ ≤ M)
    (henv : ∀ x, |w x| ≤ 5*ε ∧ |deriv w x| ≤ 7*δ ∧ |p x| ≤ 5*ε)
    (hcoeff : ∀ᵐ z ∂μ, a' z = a z * (1+w z.1) ∧
        b' z = b z * (1+w z.1) + a z/2 * deriv w z.1 ∧ c' z = c z * (1+p z.1))
    (hsmall : cirSpatialCoefficientPerturbationConstant hν hr ξ j false
      (cirLocalHorizontalFluxCoefficientMap hν hr j false) M*(M*(5*ε+7*δ/2)) ≤ κ/2)
    (hG : ∀ u : V, κ*‖u‖^2 ≤ Loc[ξ] a b c L 0 r u u + β*‖S[0] u‖^2) :
    ∀ u : V, κ/2*‖u‖^2 ≤ Loc[ξ] a' b' c' L 0 r u u + β*‖S[0] u‖^2 := by
  refine cirLocalSpatialForm_garding_of_relative_coefficients hν hr ξ j false (a,b,c) (a',b',c')
    L 0 r hm he hd hb hL (fun z => 1+w z.1) (fun z => deriv w z.1) (fun z => 1+p z.1)
    (ae_of_all _ fun z => ?_) hcoeff hsmall hG
  simpa only [add_sub_cancel_left] using henv z.1

end DufetelleMath.MathematicalFinance
