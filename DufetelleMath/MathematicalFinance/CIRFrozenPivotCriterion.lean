/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenReconstruction
import DufetelleMath.MathematicalFinance.CIRShiftedPivot

/-! Positivity of the total light pivot from the signed physical equation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "E" => zeroTraceTimeEnergyEmbedding hT S[0]
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

/-- Only pointwise existence of the classes is needed. Measurability of
the solution and its time derivative is supplied by the energy graph. -/
def HasCIRFrozenEvolutionAt (κ β : ℝ) (U u : V) (du : V →L[ℝ] ℝ) : Prop :=
  ∃ a b c L r : B, du + Loc a b c L 0 r (U+u) = 0 ∧
    ∀ v : V, κ/2*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2

/-- No common strongly measurable family of covariance coefficients
is required for the energy test with the negative part. -/
theorem ae_nonneg_cirFrozenEvolution_pivotTrace {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (U : V) (g : G) (hOne : ∀ᵐ z ∂μ, S[0] U z = 1)
    (he : ∀ᵐ t ∂τ, HasCIRFrozenEvolutionAt hν hr ξ j κ β U (g.val.1 t) (g.val.2 t)) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (E g).val.1 t z := by
  let Good := fun t : ℝ => HasCIRFrozenEvolutionAt hν hr ξ j κ β U (g.val.1 t) (g.val.2 t)
  have ex (t : ℝ) (ht : Good t) : ∃ a b c L r : B,
      g.val.2 t + Loc a b c L 0 r (U+g.val.1 t) = 0 ∧
      ∀ v : V, κ/2*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2 := ht
  choose! a b c L r hx using ex
  refine ae_nonneg_cirShiftedLocalEvolution_pivotTrace hν hr hT ξ j a b c L r
    (div_nonneg hκ zero_le_two) (mul_nonneg zero_le_two hβ) U g hOne ?_ ?_
  · filter_upwards [he] with t ht v
    rw [mul_div_cancel_left₀ β (two_ne_zero : (2 : ℝ) ≠ 0)]
    exact (hx t ht).2 v
  · filter_upwards [he] with t ht v
    exact congrArg (fun f : V →L[ℝ] ℝ => f v) (hx t ht).1

/-- The equation and the energy margin are obtained for the same
coefficients, by construction from the divergence pair. -/
theorem hasCIRFrozenEvolutionAt_of_signed_load (a₀ : ℝ) (q c₀ w p : ℝ → ℝ)
    (a b c L r : B) (U u : V) (du : V →L[ℝ] ℝ) (center f : H × H)
    (ha : ∀ᵐ z ∂μ, a z = a₀) (hb : ∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1))
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hl : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1)
    (hq : Continuous q) (hc₀ : ContDiff ℝ 1 c₀)
    (hw : ContDiff ℝ 1 w) (hp : ContDiff ℝ 1 p) {N : ℝ}
    (hB : ∀ x, |q x| ≤ N ∧ |c₀ x| ≤ N ∧ |deriv c₀ x| ≤ N ∧
      |w x| ≤ N ∧ |deriv w x| ≤ N ∧ |p x| ≤ N ∧ |deriv p x| ≤ N)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hX : S[1] U = 0)
    (hcenter : R[L] center = Loc a b c L 0 r U)
    (hpair : IsCIRLightFluxDecomposition hν hr j a₀ q c₀
      (fun x => deriv c₀ x + c₀ x * q x) w p u center f)
    (hu : du + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u = R[L] f)
    {M ε δ κ β : ℝ} (hm : 0 ≤ M) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hbase : ‖(a,b,c)‖ ≤ M) (hL : ‖L‖ ≤ M)
    (henv : ∀ x, |w x| ≤ 5*ε ∧ |deriv w x| ≤ 7*δ ∧ |p x| ≤ 5*ε)
    (hsmall : cirSpatialCoefficientPerturbationConstant hν hr ξ j false
      (cirLocalHorizontalFluxCoefficientMap hν hr j false) M*(M*(5*ε+7*δ/2)) ≤ κ/2)
    (hG : ∀ v : V, κ*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2) :
    HasCIRFrozenEvolutionAt hν hr ξ j κ β U u du := by
  obtain ⟨a',b',c',hcoeff,hEq⟩ :=
    IsCIRLightFluxDecomposition.frozen hν hr j ξ a₀ q c₀ w p a b c L r U u du center f
      ha hb hc hl hq hc₀ hw hp hB hU hX hcenter hpair hu
  exact ⟨a',b',c',L,r,hEq,cirFrozenLight_garding hν hr j ξ a b c L r a' b' c' w p
    hm he hd hbase hL henv hcoeff hsmall hG⟩

end DufetelleMath.MathematicalFinance
