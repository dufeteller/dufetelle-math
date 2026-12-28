/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalDivergencePair

/-! Passage from the signed source equation to the frozen total-density equation. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "C[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" L "]" => cirPhysicalFluxPairSource hν hr j false L 0

local notation "J" => cirLocalDivergencePair hν hr j
local notation "Loc[" ξ "]" => cirLocalSpatialForm hν hr ξ j false

private theorem signedSourceCancellation {X Y : Type}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (P Q : X →L[ℝ] Y) (e x : X) (w r f c δ k b : Y)
    (hu : w + b = f) (hr : b + r = P x) (hc : c = P e)
    (hd : δ = Q (e+x) - P (e+x)) (hk : k = r) (hf : f = -(c + δ + k)) :
    w + Q (e+x) = 0 := by
  rw [hc,hd,hk,map_add P,← hr] at hf
  have hw := eq_sub_of_add_eq hu
  rw [hw,hf]
  abel

/-- At each time, the signed raw load cancels the projected rank term,
the reference defect and the change of coefficients. No restriction is
made on the marginal of the state. -/
theorem cirFrozenLightEquation_of_signed_pairs (ξ : ℝ)
    (a b c a' b' c' D E L r : B) (U u : V) (w : V →L[ℝ] ℝ)
    (center f : H × H) {k p q : ℝ → ℝ}
    (hk : ContDiff ℝ 1 k) (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (ek : ∀ᵐ z ∂μ, ((1/2 : ℝ) • c) z = k z.1)
    (ed : ∀ᵐ z ∂μ, D z = deriv k z.1 + k z.1 * q z.1)
    (ep : ∀ᵐ z ∂μ, (c'-c) z = p z.1)
    (ee : ∀ᵐ z ∂μ, E z = deriv p z.1 + p z.1 * q z.1)
    (el : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1)
    (hcenter : R[L] center = Loc[ξ] a b c L 0 r U)
    (hflux : f = -(center + J (a'-a) (b'-b) (c'-c) E (U+u) +
      J a b ((1/2 : ℝ) • c) D (cirProjectedRankProfile hν hr j u)))
    (hu : w + cirFullLinearizedSpatialForm hν hr j ξ a b c L r u = R[L] f) :
    w + Loc[ξ] a' b' c' L 0 r (U+u) = 0 := by
  have hbase := DFunLike.congr_fun
    (cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr j ξ a b c L r) u
  have hinc := cirLocalDivergencePair_increment hν hr j ξ a b c a' b' c' E L r hp hq ep ee el (U+u)
  have hrank := cirLocalDivergencePair_rank hν hr j a b c D L hk hq ek ed el u
  refine signedSourceCancellation (Loc[ξ] a b c L 0 r) (Loc[ξ] a' b' c' L 0 r) U u w
    (cirFullLightProjectedRankSource hν hr j a b c L u) (R[L] f) (R[L] center) _ _ _ hu
    hbase hcenter hinc hrank ?_
  rw [hflux,map_neg,map_add,map_add]

end DufetelleMath.MathematicalFinance
