/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotMovingOrbit
import DufetelleMath.MathematicalFinance.CIRMovingFrozenEvolution
import DufetelleMath.MathematicalFinance.CIRMovingTotalEquation

/-! Identify the homogeneous evolution of the conjugated reference with the signed solution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)
local notation "cl" => clampTimeInterval hT
local notation "Form" => (fun t : ℝ => A[cl t])
local notation "Op" => (H →L[ℝ] H)
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "Pot" => ((L/2) • P)
local notation "pr" => projIcc 0 T hT
local notation "Delta[" t "," u "]" => ((-A[t] u + Pot u).comp (D t))
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "Q[" b "," t "]" => cirMovingWeightedLaw ν rate b (α[t])
local notation "At[" t "]" => (fun x => (s t).a x * (1+(m t).p x))
local notation "Ct[" t "]" => (fun x => (d t).c x * (1+(m t).q x))
local notation "Gen[" b "," t "]" => IsCIRMovingBandGenerator hν hr (j:ℝ) ξ
  At[t] Ct[t] (cirStationaryMassPriceProfile b)
local notation "Inv[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false (α[t]) ha[t]
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Frozen[" t "]" => IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false
  (s t) (d t) (m t) (t:ℝ) hb[t]
local notation "p[" h "]" => cirMovingReferenceOrbit hν hr (j:ℝ) false h L
local notation "tr[" g "]" => zeroTracePivotTrace hT S g

/-- The homogeneous light flow transports the conjugated unit to the
sum of the conjugated unit at the new date and the signed trace. -/
def HasCIRMovingFrozenOrbit : Prop :=
  ∀ (ha₀ : R ≤ rate/4) {F : ℝ → ℝ → Op}, IsPivotFormFlow S Form F → ∀ g : G,
    (∀ᵐ t ∂τ, Frozen[cl t] (g.val.1 t) (g.val.2 t)) → ∀ t : Θ,
    F 0 t (S (p[ha₀] 0)) = S (p[ha₀] t) + tr[g] t

theorem cirMovingFrozenFlow_orbit :
    HasCIRMovingFrozenOrbit hν hr j s d hT hT' m := by
  intro ha₀ F h g he t
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let p := p[ha₀]
  let q (l : ℝ) := (-L/2) • P (p l)
  have hL : 0 < L := (cirMovingCommonSpeed_bounds hν hr).1
  have hp := continuous_cirMovingReferenceOrbit hν hr (j:ℝ) false ha₀ L
  have hq : Continuous q := (continuous_const (y := -L/2)).smul ((P).continuous.comp hp)
  refine IsPivotFormFlow.moving_reference S Form hT h p q hp hq
    (fun l hl => cirMovingReferenceOrbit_primitive hν hr (j:ℝ) false ha₀ hL hl.1) g ?_ t
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with l hl hmem
  have ht : (cl l).val = l :=
    congrArg Subtype.val (clampTimeInterval_apply_of_mem hT (Ioc_subset_Icc_self hmem))
  have eq := cirMovingFrozenBalance_homogeneous hν hr j false (s (cl l)) (d (cl l))
    (m (cl l)) (cl l).2.1 ha₀ hb[cl l] _ _ hl
  change ∀ z : V, (q l + g.val.2 l) z + A[cl l] (p l + g.val.1 l) z = 0
  exact (congrArg (fun r : ℝ => ∀ z : V,
    (q r + g.val.2 l) z + A[cl l] (p r + g.val.1 l) z = 0) ht).mp eq

end DufetelleMath.MathematicalFinance
