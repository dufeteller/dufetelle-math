/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentUnitSobolevWeight
import DufetelleMath.MathematicalFinance.TangentWeakCurrentCommutator
import DufetelleMath.MathematicalFinance.TangentHigherEnergyCompatibility
import DufetelleMath.MathematicalFinance.TangentHigherPrimitiveContinuity

/-! Spatial commutator estimates for the physical tangent system. -/

open MeasureTheory Set LSV LSV.CommonMarginal

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev E := periodicSobolevH1 1 1
private abbrev F := periodicSobolevHminusOne 1 1
private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

local instance : NormedAddCommGroup F := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
local instance : NormedSpace ℝ F := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))

local instance physicalHigherOperatorNorm (n m : ℕ) : NormedAddCommGroup (H n →L[ℝ] H m) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H n) (H m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

/-- The six physical coefficients, acting by multiplication at the chosen
Sobolev order. -/
def tangentHigherPhysicalMultipliers (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) :
    Fin 6 → H s →L[ℝ] H s :=
  fun i => periodicUnitSobolevMultiplier s (tangentHigherSmoothCoefficients d hx hy i)

/-- Multiplication by the first derivatives of the six physical
coefficients. The two directions are price and factor, respectively. -/
def tangentHigherPhysicalDerivativeMultipliers (s : ℕ) (i : Fin 2)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) : Fin 6 → H s →L[ℝ] H s :=
  let D := if i = 0 then smoothPeriodicPriceDerivative else smoothPeriodicFactorDerivative
  fun j => periodicUnitSobolevMultiplier s (D (tangentHigherSmoothCoefficients d hx hy j))

/-- The strong negative divergence with the physical coefficient fields. -/
def tangentHigherPhysicalSpatialOperator (s : ℕ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) :
    H (s + 2) →L[ℝ] H s :=
  tangentHigherSpatialOperatorFromMultipliers s (tangentHigherPhysicalMultipliers (s + 2) d hx hy)

/-- The physical realization agrees with the negative divergence on
smooth fields. -/
theorem tangentHigherPhysicalSpatialOperator_on_smooth (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : Smooth) :
    ∃ v : Smooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent d u.val) z +
        partialY (tangentFactorCurrent d u.val) z)) ∧
      tangentHigherPhysicalSpatialOperator s d hx hy (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v :=
  tangentHigherSpatialOperatorFromMultipliers_physical_on_smooth s d hx hy _
    (fun i f => periodicUnitSobolevMultiplier_on_smooth (s + 2) (tangentHigherSmoothCoefficients d hx hy i) f) u

/-- Equality of bounded multipliers at different orders after restricting
the value field. -/
theorem tangentHigherPhysicalMultipliers_comp_restrict {r s : ℕ} (h : r ≤ s)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (i : Fin 6) :
    (periodicSobolevHnRestrict 1 1 h).comp (tangentHigherPhysicalMultipliers s d hx hy i) =
      (tangentHigherPhysicalMultipliers r d hx hy i).comp (periodicSobolevHnRestrict 1 1 h) :=
  periodicUnitSobolevMultiplier_commutes_restrict h (tangentHigherSmoothCoefficients d hx hy i)

private theorem tangentHigherPhysicalMultipliers_derivative (s : ℕ) (i : Fin 2)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (j : Fin 6) :
    let D := if i = 0 then periodicSobolevHnDx 1 1 s else periodicSobolevHnDy 1 1 s
    D.comp (tangentHigherPhysicalMultipliers (s + 1) d hx hy j) =
      (tangentHigherPhysicalMultipliers s d hx hy j).comp D +
        (tangentHigherPhysicalDerivativeMultipliers s i d hx hy j).comp
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ s)) := by
  fin_cases i
  · exact periodicUnitSobolevMultiplier_dx_commutator s (tangentHigherSmoothCoefficients d hx hy j)
  · exact periodicUnitSobolevMultiplier_dy_commutator s (tangentHigherSmoothCoefficients d hx hy j)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2300000 in
/-- Commuting the physical generator with either first spatial derivative
gives the differentiated-coefficient flux remainder on the lower input. -/
theorem tangentHigherPhysicalSpatialOperator_commutator (s : ℕ) (i : Fin 2)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : H (s + 3)) :
    let D := if i = 0 then periodicSobolevHnDx 1 1 else periodicSobolevHnDy 1 1
    D s (tangentHigherPhysicalSpatialOperator (s + 1) d hx hy u) -
      tangentHigherPhysicalSpatialOperator s d hx hy (D (s + 2) u) =
        periodicTangentSpatialCommutatorFromMultipliers s (tangentHigherPhysicalMultipliers (s + 2) d hx hy)
          (tangentHigherPhysicalDerivativeMultipliers (s + 2) i d hx hy)
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u) := by
  let M := tangentHigherPhysicalMultipliers (s + 3) d hx hy
  let N := tangentHigherPhysicalMultipliers (s + 2) d hx hy
  let G := tangentHigherPhysicalDerivativeMultipliers (s + 2) i d hx hy
  have hr := tangentHigherPhysicalMultipliers_comp_restrict (Nat.le_succ (s + 2)) d hx hy
  have hc := tangentHigherPhysicalMultipliers_derivative (s + 2) i d hx hy
  fin_cases i
  · exact periodicTangentSpatialOperator_dx_commutator s M N G hc hr u
  · exact periodicTangentSpatialOperator_dy_commutator s M N G hc hr u

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2700000 in
/-- The weak commutator for the actual physical coefficients is the
negative weak divergence of the commutator current on the order-one
input. -/
theorem tangentHigherPhysicalWeakSpatialOperator_commutator (i : Fin 2)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (B : E →L[ℝ] F)
    (hB : ∀ (u v : Smooth),
      B (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
        -(∫ z, v.val z * (partialX (tangentPriceCurrent d u.val) z +
          partialY (tangentFactorCurrent d u.val) z) ∂rectangleMeasure 1 1)) (u : H 2) :
    B (periodicSobolevH2EnergyDerivative i u) -
      periodicSobolevH0WeakDerivative i (tangentHigherPhysicalSpatialOperator 0 d hx hy u) =
        periodicTangentWeakSpatialCommutatorFromMultipliers (tangentHigherPhysicalMultipliers 1 d hx hy)
          (tangentHigherPhysicalDerivativeMultipliers 1 i d hx hy)
          (periodicSobolevHnRestrict 1 1 (Nat.le_succ 1) u) := by
  let A := tangentHigherPhysicalSpatialOperator 0 d hx hy
  let P := periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide)
  let Z := periodicSobolevHnToHminusOne 1 1 0
  have eq : Z.comp A = B.comp P := tangentHigherSpatialOperator_compatible_with_energy 0 d A B
    (tangentHigherPhysicalSpatialOperator_on_smooth 0 d hx hy) hB
  exact periodicTangentWeakSpatialOperator_commutator i
    (tangentHigherPhysicalMultipliers 2 d hx hy) (tangentHigherPhysicalMultipliers 1 d hx hy)
    (tangentHigherPhysicalDerivativeMultipliers 1 i d hx hy) B
    (fun v => (DFunLike.congr_fun eq v).symm) (tangentHigherPhysicalMultipliers_derivative 1 i d hx hy)
    (tangentHigherPhysicalMultipliers_comp_restrict (Nat.le_succ 1) d hx hy) u

/-- Continuous physical coefficient jets give operator-norm continuity of
the corresponding multipliers. -/
theorem continuous_tangentHigherPhysicalMultipliers {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity s d) :
    Continuous (fun p => tangentHigherPhysicalMultipliers s (d p) (hx p) (hy p)) := by
  apply continuous_pi
  intro i
  apply continuous_periodicUnitSobolevMultiplier
  intro α
  exact (continuous_tangentHigherSmoothCoefficients s d hx hy hd i α.val.1.val α.val.2.val α.prop).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- An additional derivative of the primitive jets gives continuity of
the differentiated physical multipliers. -/
theorem continuous_tangentHigherPhysicalDerivativeMultipliers {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 1) d)
    (i : Fin 2) :
    Continuous (fun p => tangentHigherPhysicalDerivativeMultipliers s i (d p) (hx p) (hy p)) := by
  apply continuous_pi
  intro j
  let g (p : P) := tangentHigherSmoothCoefficients (d p) (hx p) (hy p) j
  have hg : HigherSpatialJetContinuity (s + 1) (fun p => (g p).val) :=
    ⟨fun p => (g p).prop.1, continuous_tangentHigherSmoothCoefficients (s + 1) d hx hy hd j⟩
  fin_cases i
  · change Continuous (fun p => periodicUnitSobolevMultiplier s (smoothPeriodicPriceDerivative (g p)))
    apply continuous_periodicUnitSobolevMultiplier
    intro α
    exact (hg.derivative_x.continuous_mixed α.val.1.val α.val.2.val α.prop).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · change Continuous (fun p => periodicUnitSobolevMultiplier s (smoothPeriodicFactorDerivative (g p)))
    apply continuous_periodicUnitSobolevMultiplier
    intro α
    exact (hg.derivative_y.continuous_mixed α.val.1.val α.val.2.val α.prop).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Jointly continuous coefficient jets give operator-norm continuity of
the physical strong operator. -/
theorem continuous_tangentHigherPhysicalSpatialOperator {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    Continuous (fun p => tangentHigherPhysicalSpatialOperator s (d p) (hx p) (hy p)) :=
  continuous_tangentHigherSpatialOperatorFromMultipliers s _
    (continuous_tangentHigherPhysicalMultipliers (s + 2) d hx hy hd)

private theorem exists_uniform_operator_bound {P U V : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : P → U →L[ℝ] V) (hA : Continuous A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖A p‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun p => (hC p (mem_univ p)).trans (le_max_right _ _)⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- The order-two spatial remainder has a single bound on a compact
physical family for both first spatial derivatives. -/
theorem exists_uniform_tangentHigherPhysicalSpatialCommutator_bound {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (s : ℕ) (d : P → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 3) d) :
    ∃ C : Fin 2 → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ p i (u : H (s + 3)),
      let D := if i = 0 then periodicSobolevHnDx 1 1 else periodicSobolevHnDy 1 1
      ‖D s (tangentHigherPhysicalSpatialOperator (s + 1) (d p) (hx p) (hy p) u) -
        tangentHigherPhysicalSpatialOperator s (d p) (hx p) (hy p) (D (s + 2) u)‖ ≤
          C i * ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u‖ := by
  classical
  let M p := tangentHigherPhysicalMultipliers (s + 2) (d p) (hx p) (hy p)
  let G (i : Fin 2) p := tangentHigherPhysicalDerivativeMultipliers (s + 2) i (d p) (hx p) (hy p)
  let A (i : Fin 2) p := periodicTangentSpatialCommutatorFromMultipliers s (M p) (G i p)
  have hcM : Continuous M := continuous_tangentHigherPhysicalMultipliers (s + 2) d hx hy (hd.restrict (Nat.le_succ _))
  have hcG (i : Fin 2) : Continuous (G i) := continuous_tangentHigherPhysicalDerivativeMultipliers
    (s + 2) d hx hy hd i
  have bound (i : Fin 2) := exists_uniform_operator_bound (A i)
    (continuous_periodicTangentSpatialCommutatorFromMultipliers s M (G i) hcM (hcG i))
  choose C hC using bound
  refine ⟨C, fun i => (hC i).1, fun p i u => ?_⟩
  let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 2)) u
  have equal := tangentHigherPhysicalSpatialOperator_commutator s i (d p) (hx p) (hy p) u
  simp only [equal]
  exact ((A i p).le_opNorm r).trans (mul_le_mul_of_nonneg_right ((hC i).2 p) (norm_nonneg r))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
/-- The price and factor commutators with the energy form have a common
bound in the order-one norm on a compact physical family. -/
theorem exists_uniform_tangentHigherPhysicalWeakSpatialCommutator_bound {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    (d : P → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity 2 d) :
    ∃ C : Fin 2 → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ p i (B : E →L[ℝ] F),
      (∀ (u v : Smooth),
        B (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
          -(∫ z, v.val z * (partialX (tangentPriceCurrent (d p) u.val) z +
            partialY (tangentFactorCurrent (d p) u.val) z) ∂rectangleMeasure 1 1)) →
      ∀ u : H 2, ‖B (periodicSobolevH2EnergyDerivative i u) -
        periodicSobolevH0WeakDerivative i (tangentHigherPhysicalSpatialOperator 0 (d p) (hx p) (hy p) u)‖ ≤
          C i * ‖periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) u‖ := by
  classical
  let M p := tangentHigherPhysicalMultipliers 1 (d p) (hx p) (hy p)
  let G (i : Fin 2) p := tangentHigherPhysicalDerivativeMultipliers 1 i (d p) (hx p) (hy p)
  let A (i : Fin 2) p := periodicTangentWeakSpatialCommutatorFromMultipliers (M p) (G i p)
  have hcM : Continuous M := continuous_tangentHigherPhysicalMultipliers 1 d hx hy (hd.restrict (by decide))
  have hcG (i : Fin 2) : Continuous (G i) := continuous_tangentHigherPhysicalDerivativeMultipliers 1 d hx hy hd i
  have bound (i : Fin 2) := exists_uniform_operator_bound (A i)
    (continuous_periodicTangentWeakSpatialCommutatorFromMultipliers M (G i) hcM (hcG i))
  choose C hC using bound
  refine ⟨C, fun i => (hC i).1, fun p i B hB u => ?_⟩
  let r := periodicSobolevHnRestrict 1 1 (Nat.le_succ 1) u
  have hr : ‖periodicSobolevHnToH1 1 1 (show 1 ≤ 2 by decide) u‖ = ‖r‖ :=
    norm_periodicSobolevHnToH1_one_eq r
  have e := tangentHigherPhysicalWeakSpatialOperator_commutator i (d p) (hx p) (hy p) B hB u
  rw [e, hr]
  exact ((A i p).le_opNorm r).trans (mul_le_mul_of_nonneg_right ((hC i).2 p) (norm_nonneg r))

end
end DufetelleMath.MathematicalFinance
