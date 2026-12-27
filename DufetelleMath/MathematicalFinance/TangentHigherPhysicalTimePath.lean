/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalCommutators

/-! The canonical higher physical operators along a compact time path. -/

open MeasureTheory Set LSV

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1

local instance physicalTimeFormNorm (s : ℕ) : NormedAddCommGroup (H (s + 2) →L[ℝ] H s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s + 2)) (H s) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P] {T : ℝ}

private def tangentHigherPhysicalCylinderForm (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    C(P × ↥(Icc 0 T), H (s + 2) →L[ℝ] H s) :=
  ⟨fun p => tangentHigherPhysicalSpatialOperator s (d p) (hx p) (hy p),
    continuous_tangentHigherPhysicalSpatialOperator s d hx hy hd⟩

/-- The spatial strong form of the time path. Outside the physical
interval the operator is extended constantly at each endpoint. -/
def tangentHigherPhysicalTimePath (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (p : P) : BoundedContinuousFunction ℝ (H (s + 2) →L[ℝ] H s) :=
  Analysis.compactTimeOperatorPath hT (tangentHigherPhysicalCylinderForm s d hx hy hd) p

/-- The clamped time path evaluates the physical form of the reference
at the corresponding time in the interval. -/
theorem tangentHigherPhysicalTimePath_apply (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (p : P) (t : ℝ) :
    tangentHigherPhysicalTimePath hT s d hx hy hd p t =
      let q := (p, Analysis.clampTimeInterval hT t)
      tangentHigherPhysicalSpatialOperator s (d q) (hx q) (hy q) :=
  Analysis.compactTimeOperatorPath_apply hT _ p t

/-- Joint coefficient regularity gives uniform-norm continuity of the
operator-valued time path. -/
theorem continuous_tangentHigherPhysicalTimePath (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    Continuous (tangentHigherPhysicalTimePath hT s d hx hy hd) :=
  Analysis.continuous_compactTimeOperatorPath hT _

/-- The physical operator on the full higher parabolic graph, including
its time derivative. -/
def tangentHigherPhysicalParabolicOperator (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d)
    (p : P) : periodicHigherEnergyGraph 1 1 T s →L[ℝ] Lp (H s) 2 (volume.restrict (Ioc 0 T)) :=
  periodicHigherTimeOperatorPath 1 1 T s (tangentHigherPhysicalTimePath hT s d hx hy hd p)

/-- The higher parabolic operators vary continuously in operator norm. -/
theorem continuous_tangentHigherPhysicalParabolicOperator (hT : 0 ≤ T) (s : ℕ)
    (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1) (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    Continuous (tangentHigherPhysicalParabolicOperator hT s d hx hy hd) :=
  (Analysis.continuous_timeEnergyOperatorPath (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)) 0).comp
      (continuous_tangentHigherPhysicalTimePath hT s d hx hy hd)

end
end DufetelleMath.MathematicalFinance
