/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalRegularity

/-! The higher physical interpolation and its compatibility with the weak energy operator. -/

open MeasureTheory Set LSV
open scoped NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev Parameter := ↥(Icc (0 : ℝ) 1)
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
private abbrev Smooth := smoothPeriodicFunctions 1 1

/-- The higher parabolic operator for the primitive physical interpolation.
The conditional coefficients are recomputed after interpolation. -/
def interpolatedTangentHigherPhysicalOperator {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (θ : Parameter) :
    periodicHigherEnergyGraph 1 1 T s →L[ℝ] Lp (H s) 2 (volume.restrict (Ioc 0 T)) :=
  tangentHigherPhysicalParabolicOperator hT s
    (fun p : Parameter × ↥(Icc 0 T) => interpolateTangentReference p.1 (d p.2))
    (fun p => hx p.2) (fun p => hy p.2) hd.interpolate θ

/-- The family at each strong order varies continuously in operator norm. -/
theorem continuous_interpolatedTangentHigherPhysicalOperator {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) :
    Continuous (interpolatedTangentHigherPhysicalOperator hT s d hx hy hd) :=
  continuous_tangentHigherPhysicalParabolicOperator hT s
    (fun p : Parameter × ↥(Icc 0 T) => interpolateTangentReference p.1 (d p.2))
    (fun p => hx p.2) (fun p => hy p.2) hd.interpolate

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- The higher physical operator is the same parabolic equation as the
energy operator under the embedding of solution and source graphs. -/
theorem interpolatedTangentHigherPhysicalOperator_intertwines {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (θ : Parameter) :
    (periodicLpHnToHminusOne 1 1 T s).comp (interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ) =
      (interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ).comp
        (periodicHigherEnergyToEnergyGraph 1 1 T s) := by
  let I := ↥(Icc 0 T)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let dθ (p : Parameter × I) := interpolateTangentReference p.1 (d p.2)
  let hxθ (p : Parameter × I) : (dθ p).Lx = 1 := hx p.2
  let hyθ (p : Parameter × I) : (dθ p).Ly = 1 := hy p.2
  have hdθ : TangentHigherPrimitiveContinuity (s + 2) dθ := hd.interpolate
  let hd₁ := hd.toFirst (show 1 ≤ s + 2 by omega)
  have hc : Continuous (fun w : (Parameter × I) × Cell => tangentCurrentCoefficientVector (dθ w.1) w.2.val) :=
    (continuous_tangentCurrentCoefficientVector dθ 1 hyθ hd₁.interpolate).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let A := tangentHigherPhysicalTimePath hT s dθ hxθ hyθ hdθ θ
  let B := tangentSpatialTimePath dθ hc hT θ
  let R := periodicSobolevHnToH1 1 1 (show 1 ≤ s + 2 by omega)
  let Q := periodicSobolevHnToHminusOne 1 1 s
  have hcAB : ∀ᵐ t ∂μ, ∀ u : H (s + 2), Q (A t u) = B t (R u) := ae_of_all _ fun t u => by
    let w := (θ, Analysis.clampTimeInterval hT t)
    let L := tangentHigherPhysicalSpatialOperator s (dθ w) (hxθ w) (hyθ w)
    have hA : A t = L := tangentHigherPhysicalTimePath_apply hT s dθ hxθ hyθ hdθ θ t
    have hL : ∀ u : Smooth, ∃ v : Smooth,
        v.val = (fun z => -(partialX (tangentPriceCurrent (dθ w) u.val) z +
          partialY (tangentFactorCurrent (dθ w) u.val) z)) ∧
        L (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
          smoothPeriodicHigherSobolevLinearMap 1 1 s v :=
      tangentHigherPhysicalSpatialOperator_on_smooth s (dθ w) (hxθ w) (hyθ w)
    have hB (u v : Smooth) :
        B t (smoothPeriodicSobolevLinearJet 1 1 u) (smoothPeriodicSobolevLinearJet 1 1 v) =
          -(∫ z, v.val z * (partialX (tangentPriceCurrent (dθ w) u.val) z +
            partialY (tangentFactorCurrent (dθ w) u.val) z) ∂rectangleMeasure 1 1) :=
      tangentSpatialTimePath_on_smooth_clamped dθ hc hT hxθ hyθ θ t u.val v.val u.prop.1 v.prop.1 u.prop.2 v.prop.2
    have e : Q.comp L = (B t).comp R :=
      tangentHigherSpatialOperator_compatible_with_energy s (dθ w) L (B t) hL hB
    exact (congrArg (fun z : H s => Q z) (DFunLike.congr_fun hA u)).trans (DFunLike.congr_fun e u)
  exact periodicHigherEnergyToEnergyGraph_intertwines s A B hcAB

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1900000 in
/-- For a strong source, the higher solution gives the weak solution
under the embedding of the time graph. -/
theorem interpolatedTangentHigherPhysicalInverse_intertwines {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (θ : Parameter)
    (hA : (interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ).IsInvertible)
    (hB : (interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ).IsInvertible)
    (f : Lp (H s) 2 (volume.restrict (Ioc 0 T))) :
    periodicHigherEnergyToEnergyGraph 1 1 T s
        ((interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ).inverse f) =
      (interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ).inverse
        (periodicLpHnToHminusOne 1 1 T s f) := by
  let A := interpolatedTangentHigherPhysicalOperator hT s d hx hy hd θ
  let B := interpolatedTangentParabolicFamily hT d hy (hd.toFirst (by omega)) θ
  let P := periodicHigherEnergyToEnergyGraph 1 1 T s
  let Q := periodicLpHnToHminusOne 1 1 T s
  let u := A.inverse f
  have comm : Q (A u) = B (P u) := DFunLike.congr_fun
    (interpolatedTangentHigherPhysicalOperator_intertwines hT s d hx hy hd θ) u
  have ha : A u = f := hA.self_apply_inverse f
  have hb : B (B.inverse (Q f)) = Q f := hB.self_apply_inverse (Q f)
  have he : B (P u) = B (B.inverse (Q f)) :=
    (comm.symm.trans (congrArg (fun z : Lp (H s) 2 (volume.restrict (Ioc 0 T)) => Q z) ha)).trans hb.symm
  exact hB.injective he

end
end DufetelleMath.MathematicalFinance
