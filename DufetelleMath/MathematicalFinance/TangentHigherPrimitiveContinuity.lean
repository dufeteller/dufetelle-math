/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PeriodicSpatialJetContinuity
import DufetelleMath.MathematicalFinance.TangentCoefficientContinuity
import DufetelleMath.MathematicalFinance.TangentHigherSobolevCurrents

/-! Continuity of the recomputed coefficients at higher Sobolev orders. -/

open LSV LSV.CommonMarginal Set MeasureTheory
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private abbrev Plane := ℝ × ℝ

/-- Joint continuity assumptions on the six primitive higher spatial jets. -/
structure TangentHigherPrimitiveContinuity {P : Type*} [TopologicalSpace P]
    (s : ℕ) (d : P → TorusLSVData) : Prop where
  density : HigherSpatialJetContinuity s (fun p z => (d p).p z)
  variance : HigherSpatialJetContinuity s (fun p z => (d p).V z)
  correlation : HigherSpatialJetContinuity s (fun p z => (d p).rho z)
  localVariance : HigherSpatialJetContinuity s (fun p z => (d p).a z.1)
  volatility : HigherSpatialJetContinuity s (fun p z => (d p).eta z.2)
  drift : HigherSpatialJetContinuity s (fun p z => (d p).b z.2)

/-- The higher primitive assumptions imply the first-order assumptions
of the energy formulation. -/
theorem TangentHigherPrimitiveContinuity.toFirst {P : Type*} [TopologicalSpace P]
    {s : ℕ} {d : P → TorusLSVData} (hd : TangentHigherPrimitiveContinuity s d) (hs : 1 ≤ s) :
    TangentPrimitiveContinuity d := by
  have one {F : P → Plane → ℝ} (h : HigherSpatialJetContinuity s F) : TangentSpatialJetContinuity F :=
    ⟨h.smooth, h.value, h.continuous_mixed 1 0 hs, h.continuous_mixed 0 1 hs⟩
  exact ⟨one hd.density, one hd.variance, one hd.correlation, one hd.localVariance,
    one hd.volatility, hd.drift.value⟩

/-- The linear interpolation of the primitive fields preserves joint
continuity of the mixed derivatives through the same order. -/
theorem TangentHigherPrimitiveContinuity.interpolate {P : Type*} [TopologicalSpace P]
    {s : ℕ} {d : P → TorusLSVData} (hd : TangentHigherPrimitiveContinuity s d) :
    TangentHigherPrimitiveContinuity s
      (fun w : ↥(Icc (0 : ℝ) 1) × P => interpolateTangentReference w.1 (d w.2)) := by
  let Q := ↥(Icc (0 : ℝ) 1) × P
  let weight (q : Q) : ℝ := q.1
  have cw : Continuous weight := continuous_subtype_val.comp continuous_fst
  have w : HigherSpatialJetContinuity s (fun (q : Q) (_ : Plane) => weight q) := .const weight cw
  have w' : HigherSpatialJetContinuity s (fun (q : Q) (_ : Plane) => 1 - weight q) :=
    .const _ (continuous_const.sub cw)
  exact ⟨w'.add (w.mul (hd.density.pullback Prod.snd continuous_snd)),
    w'.add (w.mul (hd.variance.pullback Prod.snd continuous_snd)),
    w.mul (hd.correlation.pullback Prod.snd continuous_snd),
    w'.add (w.mul (hd.localVariance.pullback Prod.snd continuous_snd)),
    w'.add (w.mul (hd.volatility.pullback Prod.snd continuous_snd)),
    w.mul (hd.drift.pullback Prod.snd continuous_snd)⟩

/-- Joint continuity through a higher order supplies the same hypotheses
at every lower order. -/
theorem TangentHigherPrimitiveContinuity.restrict {P : Type*} [TopologicalSpace P]
    {r s : ℕ} {d : P → TorusLSVData} (hd : TangentHigherPrimitiveContinuity s d) (h : r ≤ s) :
    TangentHigherPrimitiveContinuity r d :=
  ⟨hd.density.restrict h, hd.variance.restrict h, hd.correlation.restrict h,
    hd.localVariance.restrict h, hd.volatility.restrict h, hd.drift.restrict h⟩

/-- Joint continuity of the primitive spatial jets gives joint continuity
of the six strong current coefficient jets after recalculation. -/
theorem continuous_tangentHigherSmoothCoefficients {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity s d) (i : Fin 6)
    (m n : ℕ) (hmn : m + n ≤ s) :
    Continuous (fun w : P × Plane =>
      mixedPartial (m,n) (tangentHigherSmoothCoefficients (d w.1) (hx w.1) (hy w.1) i).val w.2) := by
  have hq : HigherSpatialJetContinuity s (fun p z => (d p).q z.1) := by
    have e : (fun p (z : Plane) => (d p).q z.1) = fun p => liftX (marginal 1 (d p).p) := by
      funext p z
      rw [TorusLSVData.q, hy p]
      rfl
    rw [e]
    exact hd.density.marginal 1
  have hr : HigherSpatialJetContinuity s (fun p z => (d p).r z.1) := by
    have e : (fun p (z : Plane) => (d p).r z.1) =
        fun p => liftX (marginal 1 (fun z => (d p).V z * (d p).p z)) := by
      funext p z
      rw [TorusLSVData.r, hy p]
      rfl
    rw [e]
    exact (hd.variance.mul hd.density).marginal 1
  have hM : HigherSpatialJetContinuity s (fun p z => (d p).M z.1) :=
    hr.div hq (fun p z => ((d p).q_pos z.1).ne')
  have hw : HigherSpatialJetContinuity s (fun p z => (d p).w z) :=
    hd.variance.div hM (fun p z => ((d p).M_pos z.1).ne')
  have haw : HigherSpatialJetContinuity s (fun p z => (d p).aw z) := hd.localVariance.mul hw
  have hC : HigherSpatialJetContinuity s (fun p z => tangentMixedMultiplier (d p) z) :=
    (hd.correlation.mul (haw.sqrt (fun p z => (d p).aw_pos z))).mul hd.volatility
  have hk : HigherSpatialJetContinuity s (fun p z => tangentMomentKernel (d p).Ly (d p).p (d p).V z) := by
    have hm : HigherSpatialJetContinuity s (fun (_ : P) (_ : Plane) => (-1 : ℝ)) := .const _ continuous_const
    have h := (hw.add hm).div hq (fun p z => ((d p).q_pos z.1).ne')
    simpa only [tangentMomentKernel, classicalConditionalMoment, TorusLSVData.w, TorusLSVData.M,
      TorusLSVData.q, TorusLSVData.r, sub_eq_add_neg] using h
  have hη : HigherSpatialJetContinuity s (fun p z => (d p).eta z.2 ^ 2) := by
    simpa only [pow_two] using hd.volatility.mul hd.volatility
  fin_cases i
  · exact haw.continuous_mixed m n hmn
  · exact hd.density.continuous_mixed m n hmn
  · exact hk.continuous_mixed m n hmn
  · exact hC.continuous_mixed m n hmn
  · exact hη.continuous_mixed m n hmn
  · exact hd.drift.continuous_mixed m n hmn

/-- The higher parabolic path can use joint continuity of the primitive
jets. The coefficient jets on the compact cell follow after interpolation
and recomputation of the conditional quantities. -/
theorem continuous_interpolatedTangentHigherCoefficientJets {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity s d) (i : Fin 6)
    (α : PeriodicDerivativeIndex s) :
    Continuous (fun w : (↥(Icc (0 : ℝ) 1) × P) × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (interpolateTangentReference w.1.1 (d w.1.2))
          (hx w.1.2) (hy w.1.2) i).val w.2.val) :=
  (continuous_tangentHigherSmoothCoefficients s
    (fun p : ↥(Icc (0 : ℝ) 1) × P => interpolateTangentReference p.1 (d p.2))
    (fun p => hx p.2) (fun p => hy p.2) hd.interpolate i α.val.1.val α.val.2.val α.prop).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end DufetelleMath.MathematicalFinance
