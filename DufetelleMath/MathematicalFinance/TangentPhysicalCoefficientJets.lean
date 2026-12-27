/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPrimitiveContinuity
import DufetelleMath.MathematicalFinance.TangentPhysicalFluxRemainders

/-! Spatial jets of the nine coefficients in the weak tangent form. -/

open LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private abbrev Plane := ℝ × ℝ

private theorem jet_partialX {P : Type*} [TopologicalSpace P] {s : ℕ} {f : P → Plane → ℝ}
    (hf : HigherSpatialJetContinuity (s + 1) f) :
    HigherSpatialJetContinuity s (fun p => partialX (f p)) := by
  refine ⟨fun p => smooth_partialX _ (hf.smooth p),?_⟩
  intro m n h
  have e (v : P × Plane) : mixedPartial (m,n) (partialX (f v.1)) v.2 =
      mixedPartial (m+1,n) (f v.1) v.2 :=
    congrFun (mixedPartial_partialX _ (hf.smooth v.1) m n) v.2
  simp_rw [e]
  exact hf.continuous_mixed (m+1) n (by omega)

private theorem jet_partialY {P : Type*} [TopologicalSpace P] {s : ℕ} {f : P → Plane → ℝ}
    (hf : HigherSpatialJetContinuity (s + 1) f) :
    HigherSpatialJetContinuity s (fun p => partialY (f p)) := by
  refine ⟨fun p => smooth_partialY _ (hf.smooth p),?_⟩
  intro m n h
  have move (g : Plane → ℝ) (k : ℕ) :
      repeatedPartialY k (partialY g) = repeatedPartialY (k+1) g := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg partialY ih
  have e (v : P × Plane) : mixedPartial (m,n) (partialY (f v.1)) v.2 =
      mixedPartial (m,n+1) (f v.1) v.2 :=
    congrFun (congrArg (repeatedPartialX m) (move (f v.1) n)) v.2
  simp_rw [e]
  exact hf.continuous_mixed m (n+1) (by omega)

private theorem jet_div_two {P : Type*} [TopologicalSpace P] {s : ℕ} {f : P → Plane → ℝ}
    (hf : HigherSpatialJetContinuity s f) :
    HigherSpatialJetContinuity s (fun p z => f p z / 2) := by
  have htwo : HigherSpatialJetContinuity s (fun (_ : P) (_ : Plane) => (2 : ℝ)) :=
    .const _ continuous_const
  exact hf.div htwo (by norm_num)

/-- Joint continuity of the primitive spatial jets through one higher
order controls each weak current coefficient and its derivatives. -/
theorem tangentCurrentCoefficientVector_has_jets {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (s : ℕ) (d : P → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s+1) d) (i : Fin 9) :
    HigherSpatialJetContinuity s (fun p z => tangentCurrentCoefficientVector (d p) z i) := by
  have H (i : Fin 6) : HigherSpatialJetContinuity (s+1)
      (fun p => (tangentHigherSmoothCoefficients (d p) (hx p) (hy p) i).val) :=
    ⟨fun p => (tangentHigherSmoothCoefficients (d p) (hx p) (hy p) i).prop.1,
      continuous_tangentHigherSmoothCoefficients (s+1) d hx hy hd i⟩
  have Haw : HigherSpatialJetContinuity (s+1) (fun p => (d p).aw) := H 0
  have Hp : HigherSpatialJetContinuity (s+1) (fun p => (d p).p) := H 1
  have Hk : HigherSpatialJetContinuity (s+1)
      (fun p => tangentMomentKernel (d p).Ly (d p).p (d p).V) := H 2
  have HC : HigherSpatialJetContinuity (s+1) (fun p => tangentMixedMultiplier (d p)) := H 3
  have HE : HigherSpatialJetContinuity (s+1) (fun p z => (d p).eta z.2 ^ 2) := H 4
  have Hb : HigherSpatialJetContinuity (s+1) (fun p z => (d p).b z.2) := H 5
  have HP : HigherSpatialJetContinuity (s+1) (fun p => (d p).P) := Haw.mul Hp
  have HCP := HC.mul Hp
  have Hlower {f : P → Plane → ℝ} (h : HigherSpatialJetContinuity (s+1) f) :
      HigherSpatialJetContinuity s f := h.restrict (Nat.le_succ s)
  fin_cases i
  · exact jet_div_two (Hlower Haw)
  · exact Hlower HC
  · exact jet_div_two (Hlower HP)
  · exact Hlower Hk
  · exact jet_partialX Hk
  · exact (jet_div_two ((jet_partialX Haw).add (Hlower Haw))).add (jet_partialY HC)
  · exact jet_div_two (((jet_partialX HP).add (Hlower HP)).add (jet_partialY HCP))
  · exact jet_div_two (Hlower HE)
  · have h := (jet_div_two (jet_partialY HE)).add
      ((HigherSpatialJetContinuity.const (fun _ : P => (-1 : ℝ)) continuous_const).mul (Hlower Hb))
    change HigherSpatialJetContinuity s (fun p z =>
      partialY (fun w => (d p).eta w.2 ^ 2) z / 2 - (d p).b z.2)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h

/-- The nine weak coefficients have the periods of the physical tangent form. -/
theorem tangentCurrentCoefficientVector_periodic (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (i : Fin 9) :
    PeriodicXY (fun z => tangentCurrentCoefficientVector d z i) 1 1 := by
  let A := tangentHigherSmoothCoefficients d hx hy
  have h₀ : PeriodicXY d.aw 1 1 := (A 0).prop.2
  have hp : PeriodicXY d.p 1 1 := (A 1).prop.2
  have hk : PeriodicXY (tangentMomentKernel d.Ly d.p d.V) 1 1 := (A 2).prop.2
  have hC : PeriodicXY (tangentMixedMultiplier d) 1 1 := (A 3).prop.2
  have hE : PeriodicXY (fun z => d.eta z.2 ^ 2) 1 1 := (A 4).prop.2
  have hb : PeriodicXY (fun z => d.b z.2) 1 1 := (A 5).prop.2
  have hP : PeriodicXY d.P 1 1 := h₀.mul hp
  have sC : ContDiff ℝ ∞ (tangentMixedMultiplier d) := (A 3).prop.1
  fin_cases i
  · exact h₀.map (· / 2)
  · exact hC
  · exact hP.map (· / 2)
  · exact hk
  · exact periodicXY_partialX _ _ _ (A 2).prop.1 hk
  · exact (((periodicXY_partialX _ _ _ d.smooth_aw h₀).add h₀).map (· / 2)).add
      (periodicXY_partialY _ _ _ sC hC)
  · exact (((periodicXY_partialX _ _ _ d.smooth_P hP).add hP).add
      (periodicXY_partialY _ _ _ (sC.mul d.sp) (hC.mul hp))).map (· / 2)
  · exact hE.map (· / 2)
  · exact ((periodicXY_partialY _ _ _ (A 4).prop.1 hE).map (· / 2)).map₂ hb (· - ·)

end DufetelleMath.MathematicalFinance
