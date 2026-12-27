/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesPrice

/-!
# Three-halves parameters and the prescribed initial distribution of (X,D)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace LSV.Calibration.V5
noncomputable section


open ProbabilityTheory OriginalLSVCoefficientValues LSV.Interval.Clock
open LSV.Interval (pathHorizon)
namespace CIRLoading

variable {H : Inputs} {O : Orders H} {B : Bounds O.potential (directions H)}
  {A : Target (data H)} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {S : Solution A B μ Q}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) H.T) (inferInstance : MeasurableSpace Ω)}
  {X W : Ω → Paths H.T} {ξ : Ω → ℝ × ℝ}

theorem start3 (hg : 0 < H.g₂) (μ : ProbabilityMeasure (ℝ × ℝ))
    (S : Solution A B (toCIR (H := H) hg μ) Q) :
    S.law.toMeasure.map (fun z =>
      ((z (origin (data H))).1,reciprocal H.g₂ (z (origin (data H))).2)) = μ.toMeasure := by
  change S.law.toMeasure.map (Change.plane hg ∘ (fun z : Paths (data H).T =>
    z (origin (data H)))) = _
  rw [← Measure.map_map (Change.plane hg).measurable (ContinuousMap.measurable_eval _),S.initial]
  change (μ.toMeasure.map (Change.plane hg)).map (Change.plane hg) = _
  have hh : Change.plane hg ∘ Change.plane hg = id :=
    funext (fun z => (Change.plane hg).left_inv z)
  rw [Measure.map_map (Change.plane hg).measurable (Change.plane hg).measurable,hh,Measure.map_id]

/-- Parameters of the reciprocal equation, including the correlation
between the return and the positive-amplitude three-halves driver. -/
structure Inputs3 where
  T : ℝ
  pos : 0 < T
  target : ℝ × ℝ → ℝ
  measurable : Measurable target
  a : ℝ
  b : ℝ
  σ : ℝ
  ρ : ℝ
  g : ℝ
  ha : 0 < a
  hb : -σ^2/2 < b
  hs : 0 < σ
  hr : |ρ| < 1
  hg : 0 < g

namespace Inputs3

variable (C : Inputs3)

def inputs : Inputs where
  T := C.T
  pos := C.pos
  a := C.target
  ma := C.measurable
  κ := C.a
  θ := C.g^2*(C.b+C.σ^2)/C.a
  σ := C.g*C.σ
  hk := C.ha
  ht := (parameters C.ha C.hs C.hg C.hb).1
  hs := mul_pos C.hg C.hs
  ρ := -C.ρ
  hr := by rw [abs_neg]; exact C.hr
  g₁ := 0
  g₂ := C.g
  left := le_rfl
  right := C.hg.le
  live := by simpa using C.hg

theorem coefficients (v : ℝ) :
    drift3 C.inputs C.inputs.g₂ v = C.a*v-C.b*v^2 ∧
    diffusion3 C.inputs C.inputs.g₂ v = C.σ*v^(3/2:ℝ) ∧
    -C.inputs.ρ = C.ρ ∧ index C.inputs = 2*(1+C.b/C.σ^2) := by
  obtain ⟨_,hb,hs,hi,_,_⟩ := parameters C.ha C.hs C.hg C.hb
  refine ⟨?_,?_,neg_neg _,hi⟩
  · exact congrArg (fun b => C.a*v-b*v^2) hb
  exact congrArg (fun s => s*v^(3/2:ℝ)) hs

theorem above_one : 1 < index C.inputs := by
  obtain ⟨_,_,_,_,hh,_⟩ := parameters C.ha C.hs C.hg C.hb
  exact hh

/-- All positive deterministic initial variances, allowing any integrable initial price. -/
theorem deterministic.{u} (A : Target (data C.inputs)) (μ : ProbabilityMeasure (ℝ × ℝ))
    {v : ℝ} (hv : 0 < v) (hy : ∀ᵐ z ∂μ.toMeasure, z.2 = v)
    (hx : Integrable (fun z => exp z.1) μ.toMeasure) :
    let ν := toCIR (H := C.inputs) C.hg μ
    ∃ (O : Orders C.inputs) (B : Bounds O.potential (directions C.inputs))
      (S : Solution A B ν (A.prices ν)),
      Selected S ∧ S.Calibrated ∧ StrongPrice3.{u} S ∧ Strong3.{u} S := by
  intro ν
  obtain ⟨O⟩ := admissible C.inputs C.above_one
  have hp (p : ℝ) : Integrable (fun z => z.2^p) μ.toMeasure :=
    (integrable_const (v^p)).congr (hy.mono (fun _ hz => by dsimp; rw [hz]))
  obtain ⟨B,_,S,h⟩ := O.from_reciprocal.{u} rfl A μ
    (hy.mono (fun _ hz => hz.symm ▸ hv)) hx (hp _) (hp _)
  exact ⟨O,B,S,h⟩

end Inputs3

end CIRLoading

end
end LSV.Calibration.V5
