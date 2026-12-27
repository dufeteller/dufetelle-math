/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ThreeHalvesNoise

/-!
# The three-halves SDE with the price Brownian motion prescribed first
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

def flipSecond {T : ℝ} (z : Paths T) : Paths T :=
  ⟨fun t => ((z t).1,-(z t).2),z.continuous.fst.prodMk z.continuous.snd.neg⟩

omit [IsProbabilityMeasure ν] in
theorem swap (hw : BrownianPair (data H) ν ℱ W) :
    BrownianPair (data H) ν ℱ (FactorDrivers.reverse W) := by
  have hh := FactorDrivers.pair_swap hw
  exact ⟨hh.first,hh.second,hh.independent,hh.increments⟩

omit [IsProbabilityMeasure ν] in
theorem flipped_second (hw : BrownianPair (data H) ν ℱ W) :
    BrownianPair (data H) ν ℱ (flipSecond ∘ W) :=
  swap (flipped (swap hw))

def driver3 (H : Inputs) (W : Ω → Paths H.T) (t : Icc (0:ℝ) H.T) (w : Ω) :=
  -H.ρ*(W w t).1+√(1-H.ρ^2)*(W w t).2

theorem on_price_inputs (hz : H.g₁ = 0) (hw : BrownianPair (data H) ν ℱ W)
    (h : Realizes S ν (relativeCompletedFiltration ν ℱ) ξ (flipSecond ∘ W) X) :
    ThreeHalves (pathHorizon H.T) H.pos H H.g₂ ν (relativeCompletedFiltration ν ℱ)
      (driver3 H W) (fun t w => reciprocal H.g₂ (X w t).2) := by
  let d := pathHorizon H.T
  let : Fact (0 ≤ d.T) := ⟨H.pos.le⟩
  let U := flipSecond ∘ W
  let V := fun t w => (U w t).1
  let Z := fun t w => (U w t).2
  have hv (w) : Continuous (V · w) := (U w).continuous.fst
  have hz' (w) : Continuous (Z · w) := (U w).continuous.snd
  have hu := flipped_second hw
  have hm := brownian_product_martingale_of_vector_increments ν ℱ V Z hu.first hu.second
    (fun s t hst => ⟨hu.independent s t hst,hu.increments s t hst⟩)
  let Y (w : Ω) : C(Icc (0:ℝ) H.T,ℝ) := ⟨fun t => (X w t).2,(X w).continuous.snd⟩
  let k := fun t w => H.σ*√(Y w t)
  have hc : StronglyAdapted (relativeCompletedFiltration ν ℱ) k := fun t =>
    (measurable_const.mul (h.adapted t).snd.measurable.sqrt).stronglyMeasurable
  have hkc (w) : Continuous (k · w) := continuous_const.mul (Y w).continuous.sqrt
  obtain ⟨J,K,hJ,hK,he⟩ := h.factor
  have hm' : Martingale (fun t w => V t w * Z t w) (relativeCompletedFiltration ν ℱ) ν :=
    martingale_relativeCompleted ν ℱ _ hm
  obtain ⟨hB,I,hI,hi⟩ := Mesh.combined (d := d) (hT := H.pos) (M := J) (N := K)
    (relativeCompletedFiltration_idempotent ν ℱ) hu.first.relativeCompleted hu.second.relativeCompleted
    hv hz' hm' H.hr (hc.isStronglyProgressive_of_continuous hkc) hkc hJ hK
  have hB' (w) : Continuous (Mesh.blend (d := d) H.ρ V Z · w) :=
    (continuous_const.mul (hv w)).add (continuous_const.mul (hz' w))
  have hd : driver3 H W = fun t w => -Mesh.blend (d := d) H.ρ V Z t w := by
    funext t w
    change -H.ρ*(W w t).1+√(1-H.ρ^2)*(W w t).2 =
      -(H.ρ*(W w t).1+√(1-H.ρ^2)*(-(W w t).2))
    ring
  erw [hd]
  apply three_halves (d := d) (hT := H.pos) (X := Y) (M := I) (W := Mesh.blend (d := d) H.ρ V Z)
    H (pure hz) (relativeCompletedFiltration_idempotent ν ℱ) hB hB'
    (fun t => (h.adapted t).snd) h.nonexit hI
  filter_upwards [he,hi] with w hw' hi' t
  rw [hi' t]
  exact (hw' t).trans (add_right_comm ..)

end CIRLoading

end
end LSV.Calibration.V5
