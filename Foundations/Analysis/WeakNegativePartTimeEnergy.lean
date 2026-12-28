/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.NegativePartEnergyDerivative
import Foundations.Analysis.WeakConvexTimeEnergy

/-! Convex energy testing for a negative part along a weak time primitive. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "τ" T => volume.restrict (Ioc (0 : ℝ) T)

private theorem negativePartEnergy_sub_le (x y : H) :
    negativePartEnergy x-negativePartEnergy y ≤ -inner ℝ (x-y) (Lp.negPart x) := by
  have h := (negativePartEnergy_remainder x (y-x)).1
  rw [add_sub_cancel,inner_sub_right] at h
  rw [inner_sub_left,real_inner_comm (Lp.negPart x) x,real_inner_comm (Lp.negPart x) y]
  linarith

/-- On an interior time interval the upper increment of the negative-part
energy is bounded by the weak time derivative paired with the negative part. -/
theorem negativePartEnergy_increment_le_of_weakPrimitive_interior
    {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (S : V →L[ℝ] H) (u₀ : V)
    (u : Lp V 2 (volume : Measure ℝ)) (tr : ℝ → H) (htrC : Continuous tr)
    {w : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    {v : ℝ → V} (hv : MemLp v 2 volume)
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t))
    (hneg : ∀ᵐ t ∂τ T, S (v t) = Lp.negPart (tr t)) :
    negativePartEnergy (tr b)-negativePartEnergy (tr a) ≤ ∫ t in Ioc a b, -(w t (v t)) := by
  let vn (t : ℝ) := -v t
  have hnv : MemLp vn 2 volume := hv.neg
  have hg : ∀ᵐ t ∂τ T, S (vn t) = -Lp.negPart (tr t) := hneg.mono fun t ht => by
    change S (-v t) = _
    rw [map_neg,ht]
  have hC : Continuous (negativePartEnergy : H → ℝ) :=
    (Lp.continuous_negPart.norm.pow 2).div_const 2
  have hh (x y : H) : negativePartEnergy x-negativePartEnergy y ≤ inner ℝ (x-y) (-Lp.negPart x) := by
    rw [inner_neg_right]
    exact negativePartEnergy_sub_le x y
  have h := weakConvexEnergy_increment_le_of_weakPrimitive_interior ha hab hb S u₀ u tr htrC
    negativePartEnergy (fun x => -Lp.negPart x) hC Lp.continuous_negPart.neg hh
    hw mw hnv hp htr hg
  simpa only [vn,map_neg] using h

/-- The upper increment bound extends to the closed time interval. -/
theorem negativePartEnergy_increment_le_of_weakPrimitive
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H) (u₀ : V)
    (u : Lp V 2 (volume : Measure ℝ)) (tr : ℝ → H) (htrC : Continuous tr)
    {w : ℝ → Y} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    {v : ℝ → V} (hv : MemLp v 2 volume)
    (hp : ∀ᵐ t ∂τ T, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ T, tr t = S (u t))
    (hneg : ∀ᵐ t ∂τ T, S (v t) = Lp.negPart (tr t))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    negativePartEnergy (tr t)-negativePartEnergy (tr 0) ≤ ∫ s in Ioc 0 t, -(w s (v s)) := by
  let vn (t : ℝ) := -v t
  have hnv : MemLp vn 2 volume := hv.neg
  have hg : ∀ᵐ t ∂τ T, S (vn t) = -Lp.negPart (tr t) := hneg.mono fun t ht => by
    change S (-v t) = _
    rw [map_neg,ht]
  have hC : Continuous (negativePartEnergy : H → ℝ) :=
    (Lp.continuous_negPart.norm.pow 2).div_const 2
  have hh (x y : H) : negativePartEnergy x-negativePartEnergy y ≤ inner ℝ (x-y) (-Lp.negPart x) := by
    rw [inner_neg_right]
    exact negativePartEnergy_sub_le x y
  have h := weakConvexEnergy_increment_le_of_weakPrimitive hT S u₀ u tr htrC
    negativePartEnergy (fun x => -Lp.negPart x) hC Lp.continuous_negPart.neg hh
    hw mw hnv hp htr hg t ht
  simpa only [vn,map_neg] using h

end DufetelleMath.Analysis
