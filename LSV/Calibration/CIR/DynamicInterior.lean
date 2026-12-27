/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainControl
import LSV.Calibration.CIR.DynamicEstimates

/-!
# Removing the price and time weights on interior rectangles
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}


structure Interior (D : Market) (c d : ℝ) : Prop where
  pos : 0 < c
  lt : c < d
  le : d ≤ D.T

namespace Interior
variable (H : Interior D c d)
include H

theorem times : spanTime c d ≤ Fisher.times D.T :=
  Measure.restrict_mono (show Icc c d ⊆ Ioc 0 D.T from
    fun _ hx => ⟨H.pos.trans_le hx.1,hx.2.trans H.le⟩) le_rfl

theorem plane : area c d ≤ Fisher.plane D.T := Measure.prod_mono H.times le_rfl

omit H in
theorem dates : ∀ᵐ z ∂area c d, z.1 ∈ Icc c d :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))

theorem prices (hK : 0 < K) :
    ∃ l b : ℝ, 0 < l ∧ 0 < b ∧ ∀ᵐ z ∂(spanTime c d).prod (line K),
      l ≤ U.F.q.q z ∧ U.F.q.q z ≤ b := by
  let S : Strip D := ⟨c,H.pos,H.lt.trans_le H.le,K+1,by linarith⟩
  obtain ⟨l,b,hl,hb,h⟩ := S.prices U.F
  have hh : (spanTime c d).prod (line K) ≤ S.area :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl H.le) le_rfl) le_rfl
  exact ⟨l,b,hl,hb,ae_mono hh (S.ae.mono h)⟩

end Interior

theorem plane_ac : Fisher.plane D.T ≪ U.law := by
  have h : Fisher.plane D.T ≪ U.F.prices := by
    rw [Sequence.prices,Fisher.occupation_eq U.F.q]
    exact withDensity_absolutelyContinuous' U.F.q.measurable.ennreal_ofReal.aemeasurable
      ((Fisher.dates D.T).mono fun z hz => (ENNReal.ofReal_pos.mpr
        (U.F.q.positive _ hz z.2)).ne')
  exact h.trans (withDensity_absolutelyContinuous'
    (measurable_fst.pow_const U.F.m).ennreal_ofReal.aemeasurable
    (U.F.price_dates.mono fun _ hz => (ENNReal.ofReal_pos.mpr (pow_pos hz.1 _)).ne'))

theorem local_ae {R : ℝ × ℝ → Prop} (H : Interior D c d) (hr : ∀ᵐ z ∂U.law, R z) :
    ∀ᵐ z ∂area c d, R z := ae_mono H.plane (U.plane_ac.ae_le hr)

theorem local_integral {f : Field} (H : Interior D c d) (hm : Measurable f)
    (hi : Integrable f U.law) :
    Integrable (fun z => U.F.q.q z*f z) (area c d) := by
  have ht := ((Fisher.density_transfer U.F.q U.F.equation.1 _).1.mp
    ((U.F.paid_transfer _).1.mp hi)).mono_measure H.plane
  refine (ht.norm.const_mul (c^U.F.m)⁻¹).mono'
    (U.F.q.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [Interior.dates (c := c) (d := d)] with z hz
  have hp := H.pos
  have hu := hp.trans_le hz.1
  rw [mul_left_comm (U.F.q.q z),norm_mul (z.1^U.F.m),Real.norm_of_nonneg (pow_pos hu U.F.m).le,
    ← mul_assoc,inv_mul_eq_div]
  exact le_mul_of_one_le_left (norm_nonneg _)
    ((one_le_div (pow_pos hp _)).mpr (pow_le_pow_left₀ hp.le hz.1 _))

end Quadratic.Construction
end
end LSV.Calibration.CIR
