/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Score
import LSV.Calibration.CIR.Absorption
import LSV.Calibration.CIR.RadialCost
import LSV.Calibration.CIR.Model

/-!
# The estimate (5.2) with a single integrable source for every rank and dual parameter
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity)

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

theorem ratio_eq (w : Inputs ι) : (A.slice w).ratio = A.M w / (A.slice w).L := by
  change |A.M w| / _ = _
  rw [abs_of_pos (A.M_pos w)]

theorem continuous_ratio : Continuous (fun w : Inputs ι => (A.slice w).ratio) := by
  simp_rw [A.ratio_eq]
  exact A.M_continuous.div A.continuous_L (fun w => (A.slice w).L_pos.ne')

end Stage

namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {α b j k ε : ℝ}

def forcing (p C t : ℝ) :=
  C + ∫ x, |t*J d q (t,x)|^p ∂(Q t : Measure ℝ)

include H in
/-- Uniform in the family of tests, the temperature and the optimizer.
The exceptional dates only depend on the scalar problem and the exponent. -/
theorem weighted_source (hQ : V5.PriceEquation d.a d.T Q) (P : Parameters)
    (hα : 0 < α) (ha : α < P.ν) (hb : 1 < b) (hj : j.HolderConjugate k)
    (hg : j*(1+1/α)/b < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ IntegrableOn (forcing q (2*k) C) (Ioc 0 d.T) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests)
        (U : Potential), U.mode = .weighted → ∀ (τ : Ioi (0:ℝ)) (v : ι → ℝ),
      let A : Stage ι := ⟨P,U,φ⟩
      let S (x : ℝ) := A.slice (τ,v,x)
      let f (x : ℝ) := t^2*(J d q (t,x))^2*(A.M (τ,v,x)/(S x).L)
      Integrable f (Q t : Measure ℝ) ∧
        (∫ x, f x ∂(Q t : Measure ℝ)) ≤ ε*((∫ x, (S x).total α b ∂(Q t : Measure ℝ))-1)
          + forcing q (2*k) C t := by
  obtain ⟨C,hC,h⟩ := Slice.source hα hb hj hg hε
  obtain ⟨hi,hj',_⟩ := moments H q hQ (show 1 ≤ 2*k by linarith [hj.symm.lt])
  refine ⟨C,hC,(integrable_const C).add hj',?_⟩
  filter_upwards [hi] with t ht
  intro ι _ φ U hw τ v A S f
  have hb' := one_pos.trans hb
  have hS : ∀ᵐ x ∂(Q t : Measure ℝ), (S x).mode = .weighted ∧ Integrable ((S x).budget α b) ray :=
    ae_of_all _ fun x => ⟨hw,((S x).radial ha hb').1⟩
  have hm : Measurable (fun x => (S x).ratio) :=
    A.continuous_ratio.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hm' := (measurable q).comp (measurable_const (a := t) |>.prodMk measurable_id)
  have he := h (Q t) S (fun x => J d q (t,x)) t hS (A.radial_integrable ha hb' _ τ v)
    ht ((measurable_const.mul (hm'.pow_const (2:ℕ))).mul hm).aestronglyMeasurable
  simp only [S,A.ratio_eq,add_assoc] at he
  exact he

end Score
end
end LSV.Calibration.CIR
