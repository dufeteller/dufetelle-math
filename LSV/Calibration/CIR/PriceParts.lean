/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlainCurrent

/-!
# The price contribution after weak integration by parts in Sections 5.1 and 6.1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {s : ℝ}

def Good (d : V5.Data) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity d.T Q) (s : ℝ) :=
  s ∈ Ioc 0 d.T ∧ SectionDerivative univ (fun x => d.a (s,x)*q.q (s,x))
    (fun x => q.q (s,x)*J d q (s,x)-d.a (s,x)*q.q (s,x))

include H in
theorem good (hQ : V5.PriceEquation d.a d.T Q) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), Good d q s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
      (derivative H q hQ)] with s hs hh
  exact ⟨hs,hh⟩

variable (hs : Good d q s) {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ)
include H hs

theorem corrected {g : ℝ → ℝ}
    (h : ∀ x, A.pricePart t v (d.a (s,x)) x = g x +
      change (A.current t v) (d.a (s,x)) (J d q (s,x)) x / 2) :
    Integrable g (Q s : Measure ℝ) ∧
    (∫ x, A.pricePart t v (d.a (s,x)) x ∂(Q s : Measure ℝ)) = ∫ x, g x ∂(Q s : Measure ℝ) := by
  obtain ⟨hi,he⟩ := parts q hs.1 hs.2 (A.current_smooth t v) (A.current_compact t v)
  have hj := A.pricePart_integrable t v H (Q s) hs.1
  have hh : g = fun x => A.pricePart t v (d.a (s,x)) x -
      change (A.current t v) (d.a (s,x)) (J d q (s,x)) x / 2 :=
    funext fun x => by rw [h,add_sub_cancel_right]
  rw [hh]
  refine ⟨hj.sub (hi.div_const _),?_⟩
  rw [integral_sub hj (hi.div_const _),integral_div,he,zero_div,sub_zero]

theorem weighted_price (hw : A.U.mode = .weighted) :
    let F := A.center t v hw
    let g (x : ℝ) := -d.a (s,x)/2*((F x).X+(F x).Z) + J d q (s,x)*(F x).d/2
    Integrable g (Q s : Measure ℝ) ∧
    (∫ x, A.pricePart t v (d.a (s,x)) x ∂(Q s : Measure ℝ)) = ∫ x, g x ∂(Q s : Measure ℝ) := by
  intro F g
  apply corrected H q hs A t v
  intro x
  rw [A.price_correction t v hw x _ (J d q (s,x)),Center.price_eq]

theorem plain_price (hw : A.U.mode = .plain) :
    let C := A.horizontal t v
    let g (x : ℝ) := -d.a (s,x)/2*C.X x - J d q (s,x)/2*C.logM x
    Integrable g (Q s : Measure ℝ) ∧
    (∫ x, A.pricePart t v (d.a (s,x)) x ∂(Q s : Measure ℝ)) = ∫ x, g x ∂(Q s : Measure ℝ) :=
  corrected H q hs A t v (fun x => A.price_plain_correction t v hw x _ _)

end Score

end
end LSV.Calibration.CIR
