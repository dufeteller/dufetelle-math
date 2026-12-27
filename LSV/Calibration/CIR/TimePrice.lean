/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TimeDerivative

/-!
# The signed time-score term in the unweighted price dissipation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open LSV.Interval (PriceDensity SectionDerivative)
namespace Score
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} (H : V5.Target d)
  (q : PriceDensity d.T Q) {B : ℝ × ℝ → ℝ}

include H in
theorem TimeScore.price (hQ : V5.PriceEquation d.a d.T Q) (h : TimeScore d.T Q B) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      ∀ (ι : Type) [Fintype ι] (A : Stage ι), A.U.mode = .plain →
        ∀ (t : Ioi (0:ℝ)) (v : ι → ℝ),
      let C := A.horizontal t v
      let g (x : ℝ) := d.a (s,x)*(C.X x)
      let k (x : ℝ) := B (s,x)*A.logMean t v x
      Integrable g (Q s : Measure ℝ) ∧ Integrable k (Q s : Measure ℝ) ∧
      (∫ x, A.pricePart t v (d.a (s,x)) x ∂(Q s : Measure ℝ)) =
        -(∫ x, g x ∂(Q s : Measure ℝ))/2 + ∫ x, k x ∂(Q s : Measure ℝ) := by
  obtain ⟨q⟩ := Interval.priceDensity_of_kernel (H.elliptic.kernel d.T_pos.le) (H.gaussian hQ)
  filter_upwards [good H q hQ,integrable_J H q hQ,h.first,h.flux_derivative H q hQ]
    with s hs hi hb hd ι _ A hw t v
  intro C g k
  obtain ⟨K,hK⟩ := A.logMean_bound t v
  obtain ⟨R,hR⟩ := A.logM_bound t v hw
  have hm := (A.logMean_continuous t v).aestronglyMeasurable (μ := (Q s : Measure ℝ))
  have hk : Integrable k (Q s : Measure ℝ) := hb.mul_bdd hm (ae_of_all _ hK)
  let F (x : ℝ) := J d q (s,x)*C.logM x
  have hf : Integrable F (Q s : Measure ℝ) :=
    hi.mul_bdd (A.logM_continuous t v hw).aestronglyMeasurable (ae_of_all _ hR)
  have he : (∫ x, F x ∂(Q s : Measure ℝ)) = -(2*∫ x, k x ∂(Q s : Measure ℝ)) := by
    have hh := line_parts q hs.1 hd (A.logMean_section t v hw)
      (hi.mul_bdd hm (ae_of_all _ hK)) ((hb.const_mul 2).mul_bdd hm (ae_of_all _ hK)) hf
    simp only [mul_assoc,integral_const_mul] at hh
    exact hh
  obtain ⟨hj,hp⟩ := plain_price H q hs A t v hw
  have heq : (fun x => -d.a (s,x)/2*(A.horizontal t v).X x -
      J d q (s,x)/2*(A.horizontal t v).logM x) = fun x => -(g x + F x)/2 := by
    funext x
    unfold F g C
    ring
  rw [heq] at hj hp
  have hl : Integrable (fun x => g x + F x) (Q s : Measure ℝ) := by
    exact (hj.neg.mul_const (2:ℝ)).congr (ae_of_all _ fun x => by simp only [Pi.neg_apply]; ring)
  have hg : Integrable g (Q s : Measure ℝ) := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using hl.sub hf
  refine ⟨hg,hk,?_⟩
  rw [hp,integral_div,integral_neg,integral_add hg hf,he]
  ring

end Score

end
end LSV.Calibration.CIR
