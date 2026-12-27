/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxInterpolation

/-!
# The two bounds of CIR Lemma 3 for every smoothing scale and every real exponent
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (PriceDensity SectionDerivative)
open Flux (radius radius_pos radius_le radius_limit)
open LogApprox (law clock)
namespace Morrey

variable {T m p B s d : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {q : PriceDensity T Q}
  {n : ℕ} {f g J : Field}

/-- The numerators of W and V are the regularized flux and its spatial
derivative. The last two bounds are (17) raised to power p and divided by
the appropriate power of d. Both estimates use the same fields. -/
structure AtScale (T : ℝ) (q J : Field) (s p m d B : ℝ) where
  W : Field
  V : Field
  mw : Measurable W
  mv : Measurable V
  derivative : ∀ᵐ t ∂Fisher.times T, SectionDerivative univ
    (fun x => q (t,x)*W (t,x)) (fun x => q (t,x)*V (t,x))
  residual : Dynamic.Budget (law (clock T m) q) (fun z => |(J z-W z)/d^s|^p) B
  slope : Dynamic.Budget (law (clock T m) q) (fun z => |V z/d^(s-1)|^p) B

theorem Smoothed.at_scale (S : Smoothed T Q q.q J s n B)
    (ht : 0 < T) (hQ : Continuous Q) (hJ : Measurable J)
    (hs : s ≤ 1) (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hd : d ∈ Ioc (0:ℝ) 1) :
    Nonempty (AtScale T q.q J s p m d (T^(m-p)*2^p*(T+B))) := by
  obtain ⟨j,hl,hu⟩ := bracket hd
  refine ⟨S.W j,S.V j,S.mw j,S.mv j,S.derivative j,?_,?_⟩
  · exact (S.residual j).interpolate q hQ ht hp hm hn
      ((hJ.sub (S.mw j)).div_const _) (fun z => radius_factor hd.1 hl hu hs _)
  exact (S.slope j).interpolate q hQ ht hp hm hn
    ((S.mv j).div_const _) (fun z => radius_factor hd.1 hl hu (by linarith : s-1 ≤ 1) _)

/-- English CIR Lemma 3. One constant works simultaneously across all
compatible regularized targets, all initial laws and all real d in (0,1]. -/
theorem lemma_three_all {a : Field} {L : ℝ} (A : V5.Elliptic a T) (ht : 0 < T)
    (hL : 0 ≤ L) (hs : s ∈ Ioo (0:ℝ) 1) (hp : 2 < p) (hm : p ≤ m) :
    ∃ B > 0, ∀ {D : V5.Data} (H : V5.Target D), Compatible A H →
      (∀ᵐ t ∂volume.restrict (Ioc 0 D.T), SmoothDate D.a s L t) →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (P : PriceDensity D.T Q), V5.PriceEquation D.a D.T Q →
        ∀ d ∈ Ioc (0:ℝ) 1, Nonempty (AtScale D.T P.q (Score.J D P) s p m d B) := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  obtain ⟨B,hB,h⟩ := lemma_three A ht hL hs (by linarith : 1 < (n:ℝ))
  refine ⟨T^(m-p)*2^p*(T+B),by positivity,?_⟩
  intro D H hc ha Q P hQ d hd
  obtain ⟨S⟩ := h H hc ha P hQ
  rw [← hc.1]
  exact S.at_scale D.T_pos hQ.1 (Score.measurable P) hs.2.le (by linarith) hm hn.le hd

end Morrey

end
end LSV.Calibration.CIR
