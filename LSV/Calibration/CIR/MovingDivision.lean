/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MovingProbe

/-!
# Lower bounds on compact boxes suffice for varying reciprocal weights
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)
variable {D : Market} {P : Parameters} {qn : ℕ → (ℝ × ℝ) → ℝ} {q : ℝ × ℝ → ℝ}
  {f : Cylinder → ℝ}

theorem Interior.moving (hf : Interior D f)
    (w : (ℝ × ℝ → ℝ) → Cylinder → ℝ)
    (hw : ∀ a, Measurable a → Measurable (w a))
    (hc : ∀ b : ℝ, ∀ r R, 0 < r → ContinuousOn (w (fun _ => b)) (D.box r R))
    (hp : ∀ (a : ℝ × ℝ → ℝ) (t : D.Time) (x y : ℝ), 0 < y → 0 < a (t,x) →
      0 < w a ((t,x),y))
    (hmono : ∀ (a : ℝ × ℝ → ℝ) (t : D.Time) (x y : ℝ), 0 < y → ∀ b, b ≤ a (t,x) →
      w (fun _ => b) ((t,x),y) ≤ w a ((t,x),y))
    (hqm : Measurable q) (hnm : ∀ n, Measurable (qn n))
    (hpos : ∀ t : D.Time, ∀ x, 0 < q (t,x))
    (hl : ∀ r > (0:ℝ), ∀ R, ∃ b > (0:ℝ), ∀ n, ∀ z ∈ D.box r R, b ≤ qn n z.1)
    (ht : ∀ᵐ z ∂(D.model P).cylinder, Tendsto (fun n => w (qn n) z) atTop (𝓝 (w q z))) :
    MovingProbe (D.model P).cylinder (fun n z => f z/√(w (qn n) z)) (fun z => f z/√(w q z)) := by
  obtain ⟨r,R,hr,_,_,hs⟩ := hf.support
  obtain ⟨b,hb,hb'⟩ := hl r hr R
  have hg := hf.square_div P (hw (fun _ => b) measurable_const) (hc b)
    (fun t x y hy => hp _ t x y hy hb)
  refine MovingProbe.dominated (fun n => hf.measurable.div (hw _ (hnm n)).sqrt)
    (hf.measurable.div (hw _ hqm).sqrt) hg.norm ?_ ?_
  · intro n
    filter_upwards [Sequence.ae_interior D P] with z hz
    rw [Real.norm_eq_abs]
    by_cases h : z ∈ D.box r R
    · simp only [abs_div,abs_of_nonneg (sqrt_nonneg _)]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos
        (hp _ ⟨_,hz.1⟩ _ _ hz.2 hb)) (sqrt_le_sqrt ?_)
      exact hmono _ ⟨_,hz.1⟩ _ _ hz.2 b (hb' n _ h)
    simp [Function.support_subset_iff'.mp hs z h]
  filter_upwards [ht,Sequence.ae_interior D P] with z hz he
  exact tendsto_const_nhds.div hz.sqrt (sqrt_pos_of_pos
    (hp _ ⟨_,he.1⟩ _ _ he.2 (hpos _ _))).ne'

end
end LSV.Calibration.CIR
