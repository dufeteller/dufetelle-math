/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MixedCost

/-!
# Two representations of the remaining price contribution in the plain entropy
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open LSV.Interval (PriceDensity SectionDerivative)
variable (D : Market) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity D.T Q)
  (t : Ioi (0:ℝ)) (v : ι → ℝ) (s : D.Time)

def Reaction (Q : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (A.correctedPrice D t v s) (Q : Measure ℝ) ∧ Integrable f (Q : Measure ℝ) ∧
  (∫ x, A.correctedPrice D t v s x ∂(Q : Measure ℝ)) = ∫ x, f x ∂(Q : Measure ℝ)

def spatialReaction (x : ℝ) :=
  -(Score.J (D.data A.P) q (s,x)/2*(A.horizontal t v).logM x)

theorem spatial_reaction (hw : A.U.mode = .plain) (hs : Score.Good (D.data A.P) q s)
    (hi : Integrable (fun x => Score.J (D.data A.P) q (s,x)) (Q s : Measure ℝ)) :
    A.Reaction D t v s (Q s) (A.spatialReaction D q t v s) := by
  obtain ⟨R,hR⟩ := A.logM_bound t v hw
  have hf : Integrable (A.spatialReaction D q t v s) (Q s : Measure ℝ) :=
    ((hi.div_const 2).mul_bdd (A.logM_continuous t v hw).aestronglyMeasurable
      (ae_of_all _ hR)).neg
  let g (x : ℝ) := -D.a (s,x)/2*(A.horizontal t v).X x -
    Score.J (D.data A.P) q (s,x)/2*(A.horizontal t v).logM x
  have hg : Integrable g (Q s : Measure ℝ) :=
    (Score.plain_price (D.target A.P) q hs A t v hw).1
  have he : (∫ x, A.pricePart t v (D.a (s,x)) x ∂(Q s : Measure ℝ)) =
      ∫ x, g x ∂(Q s : Measure ℝ) := (Score.plain_price (D.target A.P) q hs A t v hw).2
  have hp : Integrable (fun x => A.pricePart t v (D.a (s,x)) x) (Q s : Measure ℝ) :=
    A.pricePart_integrable t v (D.target A.P) _ s.2
  have hh : A.correctedPrice D t v s = fun x =>
      A.spatialReaction D q t v s x - g x + A.pricePart t v (D.a (s,x)) x := by
    funext x
    rw [correctedPrice,A.X_plain _ hw,spatialReaction]
    dsimp only [g]
    ring
  unfold Reaction
  rw [hh]
  refine ⟨(hf.sub hg).add hp,hf,?_⟩
  have hi' : Integrable (fun x => A.spatialReaction D q t v s x - g x) (Q s : Measure ℝ) := hf.sub hg
  rw [integral_add hi' hp,integral_sub hf hg,he,sub_add_cancel]

end Stage

namespace Score
variable (D : Market) (P : Parameters) {Q : ℝ → ProbabilityMeasure ℝ} {β : ℝ × ℝ → ℝ}

include P in
theorem TimeScore.reaction (hQ : V5.PriceEquation D.a D.T Q) (h : TimeScore D.T Q β) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 D.T), ∀ ht : s ∈ Ioc 0 D.T,
    ∀ (ι : Type) [Fintype ι] (A : Stage ι), A.U.mode = .plain →
      ∀ (t : Ioi (0:ℝ)) (v : ι → ℝ),
      A.Reaction D t v ⟨s,ht⟩ (Q s) (fun x => β (s,x)*A.logMean t v x) := by
  filter_upwards [h.price (D.target P) hQ] with s hs ht ι _ A hw t v
  obtain ⟨hg,hk,he⟩ := hs ι A hw t v
  have hp : Integrable (fun x => A.pricePart t v (D.a (s,x)) x) (Q s : Measure ℝ) :=
    A.pricePart_integrable t v (D.target P) _ ht
  have hh : A.correctedPrice D t v ⟨s,ht⟩ = fun x =>
      ((D.data P).a (s,x)*(A.horizontal t v).X x)/2 + A.pricePart t v (D.a (s,x)) x := by
    funext x
    rw [Stage.correctedPrice,A.X_plain _ hw]
    dsimp only [Market.data]
    ring
  unfold Stage.Reaction
  rw [hh]
  refine ⟨(hg.div_const 2).add hp,hk,?_⟩
  rw [integral_add (hg.div_const 2) hp,integral_div]
  erw [he]
  ring

end Score

end
end LSV.Calibration.CIR
