/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyScaled

/-!
# Lower semicontinuity of the unweighted energy under price regularization
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))

variable (q : PriceDensity D.T ((D.target P).prices μ))


include hi

theorem root_energy {C : ℝ} (hc : 0 < C) (hC : ∀ n, (F.U n).N ≤ C) :
    RootEnergy D P q.q H.p m .plain C := by
  obtain ⟨l,hl,ht⟩ := H.price_subsequence q
  intro i
  let a := i.weight P q.q m .plain
  have hh (n : ℕ) := scaled_square i L hC (l n)
  obtain ⟨G,hg,h₂,hb,hweak⟩ := square_limit (g := fun n => scaled L i (l n)) hc hh
  let v (z) := G z/√(a z)
  have hp : ∀ᵐ z ∂(D.model P).cylinder, 0 < a z :=
    weighted_pos i (fun t x => q.positive _ t.2 x)
  have he : (fun z => a z*v z^2) =ᵐ[(D.model P).cylinder] fun z => G z^2 := by
    filter_upwards [hp] with z hz
    unfold v
    rw [div_pow,sq_sqrt hz.le,mul_div_cancel₀ _ hz.ne']
  refine ⟨v,⟨hg.div (i.weight_measurable P q.measurable m .plain).sqrt,fun g => ?_⟩,
    h₂.integrable_sq.congr he.symm,(integral_congr_ae he).trans_le hb⟩
  have hu := moving_weight q ht i g.left
  have hx : (fun z => G z*(g.f z/√(a z))) =ᵐ[(D.model P).cylinder] fun z => v z*g.f z :=
    ae_of_all _ fun z => by unfold v; ring
  obtain ⟨hj,hpair⟩ := H.root_pairing hi q ht i hl g.right
  refine ⟨(square_product h₂ hu.limit).congr hx,hj,?_⟩
  have hm := ((hu.pairing hc hh).mono_left (Ultrafilter.of_le atTop)).add (hweak _ hu.limit)
  rw [zero_add] at hm
  rw [← integral_congr_ae hx]
  refine tendsto_nhds_unique hm ((hpair.neg.mono_left (Ultrafilter.of_le atTop)).congr'
    (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [sub_add_cancel]
  exact (probe_identity i L (l n) g).symm

theorem strip_energy (hN : F.Bounded) : StripEnergy D P q.q H.p .plain := by
  obtain ⟨C,hc,hC⟩ := hN
  exact (H.root_energy hi q hc hC).strip
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
