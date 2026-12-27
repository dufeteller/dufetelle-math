/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyProbes

/-!
# Convergence of root pairings with varying price density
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

variable {l : ℕ → ℕ} (ht : ∀ᵐ z ∂(D.model P).base,
  Tendsto (fun n => qn L (l n) z) atTop (𝓝 (q.q z))) (i : Axis) {f : Cylinder → ℝ}


include hi

theorem law_strong :
    Strong (D.model P).cylinder (fun n => i.law (pn L n)) (i.law H.p) := by
  cases i
  · exact H.tilted_limit hi
  exact H.density

theorem law_positive :
    (∀ n, ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ i.law (pn L n) z) ∧
    ∀ᵐ z ∂(D.model P).cylinder, 0 ≤ i.law H.p z := by
  cases i
  · simp only [Axis.law,← Physical.calibrated_eq D P]
    exact ⟨(H.calibrated hi).2.2.2.1,(H.calibrated hi).2.2.1⟩
  exact ⟨positive L,H.limit_nonnegative⟩

include H in
theorem root_squares (n : ℕ) :
    MemLp (fun z => √(i.law (pn L n) z)) 2 (D.model P).cylinder ∧
    (∫ z, √(i.law (pn L n) z)^2 ∂(D.model P).cylinder) ≤ D.T := by
  have hp := (H.law_positive hi i).1 n
  refine ⟨square_root ((H.law_strong hi i).2.1 n) hp,?_⟩
  rw [integral_congr_ae (hp.mono fun _ hz => sq_sqrt hz)]
  cases i
  · rw [Axis.law,← Physical.calibrated_eq D P]
    exact ((D.data P).calibrated_mass (H.density.2.1 n) (positive L n)
      ((H.normalized hi).2.1 n)).2.2.2.le.trans (density_mass F _)
  exact density_mass F _

omit hi in
theorem base_pair {a : Field} (ha : ∀ t : D.Time, ∀ x, 0 < a (t,x))
    (p : Cylinder → ℝ) (f : Cylinder → ℝ) :
    (fun z => √(i.law p z)*(f z/√(i.base P a z))) =ᵐ[(D.model P).cylinder]
      fun z => i.root P a p z*f z := by
  filter_upwards [Sequence.ae_interior D P] with z hz
  have hh : 0 < i.base P a z := mul_pos (ha ⟨_,hz.1⟩ _) (i.mass_pos P hz.2)
  rw [Axis.root,sqrt_div' _ hh.le]
  ring

include ht in
theorem root_pairing (hl : StrictMono l) (hf : Interior D f) :
    Integrable (fun z => i.root P q.q H.p z*f z) (D.model P).cylinder ∧
    Tendsto (fun n => ∫ z, i.root P (qn L (l n)) (pn L (l n)) z*f z ∂(D.model P).cylinder)
      atTop (𝓝 (∫ z, i.root P q.q H.p z*f z ∂(D.model P).cylinder)) := by
  obtain ⟨hu,hv,hs⟩ := H.law_strong hi i
  obtain ⟨hp,hq⟩ := H.law_positive hi i
  have hg := moving_base q ht i hf
  have h₀ := base_pair (P := P) (D := D) i (a := q.q) (fun t x => q.positive _ t.2 x) H.p f
  refine ⟨(square_product (square_root hu hq) hg.limit).congr h₀,?_⟩
  have he := hg.pairing D.pos (fun n => H.root_squares hi i (l n))
  have hj := (sqrt_pairing hv hu hp hq hs hg.limit).comp hl.tendsto_atTop
  rw [← integral_congr_ae h₀]
  have hw := he.add hj
  rw [zero_add] at hw
  refine hw.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [sub_add_cancel]
  exact integral_congr_ae (base_pair i (a := qn L (l n))
    (fun t x => (F.q _).positive _ t.2 x) _ _)
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
