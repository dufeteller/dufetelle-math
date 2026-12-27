/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.EnergyEvolution
import LSV.Calibration.V5.ForcedDiscount

/-!
# The scalar input needed for global continuation

The section identity and the time-integrated scalar source are the only
additional data about the marginal used below.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


variable {Q : ℝ → ProbabilityMeasure ℝ}

/-- The score on price sections and the first assertion of (26), at h'. -/
structure ScoreData (B : Bounds P D) (Q : ℝ → ProbabilityMeasure ℝ) where
  q : Interval.PriceDensity d.T Q
  S : ℝ × ℝ → ℝ
  measurable : Measurable S
  sections : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x) * S (t,x))
  slices : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    Integrable (fun x => B.source t (S (t,x))) (Q t : Measure ℝ)
  finite : IntegrableOn (fun t => ∫ x, B.source t (S (t,x)) ∂(Q t : Measure ℝ)) (Icc 0 d.T)

variable {B : Bounds P D}

def ScoreData.forcing (Y : ScoreData B Q) (H : Target d) (t : ℝ) :=
  H.priceCost * ∫ x, B.source t (Y.S (t,x)) ∂(Q t : Measure ℝ)

theorem ScoreData.nonneg (Y : ScoreData B Q) (H : Target d) (t : ℝ) :
    0 ≤ Y.forcing H t :=
  mul_nonneg H.priceCost_pos.le (integral_nonneg (fun _ => B.source_nonneg _ _))

theorem ScoreData.integrable (Y : ScoreData B Q) (H : Target d) :
    IntegrableOn (Y.forcing H) (Icc 0 d.T) := Y.finite.const_mul _

def Potential.offset (P : Potential d) :=
  d.T^2 * exp (-1) * (∫ y in d.I, P.G y)

def Stage.drain (A : Stage P ι) (φ : ι → smoothCompactTests)
    (v : ι → ℝ) (ν : ProbabilityMeasure ℝ) :=
  A.budget v ν P.R + A.t^2/8 * A.totalDissipation φ v ν

structure Dissipates (Y : ScoreData B Q) (H : Target d) (L : ℝ) : Prop where
  large : (P.rate + 4*P.alpha)*d.T^2 ≤ L
  coercive : 2*P.rate*d.T^2 ≤ L
  rate : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    ∀ {ι : Type} [Fintype ι] (A : Stage P ι) (φ : ι → smoothCompactTests),
      A.t = t → A.test = (fun i => boundedTest (φ i)) → A.L = L →
    ∀ v, A.totalRate φ v (Q t) + A.drain φ v (Q t) ≤
      L * P.C * A.budget v (Q t) P.U + Y.forcing H t

theorem ScoreData.dissipates (Y : ScoreData B Q) (H : Target d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, Dissipates Y H L := by
  obtain ⟨K,hK,k⟩ := B.integrated_dissipation H Y.q
  refine ⟨max K (max ((P.rate + 4*P.alpha)*d.T^2) (2*P.rate*d.T^2)),
    hK.trans_le (le_max_left _ _),fun L hL => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  refine ⟨h₃,h₄,?_⟩
  filter_upwards [k,Y.sections,Y.slices] with t ht he hi
  intro ι inst A φ hA hφ hl v
  have hh := (ht A φ hA hφ (h₁.trans_eq hl.symm) v (fun x => Y.S (t,x)) he hi).2
  rw [hl,add_assoc] at hh
  rw [Stage.drain,hA]
  exact hh

namespace Stage
variable (A : Stage P ι) (ν : ProbabilityMeasure ℝ) (v : ι → ℝ)

theorem budget_nonneg {f : ℝ × ℝ → ℝ} (hf : ∀ y ∈ d.I, 0 ≤ f (A.t,y)) :
    0 ≤ A.budget v ν f := by
  apply integral_nonneg
  intro x
  dsimp only
  rw [mean_law]
  exact integral_nonneg_of_ae ((A.supported _).mono hf)

theorem drain_nonneg (φ : ι → smoothCompactTests) : 0 ≤ A.drain φ v ν :=
  add_nonneg (A.budget_nonneg ν v fun y hy => zero_le_one.trans
    (P.R_one (w := (A.t,0,y)) ⟨Ioc_subset_Icc_self A.ht,hy⟩))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => A.dissipation_nonneg φ _))

theorem budget_potential (hL : (P.rate + 4*P.alpha)*d.T^2 ≤ A.L) :
    (∫ w, (A.problem ν).density v w * (A.problem ν).V w ∂(A.problem ν).ν) =
      A.L * A.budget v ν P.U := by
  have hi := A.potential_integrable ν v hL
  change Integrable _ ((ν : Measure ℝ).prod (volume.restrict d.I)) at hi
  unfold budget
  refine (integral_prod _ hi).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mean,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [A.density_eq]
  exact mul_left_comm _ _ _

end Stage
end
end LSV.Calibration.V5
