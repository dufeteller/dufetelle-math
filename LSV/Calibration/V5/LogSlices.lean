/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.LogBudget
import LSV.Calibration.V5.WeakSolution
import LSV.Calibration.V5.LogLimit
import LSV.Calibration.V5.JointDensity

/-!
# Uniform price integrals for the logarithmic terms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative Cylinder Model point)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence H Y φ)


def lm (n : ℕ) (w : ℝ × ℝ) :=
  log ((F.A n).mean d.normalized (F.atPrice n w))

def ld (n : ℕ) (w : ℝ × ℝ) := (F.A n).logDer (tests φ n) D (F.atPrice n w)

theorem lm_meas (n : ℕ) : Measurable (F.lm n) :=
  (((F.A n).mean_measurable d.measurable_normalized).comp (F.atPrice_measurable n)).log

theorem ld_meas (n : ℕ) : Measurable (F.ld n) :=
  ((F.A n).logDer_measurable _ _).comp (F.atPrice_measurable n)

def logEnergy (r : ℝ) (n : ℕ) (w : ℝ × ℝ) := |F.lm n w|^r + |F.ld n w|^r

theorem logEnergy_meas (r : ℝ) (n : ℕ) : Measurable (F.logEnergy r n) :=
  ((F.lm_meas n).norm.pow_const r).add ((F.ld_meas n).norm.pow_const r)

theorem logEnergy_nonneg (r : ℝ) (n : ℕ) (w : ℝ × ℝ) : 0 ≤ F.logEnergy r n w := by
  unfold logEnergy
  positivity

def FiniteDissipation : Prop := ∀ n, ∀ᵐ t ∂d.scalarModel.clock,
  Integrable (fun x => (F.A n).dissipationMean (tests φ n) (F.atPrice n (t,x)))
    (Z.Q t : Measure ℝ)

theorem log_slices (hd : F.FiniteDissipation) {δ r : ℝ} (hr : B.Allows r) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ∀ᵐ t ∂d.scalarModel.late δ,
      Integrable (fun x => F.logEnergy r n (t,x)) (Z.Q t : Measure ℝ) ∧
      (∫ x, F.logEnergy r n (t,x) ∂(Z.Q t : Measure ℝ)) ≤ K * F.spend n t := by
  obtain ⟨K,hK,h⟩ := B.log_budget H hr hδ
  refine ⟨K,hK,fun n => ?_⟩
  have hl := d.scalarModel.late_le hδ.le
  filter_upwards [ae_mono hl h,ae_mono hl (hd n),ae_restrict_mem measurableSet_Icc] with t ht he ht'
  have hu : t ∈ Ioc 0 d.T := ⟨hδ.trans_le ht'.1,ht'.2⟩
  let s : Ioc (0:ℝ) d.T := ⟨t,hu⟩
  let A := (F.A n).atTime s
  let v := (F.J n).θ (s,F.m n t)
  have heq (x : ℝ) : F.atPrice n (t,x) = A.input v x := by
    simp only [atPrice,Stage.Projection.sample,Stage.Projection.parameter,Data.date_of_mem hu]
    rfl
  have ha : (Z.Q t : Measure ℝ) ≪ volume := by
    rw [← Y.q.law t hu]
    exact withDensity_absolutelyContinuous _ _
  have hi := (A.regular_mean (F.scale n) P.growth.1).integrable s v (Z.Q t : Measure ℝ)
  simp_rw [heq] at he
  have hj := (hi.fun_add (he.const_mul (t^2/8))).const_mul K
  have hm := (F.logEnergy_meas r n).comp
    ((measurable_const (a := t)).prodMk measurable_id)
  have hh : ∀ᵐ x ∂(Z.Q t : Measure ℝ), F.logEnergy r n (t,x) ≤ K *
      (A.mean (Potential.lift P.R) (A.input v x) +
        t^2/8 * A.dissipationMean (tests φ n) (A.input v x)) := by
    filter_upwards [ha.ae_le ht] with x hx
    change A.logTerms (tests φ n) D r (F.atPrice n (t,x)) ≤ _
    rw [heq]
    exact hx A (tests φ n) rfl ht'.1 (F.scale n) v
  have hf : Integrable (fun x => F.logEnergy r n (t,x)) (Z.Q t : Measure ℝ) :=
    hj.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ fun _ => F.logEnergy_nonneg _ _ _) hh
  refine ⟨hf,(integral_mono_ae hf hj hh).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hi (he.const_mul _),integral_const_mul,spend,
    Stage.Projection.spent,dite_eq_left hu]
  rfl

end Sequence

theorem sequence_dissipation (H : Target d) (Y : ScoreData B Z.Q) (hμ : P.Initial μ)
    (eq : PriceEquation d.a d.T Z.Q) (φ : ℕ → smoothCompactTests) :
    ∃ F : Sequence H Y φ, F.FiniteDissipation := by
  obtain ⟨L,_,h⟩ := B.integrated_dissipation H Y.q
  obtain ⟨F,hF⟩ := sequence_exists_large H Y hμ eq φ L
  refine ⟨F,fun n => ?_⟩
  filter_upwards [h,Y.sections,Y.slices,d.scalarModel.ae_clock] with t ht hq hs ht'
  simp only [Sequence.atPrice,Stage.Projection.sample,Stage.Projection.parameter,
    Data.date_of_mem ht']
  exact (ht ((F.A n).atTime ⟨t,ht'⟩) (tests φ n) rfl (F.test n)
    (hF.trans_eq (F.weight n).symm) ((F.J n).θ (⟨t,ht'⟩,F.m n t)) _ hq hs).1

end
end LSV.Calibration.V5
