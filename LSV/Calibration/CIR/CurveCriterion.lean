/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveApproximation
import LSV.Calibration.CIR.VectorSlope

/-!
# The approximation condition (8.1) with its exact weighting and quantifiers
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}

open LSV.Interval (point measurable_point)
open Physical
variable (h) (S : Strip D)


def prefactor (c : Convention D) (z : ℝ × ℝ) :=
  factorFirstPricePrefactor z.2 (D.a z) 1 (c.e z)

theorem prefactor_measurable (c : Convention D) : Measurable (prefactor c) := by
  have ha := D.H.measurable
  have hr := c.me
  unfold prefactor factorFirstPricePrefactor factorFirstCorrelation
  fun_prop

def coefficient (h : F.Curve) (c : Convention D) (z : ℝ × ℝ) :=
  (√(mean h.p z))⁻¹ • prefactor c z

theorem coefficient_measurable (c : Convention D) : Measurable (h.coefficient c) :=
  (mean_measurable h.measurable).sqrt.inv.smul (prefactor_measurable c)

theorem gap_eq (c : Convention D) (t x z : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    h.gap c t (x,y) (z,y) =
      y * Strip.sq (h.coefficient c (t,x)-h.coefficient c (t,z)) := by
  simp only [gap,cashRow,cash,Strip.sq,coefficient,prefactor,factorFirstPricePrefactor,
    factorFirstCorrelation,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_one]
  conv_rhs => lhs; rw [← Real.sq_sqrt hy]
  ring

def error (h : F.Curve) (c : Convention D) (A : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :=
  Strip.sq (h.coefficient c z - A z)

def loss (h : F.Curve) (c : Convention D) (A : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :=
  h.error c A z * (F.q.q z * mean h.p z)

def U (h : F.Curve) (c : Convention D) (S : Strip D) (A : ℝ × ℝ → ℝ × ℝ) :=
  ∫ z, h.loss c A z ∂S.area

def V (S : Strip D) (B : ℝ × ℝ → ℝ × ℝ) :=
  ∫ z, Strip.sq (B z) ∂S.area

/-- Borel approximants and representatives of their spatial derivatives.
Absolute continuity is required only on almost every time section. -/
def Criterion (h : F.Curve) (c : Convention D) (S : Strip D) : Prop :=
  ∃ A B : ℕ → ℝ × ℝ → ℝ × ℝ,
    (∀ n, Measurable (A n) ∧ Measurable (B n) ∧ S.Sections (A n) (B n) ∧
      Integrable (h.loss c (A n)) S.area ∧ Integrable (Strip.sq ∘ B n) S.area) ∧
    Tendsto (fun n => h.U c S (A n) * (1+V S (B n))) atTop (𝓝 0)

variable {h S}

theorem Criterion.approximation (hb : h.Criterion c S) : h.Approximation c S := by
  obtain ⟨A,B,hall,hl⟩ := hb
  intro a ha
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show 0 < a/9 by positivity))).exists
  obtain ⟨hm,hb',hs,hi,hg⟩ := hall n
  let E := h.error c (A n)
  let G := Strip.sq ∘ B n
  have he : Measurable E := Strip.sq_measurable.comp ((h.coefficient_measurable c).sub hm)
  have heq : (fun z => 3*E z*(F.q.q z*mean h.p z)) = (fun z => 3*h.loss c (A n) z) :=
    funext fun _ => mul_assoc ..
  refine ⟨fun z => 3*E z,fun z => 3*G z,measurable_const.mul he,
    measurable_const.mul (Strip.sq_measurable.comp hb'),
    fun _ => mul_nonneg (by norm_num) (Strip.sq_nonnegative _),
    fun _ => mul_nonneg (by norm_num) (Strip.sq_nonnegative _),
    by rw [heq]; exact hi.const_mul _,hg.const_mul _,?_,?_,?_,?_⟩
  · rw [heq,integral_const_mul,integral_const_mul]
    have hu : 0 ≤ h.U c S (A n) := by
      apply integral_nonneg_of_ae
      filter_upwards [S.ae] with z hz
      exact mul_nonneg (Strip.sq_nonnegative _) (mul_nonneg
        (F.q.positive _ (S.date hz) _).le (mean_pos _ _).le)
    change 3*h.U c S (A n)*(1+3*V S (B n)) ≤ a
    change h.U c S (A n)*(1+V S (B n)) < a/9 at hn
    linarith
  · exact fun z => ∀ x ∈ Icc (-S.K) S.K, ∀ w ∈ Icc (-S.K) S.K,
      Strip.sq (A n (z.1,x) - A n (z.1,w)) ≤ |x-w| * Strip.line G z.1 x w
  · exact Measure.quasiMeasurePreserving_fst.ae (hs.estimate hb' hg)
  intro t x z y hx hz h1 _ hy _
  rw [h.gap_eq c _ _ _ hy.le,Strip.line_scale]
  apply mul_le_mul_of_nonneg_left _ hy.le
  refine (Strip.split _ _ (A n (t,x)) (A n (t,z))).trans ?_
  have hd := h1 x hx.2 z hz.2
  change 3*E (t,x)+3*E (t,z)+_ ≤ _
  linarith only [hd]

theorem comparison.{u} (hs : h.WeakSolution L)
    (hb : ∀ S : Strip D, h.Criterion c S) :
    Unique.{u} h L c ∧ StronglyRealizable.{u} h L c :=
  ⟨approximation_unique hs fun S => (hb S).approximation,
    approximation_strong hs fun S => (hb S).approximation⟩

end Curve

end Reference

end
end LSV.Calibration.CIR
