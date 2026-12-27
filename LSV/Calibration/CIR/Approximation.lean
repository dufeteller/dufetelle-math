/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.StripBand
import LSV.Calibration.CIR.StripCharge

/-!
# The integrated band estimate (8.2) with the physical conditional mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}

open LSV.Interval (point measurable_point)
open Physical
variable (h) (S : Strip D)


/-- A difference form of (8.1). E is the squared endpoint error and G
is the density of the squared slope, with fixed numerical factors absorbed. -/
def Approximation (h : F.Limit) (c : Convention D) (S : Strip D) : Prop :=
  ∀ a > 0, ∃ E G : ℝ × ℝ → ℝ, Measurable E ∧ Measurable G ∧
    (∀ z, 0 ≤ E z) ∧ (∀ z, 0 ≤ G z) ∧
    let H := fun z => E z * (F.q.q z * mean h.p z)
    Integrable H S.area ∧ Integrable G S.area ∧
    (∫ z, H z ∂S.area) * (1 + ∫ z, G z ∂S.area) ≤ a ∧
    ∃ R : ℝ × ℝ → Prop, (∀ᵐ z ∂S.area, R z) ∧
      ∀ t x z y : ℝ, (t,x) ∈ S.box → (t,z) ∈ S.box → R (t,x) → R (t,z) →
        0 < y → y ≤ S.K →
          h.gap c t (x,y) (z,y) ≤ y*(E (t,x)+E (t,z)+|x-z| * Strip.line G t x z)

variable {h S}

theorem Approximation.strip_charge (hb : h.Approximation c S) : h.StripCharge c S := by
  intro η hη
  obtain ⟨l,b,_,hb',hq⟩ := S.prices F
  have hk := S.large
  let A := 2*b*S.K*(exp S.K)^2
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨E,G,me,mg,pe,pg,hi,hg,hu,R,hr,hgood⟩ :=
    hb ((η/(1+A))^2) (by positivity)
  obtain ⟨ε,he,he',hv⟩ := Strip.balance_width ha (integral_nonneg (μ := S.area) pg) hη hu
  let r := exp S.K * ε
  have hr' : 0 ≤ r := by unfold r; positivity
  let W z := S.K * r * S.window r G z
  have mw : Measurable W := measurable_const.mul (S.window_measurable mg)
  have pw (z) : 0 ≤ W z := mul_nonneg (by positivity) (S.window_nonneg pg z)
  obtain ⟨hw,hw'⟩ := S.window_total hr' mg pg hg
  have hm := hw.const_mul (S.K*r) |>.const_mul b
  have heq : ∀ᵐ z ∂S.area, 0 ≤ W z*F.q.q z ∧ W z*F.q.q z ≤ b*W z := by
    filter_upwards [S.ae] with z hz
    exact ⟨mul_nonneg (pw _) (F.q.positive _ (S.date hz) _).le,
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hq z hz).2 (pw _))⟩
  have hj : Integrable (fun z => W z * F.q.q z) S.area :=
    hm.mono' (mw.mul F.q.measurable).aestronglyMeasurable (heq.mono fun _ hz =>
      (Real.norm_of_nonneg hz.1).trans_le hz.2)
  have htotal : (∫ z, W z*F.q.q z ∂S.area) ≤ A*ε^2*(∫ z, G z ∂S.area) := by
    refine (integral_mono_ae hj hm (heq.mono fun _ hz => hz.2)).trans ?_
    rw [integral_const_mul,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw'
      (mul_nonneg hk.le hr')) hb'.le).trans_eq ?_
    unfold r A
    ring
  refine ⟨ε,he,he',E,W,me,mw,pe,pw,hi.fun_add hj,?_,
    fun z => R z ∧ Integrable (fun u => G (z.1,u)) S.space,
    hr.and (Measure.quasiMeasurePreserving_fst.ae hg.prod_right_ae),?_⟩
  · exact (integral_add hi hj).trans_le ((add_le_add le_rfl htotal).trans hv)
  intro t x z y hx hz h1 h2 hy hy' hd
  have hd' := (log_price_distance_le_price_distance S.K x z hx.2.1 hz.2.1).trans
    (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  have hw₁ := S.line_le_window pg h1.2 hx.2 hz.2 hd'
  have hu' : y*(|x-z| * Strip.line G t x z) ≤ W (t,x) := by
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hy' hd' (abs_nonneg _) hk.le) hw₁
      (Strip.line_nonneg pg _ _ _) (by positivity)
  refine (hgood t x z y hx hz h1.1 h2.1 hy hy').trans ?_
  linarith only [hu',pw (t,z)]

theorem approximation_unique.{u} (hs : h.WeakSolution L)
    (hb : ∀ S : Strip D, h.Approximation c S) : Unique.{u} h L c :=
  hs.band_unique (cash_budget fun S => (hb S).strip_charge)

theorem approximation_strong.{u} (hs : h.WeakSolution L)
    (hb : ∀ S : Strip D, h.Approximation c S) : StronglyRealizable.{u} h L c :=
  hs.band_strong (cash_budget fun S => (hb S).strip_charge)

end Limit

end Sequence

end
end LSV.Calibration.CIR
