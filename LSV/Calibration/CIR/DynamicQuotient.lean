/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicHigh
import LSV.Calibration.CIR.DynamicSecond
import LSV.Calibration.CIR.DynamicAbsorb

/-!
# Estimate (10.2) on the solution laws from the sole inverse moment condition
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}


variable {ξ B : ℝ} (S : Dynamic.Tuning p 1 ξ)

def burden (z : ℝ × ℝ) := (1+U.J z^2)*U.M z/U.ℒ z

theorem burden_meas : Measurable U.burden :=
  ((measurable_const.add (U.J_meas.pow_const 2)).mul U.M_meas).div U.ℒ_meas

theorem burden_pos : ∀ᵐ z ∂U.law, 0 ≤ U.burden z := by
  filter_upwards [U.ae_fibres] with z hz
  exact div_nonneg (mul_nonneg (by positivity) (Physical.mean_pos _ _).le) (U.ℒ_bounds hz).1.le

theorem burden_bound
    (ht : mass D.T m ≤ B)
    (hj : Budget U.law (fun z => (1+U.J z^2)^S.P) B)
    (hm : secondCost P μ D.T m ≤ B) (hk : K ≤ B)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)))
    (hl : U.InverseMoment p K) :
    Budget U.law U.burden (4*B*U.N^(1/p)) := by
  have hn := zero_lt_one.trans_le U.one_le
  have hu := U.one_budget
  have hv := U.conditional_second hi
  refine S.regular_budget (J := fun z => 1+U.J z^2) (M := U.M) (ℒ := U.ℒ)
    rfl hn ⟨hu.integrable,hu.upper.trans ht⟩ hj ⟨hv.integrable,hv.upper.trans hm⟩
    ⟨hl.integrable,hl.upper.trans (mul_le_mul_of_nonneg_right hk hn.le)⟩ ?_
    U.burden_meas.aestronglyMeasurable
  filter_upwards [U.ae_fibres] with z hz
  exact ⟨by positivity,(Physical.mean_pos _ _).le,(U.ℒ_bounds hz).1⟩

theorem uniform_flux (D : Market) (P : Parameters) (hm : S.P ≤ m) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ {μ : ProbabilityMeasure (ℝ × ℝ)} (U : Construction (D.withTarget A) P μ m),
      Budget U.law (fun z => (1+U.J z^2)^S.P) B := by
  have hp := S.large
  obtain ⟨C,hC,h⟩ := D.H.uniform_scores D.pos (by linarith : 1 ≤ 2*S.P)
  refine ⟨2^S.P*(mass D.T m+fluxMoment (Score.constant (D.target P)) D.T (2*S.P) C m),?_⟩
  intro a A ha μ U
  have hu := h A ha U.F.equation U.F.q
  have he : Score.constant ((D.withTarget A).target P) = Score.constant (D.target P) := by
    simp only [Score.constant,Market.withTarget,Market.target,ha.2.1,ha.2.2]
  rw [← he]
  exact U.flux_square_moment (by linarith) hm hC.le hu.1 (hu.2.mono fun _ hz => hz.2)

theorem uniform_burden (D : Market) (P : Parameters) (K : ℝ) (hm : S.P ≤ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∃ C > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m, U.InverseMoment p K →
        Budget U.law U.burden (C*U.N^(1/p)) := by
  obtain ⟨M,hM⟩ := uniform_flux S D P hm
  let B := max 1 (max K (max M (max (mass D.T m) (secondCost P μ D.T m))))
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨4*B,by positivity,?_⟩
  intro a A ha U hl
  have h := hM A ha U
  have hx : max (mass D.T m) (secondCost P μ D.T m) ≤ B :=
    le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have hy : M ≤ B := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  exact U.burden_bound S ((le_max_left ..).trans hx)
    ⟨h.integrable,h.upper.trans hy⟩ ((le_max_right ..).trans hx)
    (le_max_of_le_right (le_max_left ..)) hi hl

theorem estimate_two (D : Market) (P : Parameters) (K : ℝ) (hm : S.P ≤ m)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m, U.InverseMoment p K →
        Budget U.law U.burden (ε*U.N+C) := by
  obtain ⟨B,hB,h⟩ := uniform_burden S D P K hm hi
  have hp := S.index rfl
  have h₀ := zero_lt_one.trans hp
  obtain ⟨C,hC,hc⟩ := sublinear (by positivity : 0 < 1/p)
    ((div_lt_iff₀ h₀).mpr (by linarith)) hB he
  refine ⟨C,hC,?_⟩
  intro a A ha U hl
  have hh := h A ha U hl
  exact ⟨hh.integrable,hh.upper.trans ((hc U.N U.one_le).trans (by linarith))⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
