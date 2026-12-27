/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorError

/-!
# Transferring local power budgets to the original price density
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
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}


def trim (T : ℝ) (j : ℕ) (f : Field) (z : ℝ × ℝ) := Gate.keep T j z*f z
abbrev instants (T : ℝ) (m : ℕ) (c d : ℝ) := (clock T m).restrict (Ioo (c+c) (d-c))

theorem trim_meas (T : ℝ) (j : ℕ) (hf : Measurable f) : Measurable (trim T j f) :=
  (Gate.keep_meas T j).mul hf

theorem price_model : LogApprox.Model (Ioo 0 D.T) U.F.q.q U.F.q.q := by
  have hc : ContinuousOn U.F.q.q (slab (Ioo 0 D.T)) :=
    ((D.target P).joint U.F.equation U.F.q).mono fun _ hz => ⟨Ioo_subset_Ioc_self hz,mem_univ _⟩
  exact ⟨isOpen_Ioo,U.F.q.measurable,U.F.q.measurable,hc,hc,
    fun z hz => U.F.q.positive _ (Ioo_subset_Ioc_self hz) z.2,fun _ _ => le_rfl⟩

theorem instants_dates (T : ℝ) (m : ℕ) (c d : ℝ) :
    ∀ᵐ t ∂instants T m c d, t ∈ Ioo (c+c) (d-c) := ae_restrict_mem measurableSet_Ioo

theorem instants_eq (T : ℝ) (m : ℕ) (c d : ℝ) :
    LogApprox.plane (instants T m c d) = (LogApprox.plane (clock T m)).restrict
      (slab (Ioo (c+c) (d-c))) := by
  have he : slab (Ioo (c+c) (d-c)) = Ioo (c+c) (d-c) ×ˢ (univ : Set ℝ) := by ext; simp [slab]
  rw [he,LogApprox.plane,LogApprox.plane,Measure.restrict_prod_eq_prod_univ]

include A in
theorem trim_budget (h : U.Close j Q ε) (hq : LogApprox.Model (Ioo (c+c) (d-c)) Q g)
    (hf : Measurable f) (hp : 0 < p) (hL : 0 < L)
    (hb : Budget (LogApprox.law (instants D.T m c d) Q) (fun z => (|f z|/L)^p) K) :
    Budget U.law (fun z => (|trim D.T j f z|/L)^p) (2*K) := by
  let S := slab (Ioo (c+c) (d-c))
  let v (z : ℝ × ℝ) := Q z*(|f z|/L)^p
  have hm : MeasurableSet S := measurable_fst measurableSet_Ioo
  have he := hq.transfer (instants_dates D.T m c d) (fun z => (|f z|/L)^p)
  have hi : Budget (LogApprox.plane (clock D.T m)) (S.indicator v) K := by
    refine ⟨?_,?_⟩
    · rw [integrable_indicator_iff hm,IntegrableOn,← instants_eq]
      exact he.1.mp hb.integrable
    rw [integral_indicator hm,← instants_eq]
    exact he.2.ge.trans hb.upper
  have hv := U.price_model.transfer (LogApprox.clock_ae D.T m)
    (fun z => (|trim D.T j f z|/L)^p)
  rw [law,U.F.paid_eq,U.power]
  have hg := U.F.q.measurable.mul (((trim_meas D.T j hf).norm.div_const L).pow_const p)
  suffices hh : ∀ᵐ z ∂LogApprox.plane (clock D.T m),
      |U.F.q.q z*(|trim D.T j f z|/L)^p| ≤ 2*S.indicator v z by
    obtain ⟨ha,hb'⟩ := (hi.scale (by norm_num : (0:ℝ) ≤ 2)).dominate hg.aestronglyMeasurable hh
    exact ⟨hv.1.mpr ha,hv.2.le.trans ((le_abs_self _).trans hb')⟩
  filter_upwards [LogApprox.Model.dates (LogApprox.clock_ae D.T m)] with z hz
  have h₀ := U.price_model.pos z hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hw : Gate.keep D.T j z = 0
  · rw [trim,hw,zero_mul,abs_zero,zero_div,Real.zero_rpow hp.ne',mul_zero]
    apply mul_nonneg (by norm_num)
    exact indicator_nonneg (fun x hx => mul_nonneg (hq.pos x hx).le (by positivity)) z
  rw [indicator_of_mem (show z ∈ S from A.inside hw),show v z = Q z*(|f z|/L)^p from rfl,← mul_assoc]
  apply mul_le_mul (h z hw).2.1 _ (by positivity) (by have := (h z hw).1; positivity)
  apply rpow_le_rpow (by positivity) _ hp.le
  apply div_le_div_of_nonneg_right _ hL.le
  rw [trim,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Gate.keep_bound ..)
end Quadratic.Construction
end
end LSV.Calibration.CIR
