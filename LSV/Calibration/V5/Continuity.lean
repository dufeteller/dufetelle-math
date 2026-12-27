/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Gibbs

/-!
# Continuity of the optimal dual vector at positive times (Proposition 2)

The parameters may consist of a time and a vector of prescribed moments.
Following LSV.Interval.Window, realize all price marginals on one space.
Domination here is local in time, so no cutoff away from zero is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type*} [Fintype ι]
  {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

namespace Stage
variable (A : Stage P ι)

def atTime (t : Ioc (0:ℝ) d.T) : Stage P ι := { A with t := t, ht := t.property }

theorem numerator {t : X → Ioc (0:ℝ) d.T} (ht : Continuous t)
    {x : X → ℝ} (hx : Continuous x) (θ : ι → ℝ) (k : ℝ × ℝ →ᵇ ℝ) :
    Continuous (fun s => ∫ y in d.I, exp ((A.atTime (t s)).exponent θ (x s) y) * k (x s,y)) := by
  have ht' : Continuous (fun s => (t s).val) := ht.subtype_val
  have hn (s : X) : (t s).val ≠ 0 := (t s).property.1.ne'
  have hc : Continuous (fun s => (A.atTime (t s)).cap θ) := by
    unfold cap atTime
    dsimp
    fun_prop (disch := simp [hn])
  apply continuous_iff_continuousAt.mpr
  intro u
  let K := (A.atTime (t u)).cap θ + 1
  have hK : 0 < K := add_pos (exp_pos _) zero_lt_one
  have hb : ∀ᶠ s in 𝓝 u, (A.atTime (t s)).cap θ < K :=
    hc.continuousAt.eventually (gt_mem_nhds (by unfold K; linarith))
  refine continuousAt_of_dominated ?_ ?_ ((P.integrable.const_mul K).mul_const ‖k‖) ?_
  · refine .of_forall fun s => ?_
    exact ((((A.atTime (t s)).measurable_exp θ).comp
      (measurable_const (a := x s) |>.prodMk measurable_id)).mul
      (k.continuous.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · filter_upwards [hb] with s hs
    filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    have hg := (exp_pos _).le.trans (P.majorant _ (Ioc_subset_Icc_self (t s).property) y hy)
    exact mul_le_mul (((A.atTime (t s)).exp_bound θ _ _ hy).trans
      (mul_le_mul_of_nonneg_right hs.le hg)) (k.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    have hu : Continuous (fun s => P.U ((t s).val,y)) :=
      (P.continuous P.U (by simp)).comp_continuous (ht'.prodMk continuous_const)
        (fun s => ⟨Ioc_subset_Icc_self (t s).property,hy⟩)
    have hφ (i : ι) := (A.test i).continuous
    have hk := k.continuous
    apply Continuous.continuousAt
    change Continuous (fun s => exp (((∑ i, θ i * A.test i (x s,y)) -
      A.L*P.U ((t s).val,y)) / (t s).val^2) * k (x s,y))
    fun_prop (disch := simp [hn])

def conditional (θ : ι → ℝ) (i : ι) (x : ℝ) :=
  (∫ y in d.I, exp (A.exponent θ x y) * A.test i (x,y)) / A.partition θ x

theorem conditional_continuous {t : X → Ioc (0:ℝ) d.T} (ht : Continuous t)
    {x : X → ℝ} (hx : Continuous x) (θ : ι → ℝ) (i : ι) :
    Continuous (fun s => (A.atTime (t s)).conditional θ i (x s)) := by
  have hp : Continuous (fun s => (A.atTime (t s)).partition θ (x s)) := by
    simpa only [BoundedContinuousFunction.coe_one,Pi.one_apply,mul_one,partition] using
      A.numerator ht hx θ 1
  exact (A.numerator ht hx θ (A.test i)).div hp
    (fun s => ((A.atTime (t s)).partition_pos θ _).ne')

theorem conditional_bound (θ : ι → ℝ) (i : ι) (x : ℝ) :
    ‖A.conditional θ i x‖ ≤ ‖A.test i‖ := by
  rw [conditional,norm_div,Real.norm_of_nonneg (A.partition_pos θ _).le,
    div_le_iff₀ (A.partition_pos θ _),mul_comm,partition,← integral_mul_const]
  have hi := (A.integrable_exp θ x).mul_const ‖A.test i‖
  have hm := (((A.measurable_exp θ).comp (measurable_const (a := x) |>.prodMk measurable_id)).mul
    ((A.test i).continuous.measurable.comp ((measurable_const (a := x)).prodMk measurable_id)))
  have hb : ∀ᵐ y ∂volume.restrict d.I, ‖exp (A.exponent θ x y) * A.test i (x,y)‖ ≤
      exp (A.exponent θ x y) * ‖A.test i‖ := by
    refine ae_of_all _ fun y => ?_
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (exp_pos _).le
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hi.mono' hm.aestronglyMeasurable hb).norm hi hb)

theorem conditional_raw (Q : ProbabilityMeasure ℝ) (θ : ι → ℝ) (i : ι) :
    (A.problem Q).raw θ i = ∫ x, A.conditional θ i x ∂(Q : Measure ℝ) := by
  refine (integral_prod _ (A.test_integrable Q θ i)).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [A.density_eq,conditional,div_mul_eq_mul_div,integral_div]

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (Q : X → ProbabilityMeasure ℝ) (Z : X → Ω → ℝ)
  {t : X → Ioc (0:ℝ) d.T} (ht : Continuous t)
  (hm : ∀ s, Measurable (Z s)) (hc : ∀ w, Continuous (fun s => Z s w))
  (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))

include ht hm hc hQ in
theorem moving_raw (θ : ι → ℝ) :
    Continuous (fun s => ((A.atTime (t s)).problem (Q s)).raw θ) := by
  apply continuous_pi
  intro i
  have hf (s : X) : Continuous ((A.atTime (t s)).conditional θ i) :=
    A.conditional_continuous continuous_const continuous_id θ i
  have he (s : X) : ((A.atTime (t s)).problem (Q s)).raw θ i =
      ∫ w, (A.atTime (t s)).conditional θ i (Z s w) ∂ν := by
    rw [conditional_raw,← hQ,integral_map (hm s).aemeasurable (hf s).aestronglyMeasurable]
  simp_rw [he]
  exact continuous_of_dominated
    (F := fun s w => (A.atTime (t s)).conditional θ i (Z s w))
    (bound := fun _ => ‖A.test i‖)
    (fun s => ((hf s).measurable.comp (hm s)).aestronglyMeasurable)
    (fun s => ae_of_all _ fun w => (A.atTime (t s)).conditional_bound θ i (Z s w))
    (integrable_const _) (ae_of_all _ fun w => A.conditional_continuous ht (hc w) θ i)

include ht hm hc hQ in
theorem continuous_solution (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
    {ε : ℝ} (hε : 0 < ε) {m : X → ι → ℝ} (h : Continuous m) :
    ∃ a : X → ι → ℝ, Continuous a ∧ ∀ s,
      Interval.corrected ((A.atTime (t s)).problem (Q s)).raw ε (a s) = m s := by
  have hex (s : X) : ∃ a, Interval.corrected
      ((A.atTime (t s)).problem (Q s)).raw ε a = m s := by
    obtain ⟨a,ha,_⟩ := (A.atTime (t s)).optimality (Q s) hL hε (m s)
    exact ⟨a,ha⟩
  choose a ha using hex
  exact ⟨a,Problem.continuous_optimizer (fun s => (A.atTime (t s)).problem (Q s)) hε
    (fun s => (A.atTime (t s)).admissible (Q s) hL)
    (A.moving_raw ν Q Z ht hm hc hQ) h ha,ha⟩

end Stage
end
end LSV.Calibration.V5
