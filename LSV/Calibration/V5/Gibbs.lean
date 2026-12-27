/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Optimality
import LSV.Calibration.V5.InitialEnergy
import LSV.Calibration.V5.Dissipation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The conditional family with an integrable Lyapunov envelope

Realize the duality problem on Q × dy. Normalization is performed at each
price separately. In particular every optimizer has the prescribed marginal.
The proof of continuity follows the interval Galerkin construction with
the common exponential majorant in place of its Gaussian estimate.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (Q : ProbabilityMeasure ℝ)

def problem : Problem (ℝ × ℝ) ι where
  ν := (Q : Measure ℝ).prod (volume.restrict d.I)
  τ := A.t^2
  positive := sq_pos_of_pos A.ht.1
  V w := A.L * P.U (A.t,w.2)
  φ i := A.test i
  psi θ w := A.psi θ w.1
  Z θ := ∫ x, A.psi θ x ∂(Q : Measure ℝ)

def partition (θ : ι → ℝ) (x : ℝ) := ∫ y in d.I, exp (A.exponent θ x y)

theorem partition_pos (θ : ι → ℝ) (x : ℝ) : 0 < A.partition θ x := by
  have : NeZero (volume.restrict d.I) := ⟨fun he => by
    have hw := d.isOpen.measure_pos (volume : Measure ℝ) ⟨d.left,d.segment (left_mem_Icc.mpr d.lt.le)⟩
    rw [← Measure.restrict_apply_univ,he] at hw
    simp at hw⟩
  exact integral_exp_pos (A.integrable_exp θ x)

theorem partition_meas (θ : ι → ℝ) : Measurable (A.partition θ) :=
  ((A.measurable_exp θ).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict d.I)).measurable

theorem density_eq (θ : ι → ℝ) (w : ℝ × ℝ) :
    (A.problem Q).density θ w = exp (A.exponent θ w.1 w.2) / A.partition θ w.1 := by
  change exp ((_ - A.t^2 * log (A.partition θ w.1)) / A.t^2) = _
  rw [sub_div,mul_div_cancel_left₀ _ (sq_pos_of_pos A.ht.1).ne',exp_sub,
    exp_log (A.partition_pos θ _)]
  rfl

theorem density_meas (θ : ι → ℝ) : Measurable ((A.problem Q).density θ) := by
  simp_rw [funext (A.density_eq Q θ)]
  exact (A.measurable_exp θ).div ((A.partition_meas θ).comp measurable_fst)

theorem conditional_mass (θ : ι → ℝ) (x : ℝ) :
    IntegrableOn (fun y => (A.problem Q).density θ (x,y)) d.I ∧
      (∫ y in d.I, (A.problem Q).density θ (x,y)) = 1 := by
  simp_rw [A.density_eq]
  exact ⟨(A.integrable_exp θ x).div_const _,by
    rw [integral_div]; exact div_self (A.partition_pos θ x).ne'⟩

theorem prescribed (θ : ι → ℝ) {k : ℝ → ℝ} (hk : Integrable k (Q : Measure ℝ)) :
    Integrable (fun w => (A.problem Q).density θ w * k w.1) (A.problem Q).ν ∧
    (∫ w, (A.problem Q).density θ w * k w.1 ∂(A.problem Q).ν) = ∫ x, k x ∂(Q : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun w => (A.problem Q).density θ w * k w.1)
      ((Q : Measure ℝ).prod (volume.restrict d.I)) := (A.density_meas Q θ).aestronglyMeasurable.mul
    (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := volume.restrict d.I)))
  have hi : Integrable (fun w => (A.problem Q).density θ w * k w.1) (A.problem Q).ν := by
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x =>
      (A.conditional_mass Q θ x).1.mul_const (k x),?_⟩
    refine hk.norm.congr (ae_of_all _ fun x => ?_)
    simp only [norm_mul,Real.norm_of_nonneg (exp_pos _).le,
      Problem.density,integral_mul_const]
    change _ = (∫ y in d.I, (A.problem Q).density θ (x,y)) * ‖k x‖
    rw [(A.conditional_mass Q θ x).2,one_mul]
  refine ⟨hi,?_⟩
  refine (integral_prod _ hi).trans ?_
  simp_rw [integral_mul_const,fun x => (A.conditional_mass Q θ x).2,one_mul]

theorem total (θ : ι → ℝ) :
    Integrable ((A.problem Q).density θ) (A.problem Q).ν ∧
      (∫ w, (A.problem Q).density θ w ∂(A.problem Q).ν) = 1 := by
  simpa using A.prescribed Q θ (integrable_const (1:ℝ))

theorem test_integrable (θ : ι → ℝ) (i : ι) :
    Integrable (fun w => (A.problem Q).density θ w * A.test i w) (A.problem Q).ν := by
  refine ((A.total Q θ).1.mul_const ‖A.test i‖).mono'
    ((A.density_meas Q θ).mul (A.test i).continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (A.problem Q).density θ w from (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (exp_pos _).le

/-- A lower bound independent of price. -/
theorem partition_lower (θ : ι → ℝ) (x : ℝ) :
    A.partition 0 0 ≤ A.cap θ * A.partition θ x := by
  rw [partition,partition,← integral_const_mul]
  apply integral_mono (A.integrable_exp 0 0) ((A.integrable_exp θ x).const_mul _)
  intro y
  dsimp only
  rw [cap,← exp_add,exp_le_exp,exponent,exponent,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  have h : ∑ i, -(θ i * A.test i (x,y)) ≤ ∑ i, |θ i| * ‖A.test i‖ := by
    refine Finset.sum_le_sum (fun i _ => (neg_le_abs _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (abs_nonneg _)
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem potential_integrable (θ : ι → ℝ)
    (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) :
    Integrable (fun w => (A.problem Q).density θ w * (A.problem Q).V w) (A.problem Q).ν := by
  have ht := Ioc_subset_Icc_self A.ht
  have hs := sq_pos_of_pos A.ht.1
  have hl := P.alpha_pos
  have hr := P.rate_pos
  have hL' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.ht.1.le A.ht.2 2)
    (show 0 ≤ P.rate+4*P.alpha by positivity)).trans hL
  obtain ⟨C,hC,h⟩ := P.dominated_fourth ((le_div_iff₀ hs).mpr hL')
  let B := A.cap θ * (A.cap θ / A.partition 0 0)
  have hc : 0 < A.cap θ := exp_pos _
  have hz := A.partition_pos 0 0
  have hb : 0 < B := by unfold B; positivity
  have hi := (integrable_const (μ := (Q : Measure ℝ)) (B*C)).mul_prod P.integrable
  have hm := P.mU
  have hm' : Measurable (fun w : ℝ × ℝ => P.U (A.t,w.2)) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  suffices hi' : Integrable (fun w => (A.problem Q).density θ w * P.U (A.t,w.2))
      (A.problem Q).ν by
    simpa only [problem,mul_left_comm A.L] using hi'.const_mul A.L
  refine hi.mono' ((A.density_meas Q θ).mul hm').aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem d.isOpen.measurableSet)] with w hw
  obtain ⟨x,y⟩ := w
  change y ∈ d.I at hw
  have hu := P.lower _ ht _ hw
  have hp := zero_le_one.trans hu
  have h₁ : P.U (A.t,y)*exp (-(A.L/A.t^2)*P.U (A.t,y)) ≤ C*P.G y := by
    refine le_trans ?_ (h _ ht _ hw 1 (by decide))
    rw [pow_one]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith [P.upper _ ht _ hw,abs_nonneg (P.Ut (A.t,y)),abs_nonneg (P.Uy (A.t,y)),
      abs_nonneg (P.Uyy (A.t,y))]
  have h₂ : exp (A.exponent θ x y) ≤ A.cap θ * exp (-(A.L/A.t^2)*P.U (A.t,y)) := by
    rw [cap,← exp_add,exp_le_exp,exponent,sub_div,neg_mul,div_mul_eq_mul_div]
    rw [← sub_eq_add_neg]
    refine sub_le_sub (div_le_div_of_nonneg_right ?_ hs.le) le_rfl
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (abs_nonneg _)
  have h₃ : (A.partition θ x)⁻¹ ≤ A.cap θ / A.partition 0 0 := by
    rw [← one_div,div_le_div_iff₀ (A.partition_pos θ x) hz,one_mul]
    exact A.partition_lower θ x
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (A.problem Q).density θ (x,y) from (exp_pos _).le),
    Real.norm_of_nonneg hp,A.density_eq,div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃
    (inv_pos.mpr (A.partition_pos θ x)).le (by positivity)) hp).trans ?_
  change _ ≤ B*C*P.G y
  convert mul_le_mul_of_nonneg_left h₁ hb.le using 1 <;> unfold B <;> ring

theorem admissible (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) (θ : ι → ℝ) :
    (A.problem Q).Admissible ((A.problem Q).density θ) := by
  let F := A.problem Q
  let p := F.density θ
  have hpsi (u : ι → ℝ) := A.prescribed Q θ (A.integrable_psi u (Q : Measure ℝ))
  have hv := A.potential_integrable Q θ hL
  refine ⟨ae_of_all _ fun _ => (exp_pos _).le,(A.total Q θ).1,(A.total Q θ).2,?_,
    hv,A.test_integrable Q θ,hpsi⟩
  have ht : Integrable (fun w => ∑ i, θ i * (p w * F.φ i w)) F.ν :=
    integrable_finsetSum _ fun i _ => (A.test_integrable Q θ i).const_mul _
  refine (((ht.sub hv).sub (hpsi θ).1).div_const F.τ).congr (ae_of_all _ fun w => ?_)
  change ((∑ i, θ i * (p w * F.φ i w)) - p w * F.V w - p w * F.psi θ w) / F.τ =
    p w * log (F.density θ w)
  rw [Problem.density, log_exp, ← mul_div_assoc, mul_sub,mul_sub,Finset.mul_sum]
  simp only [mul_left_comm (p w)]

theorem continuous_cap : Continuous A.cap := by
  unfold cap
  fun_prop

theorem continuous_partition (x : ℝ) : Continuous (fun θ => A.partition θ x) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  let K := A.cap θ + 1
  have hn : ∀ᶠ u in 𝓝 θ, A.cap u < K :=
    A.continuous_cap.continuousAt.eventually (gt_mem_nhds (by unfold K; linarith))
  refine continuousAt_of_dominated (F := fun u y => exp (A.exponent u x y))
    (.of_forall fun u => (A.integrable_exp u x).aestronglyMeasurable) ?_
    (P.integrable.const_mul K) ?_
  · filter_upwards [hn] with u hu
    filter_upwards [ae_restrict_mem d.isOpen.measurableSet] with y hy
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact (A.exp_bound u x y hy).trans (mul_le_mul_of_nonneg_right hu.le
      ((exp_pos _).le.trans (P.majorant _ (Ioc_subset_Icc_self A.ht) y hy)))
  · refine ae_of_all _ fun _ => ?_
    unfold exponent
    apply Continuous.continuousAt
    fun_prop

theorem continuous_raw : Continuous (A.problem Q).raw := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro θ
  let K := A.cap θ + 1
  have hc : 0 < A.cap θ := exp_pos _
  have hk : 0 < K := by unfold K; positivity
  have hz := A.partition_pos 0 0
  have hn : ∀ᶠ u in 𝓝 θ, A.cap u < K :=
    A.continuous_cap.continuousAt.eventually (gt_mem_nhds (by unfold K; linarith))
  have hi := (integrable_const (μ := (Q : Measure ℝ))
    (K * (K / A.partition 0 0) * ‖A.test i‖)).mul_prod P.integrable
  refine continuousAt_of_dominated (F := fun u w => (A.problem Q).density u w * A.test i w)
    (.of_forall fun u => (A.test_integrable Q u i).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [hn] with u hu
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem d.isOpen.measurableSet)] with w hw
    have hg := (exp_pos _).le.trans (P.majorant _ (Ioc_subset_Icc_self A.ht) w.2 hw)
    have h₁ := (A.exp_bound u w.1 w.2 hw).trans (mul_le_mul_of_nonneg_right hu.le hg)
    have h₂ : (A.partition u w.1)⁻¹ ≤ K / A.partition 0 0 := by
      rw [← one_div,div_le_div_iff₀ (A.partition_pos u w.1) hz,one_mul]
      exact (A.partition_lower u w.1).trans (mul_le_mul_of_nonneg_right hu.le
        (A.partition_pos u w.1).le)
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (A.problem Q).density u w from (exp_pos _).le),
      A.density_eq,div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul h₁ h₂ (inv_pos.mpr (A.partition_pos u w.1)).le
      (by positivity)) ((A.test i).norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · refine ae_of_all _ fun w => ?_
    simp_rw [A.density_eq]
    refine ContinuousAt.mul (ContinuousAt.div ?_ (A.continuous_partition _).continuousAt
      (A.partition_pos θ _).ne') continuousAt_const
    unfold exponent
    apply Continuous.continuousAt
    fun_prop

theorem raw_bound (θ : ι → ℝ) (i : ι) : ‖(A.problem Q).raw θ i‖ ≤ ‖A.test i‖ := by
  have h := (A.total Q θ).1.mul_const ‖A.test i‖
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (A.test_integrable Q θ i).norm h ?_).trans_eq ?_)
  · refine ae_of_all _ fun w => ?_
    change ‖(A.problem Q).density θ w * A.test i w‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (A.problem Q).density θ w from (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left ((A.test i).norm_coe_le_norm _) (exp_pos _).le
  · rw [integral_mul_const,(A.total Q θ).2,one_mul]

/-- Proposition 2 for the actual conditional Gibbs family. The reference
measure is Q × dy, so p is the conditional density. The optimizer preserves
every integrable observable of price. -/
theorem optimality (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
    {ε : ℝ} (hε : 0 < ε) (m : ι → ℝ) :
    let F := A.problem Q
    ∃ a : ι → ℝ, Interval.corrected F.raw ε a = m ∧
      ε * ‖a‖ ≤ ‖m‖ + ‖fun i => ‖A.test i‖‖ ∧
      F.Admissible (F.density a) ∧
      (∀ k : ℝ → ℝ, Integrable k (Q : Measure ℝ) →
        (∫ w, F.density a w * k w.1 ∂F.ν) = ∫ x, k x ∂(Q : Measure ℝ)) ∧
      F.primal ε m (F.density a) = F.dual ε m a ∧
      F.dual ε m a = F.free (F.density a) + ε/2 * ∑ i, (a i)^2 ∧
      (∀ u, F.dual ε m u ≤ F.dual ε m a ∧ (F.dual ε m u = F.dual ε m a → u = a)) ∧
      (∀ p, F.Admissible p → F.dual ε m a ≤ F.primal ε m p ∧
        (F.primal ε m p = F.dual ε m a → p =ᵐ[F.ν] F.density a)) := by
  obtain ⟨a,ha,hb,h⟩ := (A.problem Q).optimality (A.admissible Q hL)
    (A.continuous_raw Q) (fun i => ‖A.test i‖)
    (fun θ i => by simpa using A.raw_bound Q θ i) hε m
  exact ⟨a,ha,hb,A.admissible Q hL a,fun _ hk => (A.prescribed Q a hk).2,h⟩

end Stage
end
end LSV.Calibration.V5
