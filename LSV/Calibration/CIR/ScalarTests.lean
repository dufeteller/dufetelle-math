/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarMollifiedOccupationConvergence
import LSV.ScalarMollifiedWeakEquation
import LSV.Calibration.V5.Pairing

/-!
# Extension of the scalar price equation to compactly supported C² tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open ContinuousLinearMap

namespace Price
variable {f g : ℝ → ℝ} {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ}

theorem smooth (hf : Continuous f) (hk : HasCompactSupport f) (n : ℕ) :
    ContDiff ℝ ∞ (entropyScalarMollify n f) :=
  (entropyScalarKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ)
    (entropyScalarKernel_smooth n) (hf.integrable_of_hasCompactSupport hk).locallyIntegrable

theorem commute (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (n : ℕ) :
    deriv (entropyScalarMollify n f) = entropyScalarMollify n (deriv f) := by
  funext x
  exact (hk.hasDerivAt_convolution_right (lsmul ℝ ℝ)
    ((entropyScalarBump n).integrable_normed (μ := volume)).locallyIntegrable hf x).deriv

def Approx (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ n, Continuous (F n)) ∧ (∃ B, ∀ n x, ‖F n x‖ ≤ B) ∧
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))

theorem approx (hf : Continuous f) (hk : HasCompactSupport f) :
    Approx (fun n => entropyScalarMollify n f) f := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hf
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB
  refine ⟨fun n => (smooth hf hk n).continuous,⟨‖φ‖,fun n x => ?_⟩,fun x => ?_⟩
  · simpa only [scalarMollifiedTest_eq_entropyScalarMollify] using! scalarMollifiedTest_bound n φ x
  · simpa only [scalarMollifiedTest_eq_entropyScalarMollify] using! scalarMollifiedTest_tendsto φ x

variable {F G : ℕ → ℝ → ℝ}

theorem Approx.sub (h : Approx F f) (k : Approx G g) :
    Approx (fun n x => F n x - G n x) (fun x => f x - g x) := by
  obtain ⟨A,hA⟩ := h.2.1
  obtain ⟨B,hB⟩ := k.2.1
  exact ⟨fun n => (h.1 n).sub (k.1 n),⟨A+B,fun n x =>
    (norm_sub_le _ _).trans (add_le_add (hA n x) (hB n x))⟩,
    fun x => (h.2.2 x).sub (k.2.2 x)⟩

theorem Approx.average (h : Approx F f) (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun n => ∫ x, F n x ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  obtain ⟨B,hB⟩ := h.2.1
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (h.1 n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hB n)) (ae_of_all _ h.2.2)

theorem Approx.flux (h : Approx F f) (H : V5.Target d) (hc : Continuous Q)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    Tendsto (fun n => ∫ s in Ioc 0 t, d.priceAverage Q (F n) s) atTop
      (𝓝 (∫ s in Ioc 0 t, d.priceAverage Q f s)) := by
  obtain ⟨B,hB⟩ := h.2.1
  have hs : Ioc 0 t ⊆ Icc 0 d.T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine tendsto_integral_of_dominated_convergence (fun _ => H.amax/2 * B)
    (fun n => ((H.priceAverage_integrable hc (g := fun w => F n w.2)
      ((h.1 n).measurable.comp measurable_snd) le_rfl (fun _ _ => hB n)).mono_set hs).1)
    (integrableOn_const (measure_Ioc_lt_top.ne)) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    exact H.priceAverage_bound Q (hs hst) (hB n)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
  refine tendsto_integral_of_dominated_convergence (fun _ => H.amax/2 * B)
    (fun n => (((d.ma.comp (measurable_const.prodMk measurable_id)).div_const (2:ℝ)).mul
      (h.1 n).measurable).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (fun x => ?_)) (ae_of_all _ (fun x => (h.2.2 x).const_mul _))
  rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (div_le_div_of_nonneg_right (H.abs_le _ (hs hst) x) (by norm_num))
    (hB n x) (norm_nonneg _) (half_pos H.amax_pos).le

theorem equation (H : V5.Target d) (hq : V5.PriceEquation d.a d.T Q)
    (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport f) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (∫ x, f x ∂(Q t : Measure ℝ)) = (∫ x, f x ∂(Q 0 : Measure ℝ)) +
      ∫ s in Ioc 0 t, d.priceAverage Q (fun x => deriv (deriv f) x - deriv f x) s := by
  have hd : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f by rw [← one_add_one_eq_two] at hf; exact hf)).2.2
  have a := approx hf.continuous hk
  have b := (approx (hd.continuous_deriv le_rfl) hk.deriv.deriv).sub
    (approx hd.continuous hk.deriv)
  refine tendsto_nhds_unique (a.average (Q t)) (((a.average (Q 0)).add
    (b.flux H hq.1 ht)).congr' (Eventually.of_forall fun n => ?_))
  have he := hq.2 _ (smooth hf.continuous hk n) (entropyScalarMollify_compact n _ hk) t ht
  rw [intervalIntegral.integral_of_le ht.1,commute (hf.of_le (by norm_num)) hk n,
    commute hd hk.deriv n] at he
  exact he.symm

end Price

end
end LSV.Calibration.CIR
