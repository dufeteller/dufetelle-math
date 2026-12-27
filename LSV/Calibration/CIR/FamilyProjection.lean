/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyExtraction

/-!
# Stability of the scalar generator against varying marginal laws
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


def prices (t : ℝ) := (L.law t).map Prod.fst

theorem prices_continuous : Continuous L.prices :=
  (ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).comp L.continuous

theorem price_limit (ht : t ∈ Icc 0 D.T) :
    Tendsto (fun n => F.Q (L.σ n) t) atTop (𝓝 (L.prices t)) := by
  simp_rw [← F.projected _ ht]
  exact (ProbabilityMeasure.continuous_map (f := Prod.fst) continuous_fst).continuousAt.tendsto.comp
    (L.narrow t ht)

def test (a : Field) (g : ℝ → ℝ) (s x : ℝ) := a (s,x)/2*g x

theorem test_cont {a : Field} (H : V5.Elliptic a D.T) (ht : t ∈ Icc 0 D.T)
    {g : ℝ → ℝ} (hg : Continuous g) : Continuous (test a g t) :=
  ((H.lip _ ht).continuous.div_const 2).mul hg

theorem test_meas {a : Field} {Q : ℝ → ProbabilityMeasure ℝ} (ha : Measurable a)
    (hQ : Continuous Q) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun s => ∫ x, test a g s x ∂(Q s : Measure ℝ)) := by
  have hm : Measurable (Function.uncurry (test a g)) :=
    (ha.div_const 2).mul (hg.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := narrowContinuousKernel Q hQ)).measurable

theorem test_bound {a : Field} (H : V5.Elliptic a D.T) (ht : t ∈ Icc 0 D.T)
    {g : ℝ → ℝ} (hb : ∀ x, ‖g x‖ ≤ K) (x : ℝ) : ‖test a g t x‖ ≤ H.hi/2*K := by
  have ha := H.bounds _ ht x
  have hp := H.positive.trans_le ha.1
  rw [test,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ a (t,x)/2)]
  exact mul_le_mul (div_le_div_of_nonneg_right ha.2 (by norm_num)) (hb x)
    (norm_nonneg _) (by have := hp.trans_le ha.2; positivity)

theorem test_limit (ht : t ∈ Icc 0 D.T) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ K) :
    Tendsto (fun n => ∫ x, test (F.a (L.σ n)) g t x ∂(F.Q (L.σ n) t : Measure ℝ))
      atTop (𝓝 (∫ x, test D.a g t x ∂(L.prices t : Measure ℝ))) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup _ (test_cont D.H ht hg)
    _ (test_bound D.H ht hb)
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (L.price_limit ht) f
  let r (n : ℕ) := (D.H.K:ℝ)*Flux.radius (L.σ n)/2*K
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,zero_mul] using!
      (((Flux.radius_limit.comp L.strict.tendsto_atTop).const_mul (D.H.K:ℝ)).div_const 2).mul_const K
  suffices hh : Tendsto (fun n =>
      (∫ x, test (F.a (L.σ n)) g t x ∂(F.Q (L.σ n) t : Measure ℝ)) -
      (∫ x, f x ∂(F.Q (L.σ n) t : Measure ℝ))) atTop (𝓝 0) by
    simpa only [zero_add,sub_add_cancel] using! hh.add he
  apply squeeze_zero_norm _ hr
  intro n
  let H := F.target (L.σ n)
  let ν := (F.Q (L.σ n) t : Measure ℝ)
  have hi : Integrable (test (F.a (L.σ n)) g t) ν :=
    (integrable_const _).mono' (test_cont H ht hg).aestronglyMeasurable (ae_of_all _ (test_bound H ht hb))
  rw [← integral_sub hi (f.integrable ν)]
  refine (norm_integral_le_of_norm_le_const (C := r n) ?_).trans_eq (by simp)
  refine ae_of_all _ fun x => ?_
  change ‖F.a (L.σ n) (t,x)/2*g x-D.a (t,x)/2*g x‖ ≤ _
  rw [← sub_mul,← sub_div,norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  have hp := Flux.radius_pos (L.σ n)
  exact mul_le_mul (div_le_div_of_nonneg_right (F.error _ t ht x) (by norm_num)) (hb x)
    (norm_nonneg _) (by positivity)

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
