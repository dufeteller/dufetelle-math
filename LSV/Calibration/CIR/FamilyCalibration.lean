/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyProjection

/-!
# All price marginals of the narrow limit solve the original reference equation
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


theorem price_equation : V5.PriceEquation D.a D.T L.prices := by
  refine ⟨L.prices_continuous,?_⟩
  intro f hf hk t ht
  let g := fun x => deriv (deriv f) x-deriv f x
  have h₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have h₂ : ContDiff ℝ ∞ (deriv (deriv f)) := h₁.deriv'
  have hg : Continuous g := h₂.continuous.sub h₁.continuous
  obtain ⟨K,hK⟩ := (hk.deriv.deriv.sub hk.deriv).exists_bound_of_continuous hg
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hf.continuous
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous B hB
  have hu (s : ℝ) (hs : s ∈ Icc 0 D.T) :
      Tendsto (fun n => ∫ x, f x ∂(F.Q (L.σ n) s : Measure ℝ)) atTop
        (𝓝 (∫ x, f x ∂(L.prices s : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (L.price_limit hs) b
  let u (n : ℕ) (s : ℝ) :=
    ∫ x, test (F.a (L.σ n)) g s x ∂(F.Q (L.σ n) s : Measure ℝ)
  let v (s : ℝ) := ∫ x, test D.a g s x ∂(L.prices s : Measure ℝ)
  have he (n : ℕ) : Measurable (u n) :=
    test_meas (F.target _).measurable (F.equation _).1 hg
  have hd : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Icc 0 D.T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have hh : Tendsto (fun n => ∫ s in Ioc 0 t, u n s) atTop (𝓝 (∫ s in Ioc 0 t, v s)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D.H.hi/2*K)
      (fun n => (he n).aestronglyMeasurable) (integrable_const _) (fun n => ?_)
      (hd.mono fun s hs => L.test_limit hs hg hK)
    filter_upwards [hd] with s hs
    refine (norm_integral_le_of_norm_le_const
      (C := (F.target (L.σ n)).hi/2*K)
      (ae_of_all _ (test_bound (F.target (L.σ n)) hs hK))).trans_eq ?_
    rw [(F.same _).2.1,probReal_univ,mul_one]
  rw [intervalIntegral.integral_of_le ht.1]
  apply tendsto_nhds_unique (hu t ht)
  refine ((hu 0 ⟨le_rfl,D.pos.le⟩).add hh).congr' (Eventually.of_forall fun n => ?_)
  have ha := (F.equation (L.σ n)).2 f hf hk _ ht
  rw [intervalIntegral.integral_of_le ht.1] at ha
  exact ha.symm

theorem projected (ht : t ∈ Icc 0 D.T) :
    (L.law t).map Prod.fst = (D.target P).prices μ t := by
  have he : L.prices 0 = μ.map Prod.fst := by rw [prices,L.start]
  exact (D.target P).unique_prices L.price_equation (Classical.choose_spec ((D.target P).coupling μ))
    (he.trans ((D.target P).scalar_proposition μ).1.symm) ht

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
