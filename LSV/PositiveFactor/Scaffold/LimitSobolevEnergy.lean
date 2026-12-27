/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.PositiveFactor.Scaffold.CalibratedFluxBridge
import LSV.Heston.Estimates.RootGradients
import LSV.SpaceTimeInverseRootChain

/-! The energy is passed to the actual limiting coefficient BEFORE the
exponential coordinate change. The two estimates use the same subsequence. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
variable {T : ℝ} {hT : 0 < T}
  {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
  {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
theorem positive_factor_energy_on_common_limit
    (C : PositiveCommonLimit T hT Qn pn μlog q)
    (δ : ℝ) (hδ : 0 < δ) (a : PositiveSpaceTime → ℝ)
    (ha : ∀ w, 0 < a w) (cn : ℕ → PositiveSpaceTime → ℝ)
    (hpn : ∀ n, Integrable (pn n) (positiveCylinder T))
    (hc : FluxConvergesL1 T cn (fun w => C.density w/a w))
    (hc0 : ∀ n w, 0 ≤ cn n w)
    (D : ∀ n, FactorDerivative T δ (pn (C.index n)) (cn n))
    (B : ℝ) (hB : ∀ n, (∫ w, (D n).field w ^ 2/cn n w
      ∂(volume.restrict (Icc δ T)).prod volume) ≤ B) :
    ∃ G : FactorDerivative T δ C.density (fun w => C.density w/a w),
      (∫ w, G.field w ^ 2/(C.density w/a w)
        ∂(volume.restrict (Icc δ T)).prod volume) ≤ B := by
  let κ := volume.restrict (Icc δ T)
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ positiveCylinder T :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  exact factor_derivative_limit T δ (fun n => pn (C.index n)) cn (fun n => (D n).field)
    C.density (fun w => C.density w/a w)
    (fun n => (hpn (C.index n)).mono_measure hle)
    (fun n => (hc.approximants_integrable n).mono_measure hle)
    (fun n => (D n).integrable) (C.integrable.mono_measure hle) (hc.integrable.mono_measure hle)
    (ae_of_all _ (fun w => div_nonneg (C.nonnegative w) (ha w).le))
    (fun n => ae_of_all _ (hc0 n)) (fun n => ae_of_all _ (D n).zero_weight)
    (fun n => (D n).energy) B (Eventually.of_forall hB)
    (fun φ => Eventually.of_forall (fun n => (D n).weak φ))
    (strong_L1_tendsto_mono_measure hle _ _ (fun n => hpn (C.index n)) C.integrable C.strong_density)
    (strong_L1_tendsto_mono_measure hle _ _ hc.approximants_integrable hc.integrable hc.tendsto)

/-- The price root bound passes along precisely the same outer indices. -/
theorem positive_price_root_on_common_limit
    (C : PositiveCommonLimit T hT Qn pn μlog q)
    (δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : 1 < r)
    (hpn : ∀ n, Integrable (pn n) (positiveCylinder T)) (hpn0 : ∀ n w, 0 ≤ pn n w)
    (D : ∀ n, RootDerivative T δ r (pn (C.index n)) (1,0))
    (B : ℝ) (hB : 0 ≤ B) (hBD : ∀ n,
      (∫ w, |(D n).field w|^r ∂(volume.restrict (Icc δ T)).prod volume) ≤ B) :
    ∃ G : PositiveSpaceTime → ℝ, Measurable G ∧
      MemLp G (ENNReal.ofReal r) ((volume.restrict (Icc δ T)).prod volume) ∧
      (∫ w, |G w|^r ∂(volume.restrict (Icc δ T)).prod volume) ≤ B ∧
      (∀ᵐ t ∂volume.restrict (Icc δ T),
        HasWeakDirectionalDerivative (fun z => (C.density (t,z))^(1/r)) (fun z => G (t,z)) (1,0)) := by
  let κ := volume.restrict (Icc δ T)
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hle : κ.prod volume ≤ positiveCylinder T :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  obtain ⟨_,_,G,hGm,hGLp,_,hGE,hfib,_⟩ := spaceTime_density_root_and_raw_gradient_limit κ
    (fun n => pn (C.index n)) C.density
    (fun n => (hpn (C.index n)).mono_measure hle) (C.integrable.mono_measure hle)
    (fun n => ae_of_all _ (hpn0 (C.index n))) (ae_of_all _ C.nonnegative)
    (strong_L1_tendsto_mono_measure hle _ _ (fun n => hpn (C.index n)) C.integrable C.strong_density)
    r hr (1,0) (fun n => (D n).field) (fun n => (D n).lp) B hB hBD
    (fun φ => Eventually.of_forall (fun n => (D n).weak φ))
  exact ⟨G,hGm,hGLp,hGE,hfib⟩

end
end LSV.PositiveFactor.Scaffold
