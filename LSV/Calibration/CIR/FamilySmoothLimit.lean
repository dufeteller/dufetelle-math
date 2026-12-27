/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilySmoothing

/-!
# Identification of the smoothed limit on a common full set of times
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


open LSV.Interval (Point smoothLaw smoothLaw_mass smoothLaw_tendsto)
open scoped Convolution

theorem smoothed_law (k n : ℕ) :
    ∀ᵐ t ∂(D.model P).clock, ∀ z, F.smoothed k n (t,z) = smoothLaw k (F.ν n t) z := by
  filter_upwards [(F.U n).h.slices] with t ht z
  change lsvMollify k (fun y => (D.model P).extended (F.density n) (t,y)) z = _
  change (F.ν n t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw (F.density n) t at ht
  rw [lsvMollify_eq_right,convolution_def,smoothLaw,ht,Model.sliceLaw,
    integral_withDensity_ofReal _ _ (Model.slice_measurable (F.U n).h.measurable t).aemeasurable
      (ae_of_all _ fun _ => (F.U n).h.nonnegative _)]
  exact (D.model P).extended_average (F.density n) t (fun y => lsvKernel k (z-y))

namespace Narrow
variable {F} (L : F.Narrow)

theorem smoothed_limit (k : ℕ) :
    ∃ g : Point → ℝ, Integrable g (D.model P).ambient ∧
      Tendsto (fun n => ∫ z, |F.smoothed k (L.σ n) z - g z| ∂(D.model P).ambient) atTop (𝓝 0) := by
  let f (n : ℕ) := F.smoothed k (L.σ n)
  let G (z : Point) := liminf (fun n => f n z) atTop
  have hm : Measurable G := Measurable.liminf (fun n => spatialMollification_measurable k _
    ((D.model P).extended_measurable (F.U (L.σ n)).h.measurable))
  have hi (n : ℕ) : Integrable (f n) (D.model P).ambient := F.smoothed_integrable _ _
  have he : ∀ᵐ t ∂(D.model P).clock, Integrable (fun z => G (t,z)) volume ∧
      (∫ z, G (t,z)) = 1 ∧ (∀ n, (∫ z, f n (t,z)) = 1) ∧
      ∀ z, 0 ≤ G (t,z) ∧ Tendsto (fun n => f n (t,z)) atTop (𝓝 (G (t,z))) := by
    filter_upwards [(D.model P).ae_clock,ae_all_iff.2 (F.smoothed_law k)] with t ht hv
    have hu (z) : Tendsto (fun n => f n (t,z)) atTop (𝓝 (smoothLaw k (L.law t) z)) :=
      (smoothLaw_tendsto k (L.narrow t ⟨ht.1.le,ht.2⟩) z).congr'
        (Eventually.of_forall fun _ => (hv _ _).symm)
    have hh (z) : G (t,z) = smoothLaw k (L.law t) z := (hu z).liminf_eq
    simp_rw [hh]
    refine ⟨(smoothLaw_mass k _).1,(smoothLaw_mass k _).2,fun n => ?_,fun z =>
      ⟨ge_of_tendsto (hu z) (Eventually.of_forall fun _ => F.smoothed_nonneg _ _ _),hu z⟩⟩
    exact (integral_congr_ae (ae_of_all _ (hv (L.σ n)))).trans (smoothLaw_mass k _).2
  have hj : Integrable G (D.model P).ambient := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨he.mono fun _ h => h.1,?_⟩
    refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [he] with t ht
    simp only [Real.norm_of_nonneg (ht.2.2.2 _).1,ht.2.1]
  have ha := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (ℝ × ℝ)))).ae he
  refine ⟨G,hj,nonnegative_L1_of_mass_convergence f G hi hj
    (fun n => ae_of_all _ (F.smoothed_nonneg k (L.σ n)))
    (ha.mono fun z hz => (hz.2.2.2 z.2).1) (ha.mono fun z hz => (hz.2.2.2 z.2).2) ?_⟩
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Model.ambient]
  rw [integral_prod _ (hi _),integral_prod _ hj]
  exact integral_congr_ae (he.mono fun _ h => h.2.1.trans (h.2.2.1 n).symm)

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
