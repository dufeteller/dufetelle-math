/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Shift
import LSV.Interval.CompactSections
import LSV.Interval.ScalarDensity
import LSV.ContinuousDensityProbability

/-!
# Integration by parts in price with a Lipschitz target

We choose the Borel derivative by taking difference quotients. Only the
weak score identity of the price density is used at the selected date.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (testDx testDx_spec PriceBound)
open scoped ContDiff
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open scoped Topology

def Data.ax (d : Data) (z : ℝ × ℝ) :=
  limUnder atTop (fun n : ℕ => (n:ℝ)⁻¹⁻¹ * (d.a (z.1,z.2+(n:ℝ)⁻¹) - d.a z))

theorem Data.measurable_ax (d : Data) : Measurable d.ax := by
  let f (n : ℕ) (z : ℝ × ℝ) := ((n:ℝ)⁻¹)⁻¹ * (d.a (z.1,z.2+(n:ℝ)⁻¹) - d.a z)
  have he (n : ℕ) : Measurable (f n) := by
    have := d.ma
    unfold f
    fun_prop
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (he n).stronglyMeasurable).measurable

theorem Target.sections (H : Target d) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    SectionDerivative univ (fun x => d.a (t,x)) (fun x => d.ax (t,x)) ∧
    ∀ᵐ x ∂volume, |d.ax (t,x)| ≤ H.K := by
  have hk : 0 ≤ H.K := by
    have hh := (abs_nonneg _).trans (H.lip _ ht 1 0)
    simpa using hh
  let f (x : ℝ) := d.a (t,x)
  have hl : LipschitzWith ⟨H.K,hk⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact H.lip _ ht x y
  have ha : ∀ᵐ x ∂volume, HasDerivAt f (d.ax (t,x)) x ∧ |d.ax (t,x)| ≤ H.K := by
    filter_upwards [hl.ae_differentiableAt_real] with x hx
    have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (by positivity : 0 < (n:ℝ)⁻¹).ne'
    have he : d.ax (t,x) = deriv f x :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp hx.hasDerivAt).comp hn).limUnder_eq
    rw [he]
    exact ⟨hx.hasDerivAt,norm_deriv_le_of_lipschitz hl⟩
  refine ⟨⟨f,EventuallyEq.rfl,fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    ?_⟩,ha.mono fun _ h => h.2⟩
  rw [Measure.restrict_univ]
  exact ha.mono fun _ h => h.1

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}

def correction (D : Directions d) (x S : ℝ) :=
  (d.ax (A.t,x) + d.a (A.t,x)*S) * A.shift φ v x + d.a (A.t,x) * A.shiftRate φ v D x

include hφ hL in
theorem price_parts {Q : ℝ → ProbabilityMeasure ℝ} (q : Interval.PriceDensity d.T Q)
    (H : Target d) (h : B.PriceTime A.t) {S : ℝ → ℝ}
    (hq : SectionDerivative univ (fun x => q.q (A.t,x)) (fun x => q.q (A.t,x) * S x)) :
    let r := fun x => A.correction φ v D x (S x)
    Integrable r (Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Q A.t : Measure ℝ)) = 0 := by
  let r := fun x => A.correction φ v D x (S x)
  have ha := (H.sections (Ioc_subset_Icc_self A.ht)).1
  have hd : SectionDerivative univ
      (fun x => q.q (A.t,x) * d.a (A.t,x) * A.shift φ v x)
      (fun x => q.q (A.t,x) * r x) := by
    refine ((hq.mul ha).mul (A.shift_section φ hφ v hL h)).replace EventuallyEq.rfl
      (ae_of_all _ fun x => ?_)
    dsimp only [r,correction]
    ring
  obtain ⟨hi,he⟩ := hd.compact_integral ((A.shift_compact φ v).mul_left
    (f := fun x => q.q (A.t,x) * d.a (A.t,x)))
  have hm := (q.continuous _ A.ht).measurable.aemeasurable (μ := volume)
  have hn (x : ℝ) := (q.positive _ A.ht x).le
  change Integrable r (Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Q A.t : Measure ℝ)) = 0
  rw [← q.law A.t A.ht,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_ofReal _ _ hm (ae_of_all _ hn)]
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using And.intro hi he

end Stage
end
end LSV.Calibration.V5
