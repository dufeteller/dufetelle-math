/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropySignedLimit
import LSV.StrongExistence.ActualEntropyCoefficientSampling
import LSV.StrongExistence.EntropyQuadraticWeakLimit

/-! Lower semicontinuity of the full conditional entropy production for
the actual Fourier subsequence, with the original selected density. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence.DissipationRepresentative

variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- Keeping the complete mixed quadratic form and every nonnegative time
test, the limiting production is no larger than the lower limit of the
actual productions. -/
theorem actual_entropy_quadratic_liminf (hg : g.SmoothFactorTimeProfile)
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (β : scalarCompactTests) (hβ : ∀ t ∈ Icc 0 g.T, 0 ≤ β t) :
    let Q := fun a b ρ w => β w.1*(a w^2+2*ρ w*a w*b w+b w^2)
    Integrable (Q r.fullEntropyPriceField r.fullEntropyFactorField g.timeRho) μ ∧
      (∀ j, Integrable (Q (S.finiteEntropyPriceField (L.index j)) (S.finiteEntropyFactorField (L.index j))
        (g.sampledField (L.index j+1) g.timeRho)) μ) ∧
      ∀ ε > 0, ∀ᶠ j in (l : Filter ℕ),
        (∫ w, Q r.fullEntropyPriceField r.fullEntropyFactorField g.timeRho w ∂μ)-ε ≤
          ∫ w, Q (S.finiteEntropyPriceField (L.index j)) (S.finiteEntropyFactorField (L.index j))
            (g.sampledField (L.index j+1) g.timeRho) w ∂μ := by
  intro Q
  let ξ := fun w : ℝ × (ℝ × ℝ) => β w.1
  let ρn := fun j => g.sampledField (L.index j+1) g.timeRho
  have hrn (j : ℕ) : AEStronglyMeasurable (ρn j) μ :=
    (g.sampledField_measurable (L.index j+1) g.timeRho hg.rho.continuous).aestronglyMeasurable
  have hr : ∀ᵐ w ∂μ, |g.timeRho w| ≤ 1 :=
    (active_rect_ae_cylinder g.T g.initial.Lx g.initial.Ly).mono (fun w h =>
      (g.correlation w.1 h.1 w.2).trans g.rhoStar_lt_one.le)
  have hnr (j : ℕ) : ∀ᵐ w ∂μ, |ρn j w| ≤ 1 :=
    (g.entropy_sampled_correlation_bound (L.index j)).mono (fun _ hw => hw.trans g.rhoStar_lt_one.le)
  obtain ⟨_,_,_,_,ht0⟩ := g.entropy_sampledField_bounds_tendsto g.timeRho hg.rho.continuous
  have ht := ht0.mono (fun _ hw => hw.comp L.strict_index.tendsto_atTop)
  obtain ⟨C,_,hb⟩ := temporal_weight_active_bound g.T g.initial.Lx g.initial.Ly β
  have hξ : AEStronglyMeasurable ξ μ := (β.property.1.continuous.comp continuous_fst).aestronglyMeasurable
  have hξb : ∀ᵐ w ∂μ, ξ w ∈ Icc 0 C := by
    filter_upwards [hb,active_rect_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw ht
    exact ⟨hβ _ ht.1,(le_abs_self _).trans hw⟩
  obtain ⟨U,V,hU,hV,hp⟩ := r.actual_entropy_signed_weak_limit hg l hl
  obtain ⟨B,_,hB⟩ := S.finiteEntropyFields_uniform_L2 hg
  have hbu := Eventually.of_forall (f := (l : Filter ℕ)) (fun j => (hB (L.index j)).1)
  have hbv := Eventually.of_forall (f := (l : Filter ℕ)) (fun j => (hB (L.index j)).2)
  have hq := full_entropy_quadratic_weak_liminf hl
    (fun j => S.finiteEntropyPriceField (L.index j)) (fun j => S.finiteEntropyFactorField (L.index j))
    ρn U V g.timeRho ξ (fun j => S.finiteEntropyPriceField_memLp (L.index j))
    (fun j => S.finiteEntropyFactorField_memLp (L.index j))
    (Lp.memLp U) (Lp.memLp V) B hbu hbv
    (by simpa only [Lp.toLp_coeFn] using hU) (by simpa only [Lp.toLp_coeFn] using hV)
    hrn hg.rho.continuous.aestronglyMeasurable hnr hr ht hξ C hξb
  have hm := entropy_projected_quadratic_le r.fullEntropyPriceField r.fullEntropyFactorField
    U V g.timeRho ξ _ hr (hξb.mono (fun _ hw => hw.1)) hp
  have hn : ∀ᵐ w ∂μ, 0 ≤ Q r.fullEntropyPriceField r.fullEntropyFactorField g.timeRho w := by
    filter_upwards [hr,hξb] with w hw hx
    apply mul_nonneg hx.1
    have hc := correlation_coercivity_uniform (g.timeRho w) 1
      (r.fullEntropyPriceField w) (r.fullEntropyFactorField w) hw
    simpa only [sub_self,zero_mul] using hc
  have ha := r.full_entropy_signed_fields hg
  have hM : AEStronglyMeasurable (Q r.fullEntropyPriceField r.fullEntropyFactorField g.timeRho) μ := by
    have hX := ha.1.aestronglyMeasurable
    have hY := ha.2.1.aestronglyMeasurable
    have hR : AEStronglyMeasurable g.timeRho μ := hg.rho.continuous.aestronglyMeasurable
    exact hξ.mul (((hX.pow 2).add (((aestronglyMeasurable_const.mul hR).mul hX).mul hY)).add (hY.pow 2))
  have hi : Integrable (Q r.fullEntropyPriceField r.fullEntropyFactorField g.timeRho) μ :=
    hq.1.mono' hM ((hn.and hm).mono (fun w h => (Real.norm_of_nonneg h.1).le.trans h.2))
  have hle := integral_mono_ae hi hq.1 hm
  refine ⟨hi,hq.2.1,fun ε he => ?_⟩
  filter_upwards [hq.2.2 ε he] with j hj
  exact (sub_le_sub_right hle ε).trans hj

end LSV.ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
