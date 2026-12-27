/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EntropyPriceFieldLimits
import LSV.Classical.AssociatedPriceSampling

/-! Strong roots in the two price terms of the full Fourier entropy
source. Both use the same selected conditional moment. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

def entropyAveragedPriceRoot (g : ClassicalPeriodicScalarCurve)
    (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (g.associatedAveragedPrice n ((w.1,w.2.1),w.2.2))

def finiteEntropyCalibratedRoot (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  entropyAveragedPriceRoot g n w*Real.sqrt (S.centeredPriceDensity n w)

def limitEntropyCalibratedRoot (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (g.a (w.1,w.2.1))*Real.sqrt (S.limitCenteredPriceDensity L w)

/-- The price root includes the actual averaged price coefficient of the
implicit steps and the calibrated density on the selected subsequence. -/
theorem actual_entropy_calibrated_root_L2 (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    ∃ (hn : ∀ j, MemLp (S.finiteEntropyCalibratedRoot (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyCalibratedRoot L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyCalibratedRoot (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyCalibratedRoot L))) := by
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have he := measurePreserving_prodAssoc (activeTimeMeasure g.T)
    (volume.restrict (Icc 0 g.initial.Lx)) (volume.restrict (Icc 0 g.initial.Ly))
  let C := fun w : ℝ × (ℝ × ℝ) => Real.sqrt (g.a (w.1,w.2.1))
  have hc : Continuous C := (g.smooth_a.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).sqrt
  obtain ⟨B,_,hb,ht⟩ := g.associatedPriceRoot_bounds_tendsto
  have hb' (j : ℕ) : ∀ᵐ w ∂μ, |entropyAveragedPriceRoot g (L.index j) w| ≤ B :=
    (he.symm e).quasiMeasurePreserving.ae (hb (L.index j))
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun j => entropyAveragedPriceRoot g (L.index j) w) atTop (𝓝 (C w)) :=
    (he.symm e).quasiMeasurePreserving.ae (ht.mono (fun _ hw => hw.comp L.strict_index.tendsto_atTop))
  have hC : ∀ᵐ w ∂μ, |C w| ≤ B := by
    filter_upwards [hlim,ae_all_iff.mpr hb'] with w hw hb
    exact le_of_tendsto' hw.abs hb
  have hc' (j : ℕ) : AEStronglyMeasurable (entropyAveragedPriceRoot g (L.index j)) μ := by
    have hm := Real.continuous_sqrt.measurable.comp (g.associatedAveragedPrice_measurable (L.index j))
    exact (hm.comp e.symm.measurable).aestronglyMeasurable
  obtain ⟨⟨hn,h,hs⟩,_⟩ := S.actual_entropy_price_roots_L2 hg L
  exact ⟨_,_,tendsto_L2_mul_bounded_ae (fun j => entropyAveragedPriceRoot g (L.index j))
    (fun j w => Real.sqrt (S.centeredPriceDensity (L.index j) w)) C (fun w => Real.sqrt (S.limitCenteredPriceDensity L w))
    hc' hc.aestronglyMeasurable hn h B hb' hC hlim hs⟩

def finiteEntropyReciprocalRoot (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.sampledField (n+1) (fun z => Real.sqrt ((g.timeV z)⁻¹)) w *
    (Real.sqrt (S.sourceMoment n g.timeV (w.1,w.2.1))*Real.sqrt (S.density n w))

def limitEntropyReciprocalRoot (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt ((g.timeV w)⁻¹)*
    (Real.sqrt (g.limitConditionalMoment L.density (w.1,w.2.1))*Real.sqrt (L.density w))

/-- The reciprocal-tilt density root converges in (L^2). The conditional
moment is the original normalized moment of the same selected weak law. -/
theorem actual_entropy_reciprocal_root_L2 (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    ∃ (hn : ∀ j, MemLp (S.finiteEntropyReciprocalRoot (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyReciprocalRoot L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyReciprocalRoot (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyReciprocalRoot L))) := by
  let m := fun j tx => S.sourceMoment (L.index j) g.timeV tx
  let M := g.limitConditionalMoment L.density
  let cx := fun j => Real.sqrt ∘ m j
  let Cx := Real.sqrt ∘ M
  let c := fun j (w : ℝ × (ℝ × ℝ)) => cx j (w.1,w.2.1)
  let C := fun w : ℝ × (ℝ × ℝ) => Cx (w.1,w.2.1)
  let R := fun j w => Real.sqrt (S.density (L.index j) w)
  let R₀ := fun w => Real.sqrt (L.density w)
  obtain ⟨hmeas,hm,ht,B,_,hb,hB⟩ := S.actual_entropy_variance_moment_multipliers hg L
  have hcx (j : ℕ) : AEStronglyMeasurable (cx j) (activePriceMeasure g.T g.initial.Lx) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hmeas j)
  have hC : AEStronglyMeasurable C μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hm).comp_quasiMeasurePreserving
      g.entropy_price_projection_qmp
  have hc (j : ℕ) : AEStronglyMeasurable (c j) μ :=
    (hcx j).comp_quasiMeasurePreserving g.entropy_price_projection_qmp
  have hcm := g.entropy_price_lift_tendstoInMeasure cx Cx
    (tendstoInMeasure_continuous_real m M Real.sqrt Real.continuous_sqrt ht hmeas) hcx
  have hcb (j : ℕ) : ∀ᵐ w ∂μ, |c j w| ≤ Real.sqrt B := by
    filter_upwards [g.entropy_price_projection_qmp.ae (hb j)] with w hw
    dsimp [c,cx]
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans hw)
  have hCb : ∀ᵐ w ∂μ, |C w| ≤ Real.sqrt B :=
    tendstoInMeasure_abs_bound c C (Real.sqrt B) hcm hcb
  obtain ⟨hn,h,hs⟩ := S.actual_entropy_density_root_L2 L
  let mc := fun j => memLp_top_of_bound (hc j) (Real.sqrt B) (by simpa only [Real.norm_eq_abs] using hcb j)
  let mC := memLp_top_of_bound hC (Real.sqrt B) (by simpa only [Real.norm_eq_abs] using hCb)
  have hz := tendsto_L2_mul_bounded_inMeasure c R C R₀ hc hC hn h (Real.sqrt B) hcb hCb hcm hs
  let W := fun w => Real.sqrt ((g.timeV w)⁻¹)
  have hW : Continuous W := (hg.V.continuous.inv₀ (fun w => ((g.coeff w.1).pV w.2).ne')).sqrt
  obtain ⟨D,_,hdb,hDb,hda⟩ := g.entropy_sampledField_bounds_tendsto W hW
  have hmn (j : ℕ) : AEStronglyMeasurable (g.sampledField (L.index j+1) W) μ :=
    (g.sampledField_measurable (L.index j+1) W hW).aestronglyMeasurable
  exact ⟨_,_,tendsto_L2_mul_bounded_ae (fun j => g.sampledField (L.index j+1) W)
    (fun j w => c j w*R j w) W (fun w => C w*R₀ w) hmn hW.aestronglyMeasurable
    (fun j => (mc j).mul (r := 2) (hn j)) (mC.mul (r := 2) h) D (fun _ => hdb _) hDb
    (hda.mono (fun _ hw => hw.comp L.strict_index.tendsto_atTop)) hz⟩

end LSV.ClassicalSelectedFiniteDensitySequence
