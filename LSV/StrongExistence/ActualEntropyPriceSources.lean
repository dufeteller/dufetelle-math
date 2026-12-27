/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ActualEntropySourceRoots
import LSV.StrongExistence.EntropySignedScalarMultiplier

/-! The two signed price corrections in the full conditional source. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

def finiteEntropyCovarianceSource (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (g.sampledField (n+1) g.timeLogX w-S.covarianceMeanField n (w.1,w.2.1))*S.finiteEntropyCalibratedRoot n w

def limitEntropyCovarianceSource (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  (g.timeLogX w-S.limitCovarianceMeanField L (w.1,w.2.1))*S.limitEntropyCalibratedRoot L w

/-- The covariance correction converges with its sign and with the same
conditional tilt used in the calibrated drift. -/
theorem actual_entropy_covariance_source_L2 (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    ∃ (hn : ∀ j, MemLp (S.finiteEntropyCovarianceSource (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyCovarianceSource L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyCovarianceSource (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyCovarianceSource L))) := by
  let f := fun j => g.sampledField (L.index j+1) g.timeLogX
  let m := fun j (w : ℝ × (ℝ × ℝ)) => S.covarianceMeanField (L.index j) (w.1,w.2.1)
  let M := fun w : ℝ × (ℝ × ℝ) => S.limitCovarianceMeanField L (w.1,w.2.1)
  let c := fun j w => f j w-m j w
  let C := fun w => g.timeLogX w-M w
  have hL := (g.smooth_timeLogX hg).continuous
  obtain ⟨B,hB,hfb,hFb,hfa⟩ := g.entropy_sampledField_bounds_tendsto g.timeLogX hL
  obtain ⟨hm,hM,ht,K,hK,hmb,hMb⟩ := S.actual_entropy_covariance_mean_multipliers hg L
  have htm := g.entropy_price_lift_tendstoInMeasure _ _ ht hm
  have hcm (j : ℕ) : AEStronglyMeasurable (c j) μ :=
    ((g.sampledField_measurable (L.index j+1) g.timeLogX hL).aestronglyMeasurable).sub
      ((hm j).comp_quasiMeasurePreserving g.entropy_price_projection_qmp)
  have hcM : AEStronglyMeasurable C μ :=
    hL.aestronglyMeasurable.sub (hM.comp_quasiMeasurePreserving g.entropy_price_projection_qmp)
  have hc : TendstoInMeasure μ c atTop C := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hcm).mpr
    intro s hs
    obtain ⟨r,hr,htm'⟩ := (htm.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨r,hr,?_⟩
    filter_upwards [hfa,htm'] with w hF hM
    exact (hF.comp (L.strict_index.tendsto_atTop.comp (hs.tendsto_atTop.comp hr.tendsto_atTop))).sub hM
  have hcb (j : ℕ) : ∀ᵐ w ∂μ, |c j w| ≤ B+K := by
    filter_upwards [hfb (L.index j),g.entropy_price_projection_qmp.ae (hmb j)] with w hw hm
    exact (abs_sub _ _).trans (add_le_add hw hm)
  have hCb : ∀ᵐ w ∂μ, |C w| ≤ B+K := by
    filter_upwards [hFb,g.entropy_price_projection_qmp.ae hMb] with w hw hm
    exact (abs_sub _ _).trans (add_le_add hw hm)
  obtain ⟨hn,h,hs⟩ := S.actual_entropy_calibrated_root_L2 L hg
  exact ⟨_,_,tendsto_L2_mul_bounded_inMeasure c (fun j => S.finiteEntropyCalibratedRoot (L.index j))
    C (S.limitEntropyCalibratedRoot L) hcm hcM hn h (B+K) hcb hCb hc hs⟩

def finiteEntropyReciprocalSource (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.entropySignedScalarMultiplier n (w.1,w.2.1)*
    (S.finiteEntropyReciprocalRoot n w-Real.sqrt (S.centeredPriceDensity n w))

def limitEntropyReciprocalSource (L : S.StrongDensityLimit) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  g.entropyLimitSignedScalarMultiplier (w.1,w.2.1)*
    (S.limitEntropyReciprocalRoot L w-Real.sqrt (S.limitCenteredPriceDensity L w))

/-- The reciprocal correction converges with its original sign.
The difference of roots represents (sqrt{wp}(w^{-1}-1)) on each cell. -/
theorem actual_entropy_reciprocal_source_L2 (L : S.StrongDensityLimit) (hg : g.SmoothFactorTimeProfile) :
    ∃ (hn : ∀ j, MemLp (S.finiteEntropyReciprocalSource (L.index j)) 2 μ)
      (h : MemLp (S.limitEntropyReciprocalSource L) 2 μ),
      Tendsto (fun j => (hn j).toLp (S.finiteEntropyReciprocalSource (L.index j))) atTop
        (𝓝 (h.toLp (S.limitEntropyReciprocalSource L))) := by
  let c := fun j (w : ℝ × (ℝ × ℝ)) => g.entropySignedScalarMultiplier (L.index j) (w.1,w.2.1)
  let C := fun w : ℝ × (ℝ × ℝ) => g.entropyLimitSignedScalarMultiplier (w.1,w.2.1)
  let u := fun j w => S.finiteEntropyReciprocalRoot (L.index j) w-Real.sqrt (S.centeredPriceDensity (L.index j) w)
  let U := fun w => S.limitEntropyReciprocalRoot L w-Real.sqrt (S.limitCenteredPriceDensity L w)
  obtain ⟨B,_,hb,ht⟩ := g.entropySignedScalarMultiplier_bounds_tendsto
  have hf (j : ℕ) : AEStronglyMeasurable (c j) μ :=
    ((g.entropySignedScalarMultiplier_measurable (L.index j)).comp g.entropy_price_projection_qmp.measurable).aestronglyMeasurable
  have hF : AEStronglyMeasurable C μ :=
    (g.entropyLimitSignedScalarMultiplier_measurable.comp g.entropy_price_projection_qmp.measurable).aestronglyMeasurable
  have hcb (j : ℕ) : ∀ᵐ w ∂μ, |c j w| ≤ B := g.entropy_price_projection_qmp.ae (hb (L.index j))
  have hct : ∀ᵐ w ∂μ, Tendsto (fun j => c j w) atTop (𝓝 (C w)) :=
    g.entropy_price_projection_qmp.ae (ht.mono (fun _ hw => hw.comp L.strict_index.tendsto_atTop))
  have hCb : ∀ᵐ w ∂μ, |C w| ≤ B := by
    filter_upwards [hct,ae_all_iff.mpr hcb] with w hw h
    exact le_of_tendsto' hw.abs h
  obtain ⟨hn,h,hs⟩ := S.actual_entropy_reciprocal_root_L2 L hg
  obtain ⟨⟨hfn,hf₀,hfs⟩,_⟩ := S.actual_entropy_price_roots_L2 hg L
  let hu := fun j => (hn j).sub (hfn j)
  let hU := h.sub hf₀
  have he (j : ℕ) : (hu j).toLp (u j) =
      (hn j).toLp (S.finiteEntropyReciprocalRoot (L.index j))-
        (hfn j).toLp (fun w => Real.sqrt (S.centeredPriceDensity (L.index j) w)) :=
    (hn j).toLp_sub (hfn j)
  have he₀ : hU.toLp U = h.toLp (S.limitEntropyReciprocalRoot L)-
      hf₀.toLp (fun w => Real.sqrt (S.limitCenteredPriceDensity L w)) := h.toLp_sub hf₀
  have hstrong : Tendsto (fun j => (hu j).toLp (u j)) atTop (𝓝 (hU.toLp U)) := by
    simpa only [he,he₀] using hs.sub hfs
  exact ⟨_,_,tendsto_L2_mul_bounded_ae c u C U hf hF hu hU B hcb hCb hct hstrong⟩

end LSV.ClassicalSelectedFiniteDensitySequence
