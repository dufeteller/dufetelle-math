/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeInitialBalance
import LSV.StrongExistence.CalibratedEntropyFields

/-! The Fisher and scalar marginal assumptions yield all flux and
weighted entropy integrability used in the comparison. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

set_option maxHeartbeats 1000000 in
/-- The spatial derivatives of the weak calibrated fluxes and
integrability of the fields in (15.34) and (15.35), under the original
Fisher and density conditions. -/
theorem weak_relative_entropy_controls (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let M := p₁.varianceMoment V q
    let mLog := p₁.varianceMomentLogDerivative V Vx q qx
    let S := fun tx => qx tx/q tx
    let n := p₁.tiltedVarianceLogDerivative V Vx
    let μ := activeRectMeasure T Lx Ly
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.priceFlux d M)
      (p₁.priceFluxDerivative d M mLog) (1,0) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.mixedFlux d M) (p₁.mixedFluxDerivative d M) (0,1) ∧
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.factorFlux d) (p₁.factorFluxDerivative d) (0,1) ∧
    Integrable (p₁.driftFlux d) μ ∧ (∀ j, Integrable (p₁.forwardFluxes d M j) μ) ∧
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) ∧
    MemLp (PeriodicFisherDensity.entropyVolatility d M) ∞ μ ∧
    MemLp (p₁.entropyPriceField d M S mLog n) 2 μ ∧
    MemLp (p₁.entropyFactorField d) 2 μ ∧
    MemLp (p₁.entropyPriceSource d M S n) 2 μ ∧
    MemLp (p₁.entropyFactorSource d) 2 μ ∧
    Integrable (p₂.weakRelativeCurrentWork p₁ M S mLog n) μ := by
  intro V Vx q qx M mLog S n μ
  let U := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ U :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have qpos (tx : ℝ × ℝ) (hw : tx ∈ U) : 0 < q tx := p₂.price_pos hy tx.1 hw.1 tx.2
  have cq : ContinuousOn q U := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p₂.continuous_density
  have cqx : ContinuousOn qx U :=
    (continuousOn_marginal_cylinder hT.le hx.le hy.le _ hj.partialX).congr
      (fun tx ht => (marginal_derivative_of_contDiff_one Ly _
        ((p₂.spatial_regular tx.1 ht.1).of_le (by norm_num)) tx.2).deriv)
  obtain ⟨cqxμ,caqμ,hQx,hAQ⟩ := p₂.periodic_price_weak_derivatives hT hx hy perX hd hj
  obtain ⟨hP,hC,hH,hD,hW,hMpos,bσ,iA,iB,iF,iZ,_,_,_,_⟩ :=
    p₁.calibrated_entropy_fields d q qx hT hx hy perX perY hd hv₀ hv hq cq cqx qpos cqxμ hQx
  have hQpos : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx := ht.mono qpos
  have hCancel := p₁.entropyScalarCorrection_zero d q qx mLog n hx hy (fun _ => rfl)
    hMpos hQpos hq cqxμ hQx caqμ hAQ hP hC
  have iWork := (p₂.weakRelativeCurrentWork_integral p₁ hT hx.le hy perX perY hd hj M mLog n
    (fun _ => 1) continuous_const hMpos bσ iA iB iF iZ hCancel).1
  refine ⟨hP,hC,hH,hD,hW,hMpos,bσ,iA,iB,iF,iZ,?_⟩
  simpa only [one_mul] using iWork

end LSV.ClassicalCalibratedPeriodicSolution
