/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalPeriodicTemporalDerivative
import LSV.StrongExistence.WeakRelativeEntropyControls
import LSV.StrongExistence.WeakRelativeEntropyRate
import LSV.StrongExistence.WeakRelativeScalarPrice

/-! Initial relative entropy comparison for a weak entropy-admissible
solution and a positive classical solution. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- The entropy part of Definition 15.11. The density and Fisher part
is represented by the underlying periodic Fisher density. -/
def PeriodicFisherDensity.HasConditionalEntropyBoundAt {T Lx Ly : ℝ}
    (p : PeriodicFisherDensity T Lx Ly) (d : ℝ → PeriodicLSVCoefficients)
    (q qx : ℝ × ℝ → ℝ) (q₀ : ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) : Prop :=
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
  let M := p.varianceMoment V q
  let mLog := p.varianceMomentLogDerivative V Vx q qx
  let S := fun tx => qx tx/q tx
  let n := p.tiltedVarianceLogDerivative V Vx
  let A := p.entropyPriceField d M S mLog n
  let B := p.entropyFactorField d
  let F := p.entropyPriceSource d M S n
  let Z := p.entropyFactorSource d
  let μ := activeRectMeasure T Lx Ly
  let ν := rectangleMeasure Lx Ly
  let E := fun t => ∫ z, p.density (t,z)*Real.log (p.density (t,z)/q (t,z.1)) ∂ν
  let E₀ := ∫ z, p₀ z*Real.log (p₀ z/q₀ z.1) ∂ν
  Integrable (fun z => p₀ z*Real.log (p₀ z/q₀ z.1)) ν ∧
  MemLp E ∞ (activeTimeMeasure T) ∧
  ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Iio T → (∀ t ∈ Icc 0 T, 0 ≤ β t) →
    -(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-E₀*β 0+
      (∫ w, β w.1*((A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2) ∂μ)/2 ≤
        ∫ w, β w.1*(A w*F w+B w*Z w) ∂μ

/-- The entropy inequality written with the derivative of a classical
price representative and its initial value. -/
abbrev PeriodicFisherDensity.HasConditionalEntropyBound {T Lx Ly : ℝ}
    (p : PeriodicFisherDensity T Lx Ly) (d : ℝ → PeriodicLSVCoefficients)
    (q : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ → ℝ) : Prop :=
  p.HasConditionalEntropyBoundAt d q (fun tx => deriv (fun x => q (tx.1,x)) tx.2)
    (fun x => q (0,x)) p₀

/-- All the entropy terms, including the initial term, depend only on
the almost-everywhere representatives of the price data. -/
theorem PeriodicFisherDensity.HasConditionalEntropyBoundAt.congr_marginal
    {T Lx Ly : ℝ} {p : PeriodicFisherDensity T Lx Ly} {d : ℝ → PeriodicLSVCoefficients}
    {q Q qx Qx : ℝ × ℝ → ℝ} {q₀ Q₀ : ℝ → ℝ} {p₀ : ℝ × ℝ → ℝ}
    (hq : q =ᵐ[activePriceMeasure T Lx] Q) (hx : qx =ᵐ[activePriceMeasure T Lx] Qx)
    (h₀ : q₀ =ᵐ[volume.restrict (Icc 0 Lx)] Q₀)
    (h : p.HasConditionalEntropyBoundAt d q qx q₀ p₀) :
    p.HasConditionalEntropyBoundAt d Q Qx Q₀ p₀ := by
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
  let Sq := fun tx => qx tx/q tx
  let SQ := fun tx => Qx tx/Q tx
  let n := p.tiltedVarianceLogDerivative V Vx
  let Aq := p.entropyPriceField d (p.varianceMoment V q) Sq (p.varianceMomentLogDerivative V Vx q qx) n
  let AQ := p.entropyPriceField d (p.varianceMoment V Q) SQ (p.varianceMomentLogDerivative V Vx Q Qx) n
  let Fq := p.entropyPriceSource d (p.varianceMoment V q) Sq n
  let FQ := p.entropyPriceSource d (p.varianceMoment V Q) SQ n
  let ν := rectangleMeasure Lx Ly
  let E := fun t => ∫ z, p.density (t,z)*Real.log (p.density (t,z)/q (t,z.1)) ∂ν
  let E' := fun t => ∫ z, p.density (t,z)*Real.log (p.density (t,z)/Q (t,z.1)) ∂ν
  let E₀ := fun z : ℝ × ℝ => p₀ z*Real.log (p₀ z/q₀ z.1)
  let E₀' := fun z : ℝ × ℝ => p₀ z*Real.log (p₀ z/Q₀ z.1)
  have he₀ : E₀ =ᵐ[ν] E₀' := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀] with z hz
    exact congrArg (fun x => p₀ z*Real.log (p₀ z/x)) hz
  have hE : E =ᵐ[activeTimeMeasure T] E' := by
    filter_upwards [Measure.ae_ae_of_ae_prod hq] with t ht
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz
    exact congrArg (fun x => p.density (t,z)*Real.log (p.density (t,z)/x)) hz
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have hL : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly,
      q (w.1,w.2.1)=Q (w.1,w.2.1) ∧ qx (w.1,w.2.1)=Qx (w.1,w.2.1) :=
    e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (hq.and hx))
  have hAF : ∀ᵐ w ∂activeRectMeasure T Lx Ly, Aq w=AQ w ∧ Fq w=FQ w := by
    filter_upwards [hL] with w hw
    have hh : Sq (w.1,w.2.1)=SQ (w.1,w.2.1) := by unfold Sq SQ; rw [hw.1,hw.2]
    have hM : p.varianceMoment V q (w.1,w.2.1)=p.varianceMoment V Q (w.1,w.2.1) := by
      unfold PeriodicFisherDensity.varianceMoment
      rw [hw.1]
    have hML : p.varianceMomentLogDerivative V Vx q qx (w.1,w.2.1)=
        p.varianceMomentLogDerivative V Vx Q Qx (w.1,w.2.1) := by
      unfold PeriodicFisherDensity.varianceMomentLogDerivative PeriodicFisherDensity.varianceMomentDerivative
      rw [hM,hw.1,hw.2]
    constructor
    · unfold Aq AQ PeriodicFisherDensity.entropyPriceField PeriodicFisherDensity.entropyVolatility
      simp only [hM,hML,hh]
    · unfold Fq FQ PeriodicFisherDensity.entropyPriceSource PeriodicFisherDensity.entropyVolatility
      simp only [hM]
      unfold PeriodicFisherDensity.entropyScalar
      rw [hh]
  obtain ⟨iE,ib,hi⟩ := h
  refine ⟨iE.congr he₀,MemLp.ae_eq hE ib,?_⟩
  intro β hs hp
  have hz := hi β hs hp
  have hQ : (∫ w, β w.1*((Aq w)^2+2*(d w.1).rho w.2*Aq w*p.entropyFactorField d w+
      (p.entropyFactorField d w)^2) ∂activeRectMeasure T Lx Ly) =
    (∫ w, β w.1*((AQ w)^2+2*(d w.1).rho w.2*AQ w*p.entropyFactorField d w+
      (p.entropyFactorField d w)^2) ∂activeRectMeasure T Lx Ly) :=
    integral_congr_ae (hAF.mono (fun w hw => congrArg (fun x => β w.1*(x^2+
      2*(d w.1).rho w.2*x*p.entropyFactorField d w+(p.entropyFactorField d w)^2)) hw.1))
  have hF : (∫ w, β w.1*(Aq w*Fq w+p.entropyFactorField d w*p.entropyFactorSource d w)
      ∂activeRectMeasure T Lx Ly) =
    (∫ w, β w.1*(AQ w*FQ w+p.entropyFactorField d w*p.entropyFactorSource d w)
        ∂activeRectMeasure T Lx Ly) := by
    apply integral_congr_ae
    filter_upwards [hAF] with w hw
    change β w.1*(Aq w*Fq w+_)=β w.1*(AQ w*FQ w+_)
    rw [hw.1,hw.2]
  have htime := integral_congr_ae (hE.mono (fun t ht =>
    congrArg (deriv (β : ℝ → ℝ) t*·) ht))
  change -(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-
    (∫ z, E₀ z ∂ν)*β 0+
      (∫ w, β w.1*((Aq w)^2+2*(d w.1).rho w.2*Aq w*p.entropyFactorField d w+
        (p.entropyFactorField d w)^2) ∂activeRectMeasure T Lx Ly)/2 ≤
      ∫ w, β w.1*(Aq w*Fq w+p.entropyFactorField d w*p.entropyFactorSource d w)
        ∂activeRectMeasure T Lx Ly at hz
  rw [htime,integral_congr_ae he₀,hQ,hF] at hz
  exact hz

/-- The entropy test depends on a classical price representative on the
closed time interval. -/
theorem PeriodicFisherDensity.HasConditionalEntropyBound.congr_scalar
    {T Lx Ly : ℝ} {p : PeriodicFisherDensity T Lx Ly} {d : ℝ → PeriodicLSVCoefficients}
    {q Q : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hEq : ∀ t ∈ Icc 0 T, ∀ x, q (t,x)=Q (t,x))
    (h : p.HasConditionalEntropyBound d q p₀) :
    p.HasConditionalEntropyBound d Q p₀ := by
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  exact PeriodicFisherDensity.HasConditionalEntropyBoundAt.congr_marginal
    (ht.mono (fun tx hw => hEq tx.1 hw tx.2))
    (ht.mono (fun tx hw => congrFun (congrArg deriv (funext (hEq tx.1 hw))) tx.2))
    (ae_of_all _ (hEq 0 ⟨le_rfl,hT⟩)) h

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The quantitative part of Proposition 15.13 once the scalar
uniqueness identifies the common marginal. The flux and source
controls are derived from the Fisher and density assumptions. -/
theorem proposition1513_relative_entropy_same_marginal (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ᵐ tx ∂activePriceMeasure T Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (p₀ : ℝ × ℝ → ℝ) (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hAd : p₁.HasConditionalEntropyBound d p₂.price p₀)
    (hw : TestsPeriodicForward T Lx Ly p₁.density p₀
      (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) p₂.price))) :
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂rectangleMeasure Lx Ly
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂activeTimeMeasure T,
      R t ≤ R₀*Real.exp (C*(∫ s in 0..t, (p₂.relativeComparisonBound s)^2)) := by
  let P := p₂.withPeriodicTemporalDerivative hT hx.le hy perX perY hd hj
  have hjP : ContinuousSpatialJet P.density T Lx Ly := hj
  have hp := p₂.periodicTemporalDerivative_regular hT hx.le hy perX perY hd hj
  obtain ⟨hP,hC,hH,hD,hW,hM,bσ,iA,iB,iF,iZ,iWork⟩ :=
    P.weak_relative_entropy_controls p₁ hT hx hy perX perY hd hjP hv₀ hv hq
  have iE := (P.weak_relative_entropy_integrable p₁ hT.le hx.le hy).1
  obtain ⟨iE₀,_,hEnt⟩ := hAd
  refine P.weak_relative_entropy_bound_of_current_initial_balance p₁ hT hx hy perX perY hd hjP
    ha₀ hv₀ hρstar ha hv hρ hq p₀ iWork ?_
  intro β hs hβ
  exact P.weak_relative_entropy_initial_current_balance p₁ hT hx hy perX perY hd hjP hp
    p₀ hp₀ hq β hs hw hW hP hC hH hD hM bσ iA iB iF iZ iE iE₀
    (hEnt β hs (fun t _ => hβ t))

/-- The relative entropy estimate (15.37) of Proposition 15.13 with
agreement only of the initial price marginals. Scalar uniqueness
supplies the common price curve used in the proof. -/
theorem proposition1513_relative_entropy (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (Q : ClassicalScalarPriceCurve d T Lx)
    (h₀ : (fun x => Q.density (0,x)) =ᵐ[volume.restrict (Icc 0 Lx)] (fun x => p₂.price (0,x)))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=Q.density tx)
    (p₀ : ℝ × ℝ → ℝ) (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hAd : p₁.HasConditionalEntropyBound d Q.density p₀)
    (hw : TestsPeriodicForward T Lx Ly p₁.density p₀
      (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) Q.density))) :
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂rectangleMeasure Lx Ly
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂activeTimeMeasure T,
      R t ≤ R₀*Real.exp (C*(∫ s in 0..t, (p₂.relativeComparisonBound s)^2)) := by
  have he := p₂.price_eq_scalar_curve Q hT hx hy perX perY hd ha₀ (fun tx ht => (ha tx ht).1) h₀
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx ∈ Icc 0 T ×ˢ Icc 0 Lx :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hq' := (hq.and ht).mono (fun tx hw => hw.1.trans (he tx.1 hw.2.1 tx.2))
  have hM : p₁.varianceMoment (fun w => (d w.1).V w.2) Q.density =ᵐ[activePriceMeasure T Lx]
      p₁.varianceMoment (fun w => (d w.1).V w.2) p₂.price := by
    refine ht.mono ?_
    intro tx ht
    change p₁.varianceMoment _ Q.density tx=p₁.varianceMoment _ p₂.price tx
    unfold PeriodicFisherDensity.varianceMoment
    rw [he tx.1 ht.1 tx.2]
  exact p₂.proposition1513_relative_entropy_same_marginal p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ hρstar (ht.mono ha) hv hρ hq' p₀ hp₀
    (hAd.congr_scalar hT.le he) (hw.congr_calibrated_moment p₁ d p₀ hM)

end ClassicalCalibratedPeriodicSolution
end LSV
