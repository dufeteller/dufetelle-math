/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCurrentJets
import LSV.StrongExistence.WeakConditionalLogTest
import LSV.StrongExistence.WeakCalibratedMarginalCurrents

/-! The exact logarithmic weak test in current form, with its initial
trace and the two currents of the original calibrated weak law. -/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace LSV

/-- The conditional entropy minus the logarithmic classical pairing
is the relative entropy, including for a boundary density with zeros. -/
theorem conditional_entropy_sub_log_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p P q : X → ℝ) (hP : ∀ᵐ z ∂μ, 0 < P z) (hq : ∀ᵐ z ∂μ, 0 < q z)
    (iE : Integrable (fun z => p z*Real.log (p z/q z)) μ)
    (iF : Integrable (fun z => p z*Real.log (P z/q z)) μ) :
    Integrable (fun z => p z*Real.log (p z/P z)) μ ∧
    (∫ z, p z*Real.log (p z/P z) ∂μ) =
      (∫ z, p z*Real.log (p z/q z) ∂μ)-(∫ z, p z*Real.log (P z/q z) ∂μ) := by
  have he : (fun z => p z*Real.log (p z/P z)) =ᵐ[μ]
      (fun z => p z*Real.log (p z/q z)-p z*Real.log (P z/q z)) := by
    filter_upwards [hP,hq] with z hP hq
    by_cases hz : p z=0
    · simp [hz]
    rw [Real.log_div hz hP.ne',Real.log_div hz hq.ne',Real.log_div hP.ne' hq.ne']
    ring
  exact ⟨(iE.sub iF).congr he.symm,(integral_congr_ae he).trans (integral_sub iE iF)⟩

end LSV

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- Testing with the logarithm of the classical conditional density
expresses the weak generator by its first-order calibrated currents. -/
theorem weak_conditionalLog_current_test (hT : 0 ≤ T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hD : ∀ t ∈ Icc 0 T, Continuous (fun z => p₂.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => p₂.temporalDerivative (t,z)) Lx Ly)
    (p₁ : PeriodicFisherDensity T Lx Ly) (p₀ : ℝ × ℝ → ℝ) (M mLog : ℝ × ℝ → ℝ)
    (hw : TestsPeriodicForward T Lx Ly p₁.density p₀ (p₁.forwardFluxes d M))
    (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hW : ∀ j, Integrable (p₁.forwardFluxes d M j) (activeRectMeasure T Lx Ly))
    (hP : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.priceFlux d M)
      (p₁.priceFluxDerivative d M mLog) (1,0))
    (hC : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.mixedFlux d M)
      (p₁.mixedFluxDerivative d M) (0,1))
    (hH : HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.factorFlux d)
      (p₁.factorFluxDerivative d) (0,1))
    (hB : Integrable (p₁.driftFlux d) (activeRectMeasure T Lx Ly))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (β : scalarCompactTests) (hβT : β T=0) :
    let F := p₂.conditionalLog
    let Fx := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => F (w.1,z)) w.2
    let Fy := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => F (w.1,z)) w.2
    let μ := activeRectMeasure T Lx Ly
    (∫ w, deriv (β : ℝ → ℝ) w.1*(p₁.density w*F w) ∂μ) +
      β 0*(∫ z, p₀ z*F (0,z) ∂rectangleMeasure Lx Ly) +
      (∫ w, β w.1*((p₁.density w/p₂.density w)*p₂.temporalDerivative w) ∂μ) =
      ∫ w, β w.1*Fx w*p₁.priceCurrent d M mLog w+β w.1*Fy w*p₁.factorCurrent d w ∂μ := by
  intro F Fx Fy μ
  have hp := p₁.density_L2.integrable (by norm_num)
  have hc := p₂.continuousOn_conditionalLog hT hx.le hy
  have cβ : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have cβ' : Continuous (deriv (β : ℝ → ℝ)) := β.property.1.continuous_deriv (by simp)
  have hi : Integrable (fun w => deriv (β : ℝ → ℝ) w.1*(p₁.density w*F w)) μ := by
    have hh := integrable_cylinder_continuousOn_mul ((cβ'.comp continuous_fst).continuousOn.mul hc) hp
    convert hh using 1
    funext w
    simp only [Pi.mul_apply,Function.comp_apply,F]
    ring
  have ci : ContinuousOn (fun w => p₂.temporalDerivative w/p₂.density w)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    p₂.continuous_temporalDerivative.div p₂.continuous_density
      (fun w hw' => (p₂.positive w.1 hw'.1 w.2).ne')
  have ii : Integrable (fun w => β w.1*((p₁.density w/p₂.density w)*p₂.temporalDerivative w)) μ := by
    have hh := integrable_cylinder_continuousOn_mul ((cβ.comp continuous_fst).continuousOn.mul ci) hp
    convert hh using 1
    funext w
    simp only [Pi.mul_apply,Function.comp_apply]
    ring
  have h := p₂.weak_conditionalLog_test_common_price hT hx hy hj hD hw hp hp₀ hW
    (Measure.ae_ae_of_ae_prod hq) β hβT
  have hcur := periodic_calibrated_current_pairing hx hy _ _ _ _ _ _ _ F (β : ℝ → ℝ) cβ
    hP hC hH hB (fun t ht => (p₂.conditionalLog_regular hy t ht).1)
    (fun t ht => (p₂.conditionalLog_regular hy t ht).2)
    (p₂.continuousOn_conditionalLog_jets hT hx.le hy hj)
  have hi₀ : (∫ z, (β 0*F (0,z))*p₀ z ∂rectangleMeasure Lx Ly) =
      β 0*(∫ z, p₀ z*F (0,z) ∂rectangleMeasure Lx Ly) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by ring)
  have his : (∫ w, (deriv (β : ℝ → ℝ) w.1*F w+
        β w.1*(p₂.temporalDerivative w/p₂.density w))*p₁.density w ∂μ) =
      (∫ w, deriv (β : ℝ → ℝ) w.1*(p₁.density w*F w) ∂μ)+
      (∫ w, β w.1*((p₁.density w/p₂.density w)*p₂.temporalDerivative w) ∂μ) := by
    rw [← integral_add hi ii]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by ring)
  unfold periodicForwardPairing PeriodicFisherDensity.forwardFluxes at h
  change _ = -(∫ w, β w.1*Fx w*p₁.priceCurrent d M mLog w+
    β w.1*Fy w*p₁.factorCurrent d w ∂μ) at hcur
  rw [his,hcur,hi₀] at h
  linarith only [h]

/-- Pair the comparator's time derivative against the weak quotient.
The two relative scores on the right are weighted by the square root
of the original weak density. -/
theorem weak_relative_classical_time_pairing (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (p₁ : PeriodicFisherDensity T Lx Ly) (β : ℝ → ℝ)
    (cβ : Continuous β) (hd : SmoothPeriodicCoefficientFamily d T)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly) :
    let J := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalXCurrent (fun z => p₂.density (w.1,z)) w.2
    let K := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalYCurrent (fun z => p₂.density (w.1,z)) w.2
    let P := p₂.density
    let Px := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => P (w.1,z)) w.2
    let Py := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => P (w.1,z)) w.2
    let H := fun w => 2*p₁.rootPriceDerivative w-p₁.root w*(Px w/P w)
    let G := fun w => 2*p₁.rootFactorDerivative w-p₁.root w*(Py w/P w)
    let μ := activeRectMeasure T Lx Ly
    (∫ w, β w.1*((p₁.density w/P w)*p₂.temporalDerivative w) ∂μ) =
      -(∫ w, β w.1*(p₁.root w*(H w*(J w/P w)+G w*(K w/P w))) ∂μ) := by
  intro J K P Px Py H G μ
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let Jx := fun w : ℝ × (ℝ × ℝ) => partialX (fun z => J (w.1,z)) w.2
  let Ky := fun w : ℝ × (ℝ × ℝ) => partialY (fun z => K (w.1,z)) w.2
  obtain ⟨cJ,cJx⟩ := p₂.continuousOn_classical_price_current hT hx.le hy perX perY hd hj
  obtain ⟨cK,cKy⟩ := p₂.continuousOn_classical_factor_current hT hd hj
  change ContinuousOn J S at cJ
  change ContinuousOn Jx S at cJx
  change ContinuousOn K S at cK
  change ContinuousOn Ky S at cKy
  have hp := p₂.continuous_density
  have hp₀ : ∀ w ∈ S, P w ≠ 0 := fun w hw => (p₂.positive w.1 hw.1 w.2).ne'
  let A := fun w : ℝ × (ℝ × ℝ) => β w.1*(p₁.density w/P w)*Jx w
  let B := fun w : ℝ × (ℝ × ℝ) => β w.1*(p₁.density w/P w)*Ky w
  let DX := fun w : ℝ × (ℝ × ℝ) => β w.1*((p₁.priceDerivative w*P w-p₁.density w*Px w)/(P w)^2)*J w
  let DY := fun w : ℝ × (ℝ × ℝ) => β w.1*((p₁.factorDerivative w*P w-p₁.density w*Py w)/(P w)^2)*K w
  have ht := (cβ.comp continuous_fst).continuousOn (s := S)
  have ic (F : ℝ × (ℝ × ℝ) → ℝ) (cF : ContinuousOn F S) (u : ℝ × (ℝ × ℝ) → ℝ)
      (iu : Integrable u μ) : Integrable (fun w => F w*u w) μ := integrable_cylinder_continuousOn_mul cF iu
  obtain ⟨hpx,hpy,_⟩ := p₁.density_gradients hx hy
  have iA : Integrable A μ := by
    convert ic _ ((ht.mul cJx).div hp hp₀) _ hpx.1 using 1
    funext w
    simp only [A,Pi.mul_apply,Pi.div_apply,Function.comp_apply]
    ring
  have iB : Integrable B μ := by
    convert ic _ ((ht.mul cKy).div hp hp₀) _ hpx.1 using 1
    funext w
    simp only [B,Pi.mul_apply,Pi.div_apply,Function.comp_apply]
    ring
  have iD (Z Pz D : ℝ × (ℝ × ℝ) → ℝ) (cZ : ContinuousOn Z S) (cPz : ContinuousOn Pz S)
      (hD : Integrable D μ) :
      Integrable (fun w => β w.1*((D w*P w-p₁.density w*Pz w)/(P w)^2)*Z w) μ := by
    have i₁ := ic _ ((ht.mul cZ).div hp hp₀) _ hD
    have i₂ := ic _ (((ht.mul cZ).mul cPz).div (hp.pow 2) (fun w hw => pow_ne_zero _ (hp₀ w hw))) _ hpx.1
    refine (i₁.sub i₂).congr (ae_of_all _ ?_)
    intro w
    have he (h : P w = 0) : p₂.density w = 0 := h
    by_cases hw : P w=0
    · simp [Pi.div_apply,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,P,he hw]
    simp only [Pi.div_apply,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Function.comp_apply]
    change β w.1*Z w/P w*D w-β w.1*Z w*Pz w/(P w)^2*p₁.density w = _
    field_simp [hw]
  have iX : Integrable DX μ := iD _ _ _ cJ hj.partialX hpx.2.1
  have iY : Integrable DY μ := iD _ _ _ cK hj.partialY hpy.2.1
  have hf t (ht : t ∈ Icc 0 T) :=
    (d t).classicalCurrents_regular (fun z => p₂.density (t,z)) (p₂.spatial_regular t ht)
      (p₂.positive t ht) (by rw [perX t ht,perY t ht]; exact p₂.periodic t ht)
  have hcx t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun z => J (t,z)) := (hf t ht).2.2.2.2.1
  have hcy t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun z => K (t,z)) := (hf t ht).2.2.2.2.2.2.1
  have hpx' t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => J (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]
    exact (hf t ht).2.2.2.2.2.1
  have hpy' t (ht : t ∈ Icc 0 T) : PeriodicXY (fun z => K (t,z)) Lx Ly := by
    rw [← perX t ht,← perY t ht]
    exact (hf t ht).2.2.2.2.2.2.2
  have hs t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun z => P (t,z)) :=
    (p₂.spatial_regular t ht).of_le (by norm_num)
  have hX : (∫ w, A w ∂μ) = -(∫ w, DX w ∂μ) :=
    weak_periodic_price_relative_quotient_pairing hx hy _ _ P J β hpx hs p₂.periodic p₂.positive
      hcx hpx' iA iX
  have hY : (∫ w, B w ∂μ) = -(∫ w, DY w ∂μ) :=
    weak_periodic_factor_relative_quotient_pairing hx hy _ _ P K β hpy hs p₂.periodic p₂.positive
      hcy hpy' iB iY
  have ht' : ∀ᵐ w ∂μ, w.1 ∈ Ioo 0 T := by
    change ∀ᵐ w ∂(activeTimeMeasure T).prod (rectangleMeasure Lx Ly), w.1 ∈ Ioo 0 T
    apply Measure.quasiMeasurePreserving_fst.ae
    unfold activeTimeMeasure
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hF : (fun w => β w.1*((p₁.density w/P w)*p₂.temporalDerivative w)) =ᵐ[μ] A+B := by
    filter_upwards [ht',active_rect_ae_cylinder T Lx Ly] with w hw hw'
    change _ = A w+B w
    rw [p₂.forward w.1 hw w.2 hw'.2]
    change β w.1*((p₁.density w/P w)*(Jx w+Ky w)) = _
    unfold A B
    ring
  have he : DX+DY =ᵐ[μ] fun w => β w.1*(p₁.root w*(H w*(J w/P w)+G w*(K w/P w))) := by
    filter_upwards [active_rect_ae_cylinder T Lx Ly,p₁.nonnegative] with w hw h₁
    have hh := hp₀ w hw
    have hr : (p₁.root w)^2=p₁.density w := Real.sq_sqrt h₁
    simp only [DX,DY,Pi.add_apply,PeriodicFisherDensity.priceDerivative,PeriodicFisherDensity.factorDerivative,H,G]
    rw [← hr]
    field_simp [hh]
  change _ =ᵐ[μ] (fun w => A w+B w) at hF
  change (fun w => DX w+DY w) =ᵐ[μ] _ at he
  rw [integral_congr_ae hF,integral_add iA iB,hX,hY,← neg_add,← integral_add iX iY,integral_congr_ae he]

end LSV.ClassicalCalibratedPeriodicSolution
