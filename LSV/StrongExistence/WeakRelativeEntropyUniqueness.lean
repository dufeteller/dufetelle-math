/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition1513
import LSV.StrongExistence.Proposition157Rectangle

/-! Vanishing relative entropy identifies the actual probability law
at each time of the closed periodic cylinder. -/

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The relative entropy against the original classical density is
nonnegative, and an a.e. upper bound of zero identifies the weak density. -/
theorem weak_density_eq_of_relative_entropy_nonpositive (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (hR : ∀ᵐ t ∂activeTimeMeasure T,
      (∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly) ≤ 0) :
    p₁.density =ᵐ[activeRectMeasure T Lx Ly] p₂.density := by
  let μ := activeRectMeasure T Lx Ly
  let τ := activeTimeMeasure T
  let ν := rectangleMeasure Lx Ly
  let p := p₁.density
  let P := p₂.density
  let R := fun w => p w*Real.log (p w/P w)
  let K := fun w => P w*klFun (p w/P w)
  have ip := p₁.density_L2.integrable (by norm_num)
  have iP := (memLp_top_of_continuousOn_cylinder p₂.continuous_density).integrable (by simp)
  have iR : Integrable R μ := (p₂.weak_relative_entropy_integrable p₁ hT hx hy).2
  have hP : ∀ᵐ w ∂μ, 0 < P w :=
    (active_rect_ae_cylinder T Lx Ly).mono (fun w hw => p₂.positive w.1 hw.1 w.2)
  have eK : K =ᵐ[μ] fun w => R w+P w-p w := by
    refine hP.mono ?_
    intro w hw
    unfold K R
    rw [klFun_apply]
    have h : P w*(p w/P w)=p w := mul_div_cancel₀ _ hw.ne'
    calc
      _ = (P w*(p w/P w))*Real.log (p w/P w)+P w-P w*(p w/P w) := by ring
      _ = _ := by rw [h]
  have iK : Integrable K μ := ((iR.add iP).sub ip).congr eK.symm
  have hK : 0 ≤ᵐ[μ] K := by
    filter_upwards [hP,p₁.nonnegative] with w hw hp
    exact mul_nonneg hw.le (klFun_nonneg (div_nonneg hp hw.le))
  have hm : ∀ᵐ t ∂τ, (∫ z, p (t,z) ∂ν)=(∫ z, P (t,z) ∂ν) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hq,ip.prod_right_ae,iP.prod_right_ae] with t hq it iPt
    change (∫ z, p (t,z) ∂(volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly)))=_
    rw [integral_prod _ it]
    change _ = (∫ z, P (t,z) ∂(volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly)))
    rw [integral_prod _ iPt]
    exact integral_congr_ae hq
  have hzero : ∀ᵐ t ∂τ, (fun z => K (t,z)) =ᵐ[ν] 0 := by
    filter_upwards [hR,hm,Measure.ae_ae_of_ae_prod eK,Measure.ae_ae_of_ae_prod hK,
      iK.prod_right_ae,iR.prod_right_ae,iP.prod_right_ae,ip.prod_right_ae]
      with t hr hm hE hnon it iRt iPt ipt
    have hz : (∫ z, K (t,z) ∂ν)=0 := by
      have hsum : Integrable (fun z => R (t,z)+P (t,z)) ν := iRt.add iPt
      have hh : (∫ z, K (t,z) ∂ν)=(∫ z, R (t,z) ∂ν) := by
        calc
          _ = ∫ z, R (t,z)+P (t,z)-p (t,z) ∂ν := integral_congr_ae hE
          _ = (∫ z, R (t,z)+P (t,z) ∂ν)-(∫ z, p (t,z) ∂ν) := integral_sub hsum ipt
          _ = _ := by rw [integral_add iRt iPt,hm,add_sub_cancel_right]
      exact le_antisymm (by rw [hh]; exact hr) (integral_nonneg_of_ae hnon)

    exact (integral_eq_zero_iff_of_nonneg_ae hnon it).mp hz
  have hKzero : K =ᵐ[μ] 0 :=
    ae_eq_prod_of_ae_fibres τ ν iK.aemeasurable measurable_const.aemeasurable hzero
  filter_upwards [hP,p₁.nonnegative,hKzero] with w hP hp hz
  change P w*klFun (p w/P w)=0 at hz
  have hh := (klFun_eq_zero_iff (div_nonneg hp hP.le)).mp ((mul_eq_zero.mp hz).resolve_left hP.ne')
  exact (div_eq_iff hP.ne').mp hh |>.trans (one_mul _)

/-- The law conclusion of Proposition 15.13 on the fixed torus,
including the initial and terminal times. -/
theorem proposition1513_one_time_laws (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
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
      (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) Q.density)))
    (hinit : p₀ =ᵐ[rectangleMeasure Lx Ly] fun z => p₂.density (0,z))
    (μ₁ μ₂ : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2)))
    (h₁ : ContinuousOn μ₁ (Icc 0 T)) (h₂ : ContinuousOn μ₂ (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (μ₁ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (normalizedTorusPoint Lx Ly) ∧
      (μ₂ t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₂.density (t,z)))).map (normalizedTorusPoint Lx Ly)) :
    p₁.density =ᵐ[activeRectMeasure T Lx Ly] p₂.density ∧ EqOn μ₁ μ₂ (Icc 0 T) := by
  obtain ⟨C,_,hR⟩ := p₂.proposition1513_relative_entropy p₁ hT hx hy perX perY hd hj
    ha₀ hv₀ hρstar ha hv hρ Q h₀ hq p₀ hp₀ hAd hw
  have hR₀ : (∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂rectangleMeasure Lx Ly)=0 := by
    calc
      _ = ∫ _ : ℝ × ℝ, (0:ℝ) ∂rectangleMeasure Lx Ly := by
        apply integral_congr_ae
        refine hinit.mono ?_
        intro z hz
        change p₀ z*Real.log (p₀ z/p₂.density (0,z))=0
        rw [hz,div_self (p₂.positive 0 ⟨le_rfl,hT.le⟩ z).ne',Real.log_one,mul_zero]
      _ = _ := integral_zero _ _
  rw [hR₀] at hR
  simp only [zero_mul] at hR
  have he := p₂.price_eq_scalar_curve Q hT hx hy perX perY hd ha₀ (fun tx ht => (ha tx ht).1) h₀
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hw => Ioc_subset_Icc_self hw))
  have hq' := (hq.and ht).mono (fun tx hw => hw.1.trans (he tx.1 hw.2 tx.2))
  have ep := p₂.weak_density_eq_of_relative_entropy_nonpositive p₁ hT.le hx.le hy hq' hR
  exact ⟨ep,CommonMarginal.one_time_laws_of_density_equality hT _ _ μ₁ μ₂ h₁ h₂ hμ ep⟩

end LSV.ClassicalCalibratedPeriodicSolution
