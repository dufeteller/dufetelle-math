/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeCurrentBalance

/-! The distributional relative entropy inequality retains the initial
density and the original conditional moments. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The first weak derivative of the comparator price marginal and of
its scalar flux on the same closed cylinder. -/
theorem periodic_price_weak_derivatives (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (hd : SmoothPeriodicCoefficientFamily d T)
    (hj : ContinuousSpatialJet p₂.density T Lx Ly) :
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => p₂.price (tx.1,x)) tx.2
    let aqx := fun tx : ℝ × ℝ => deriv (d tx.1).a tx.2*q tx+(d tx.1).a tx.2*qx tx
    AEMeasurable qx (activePriceMeasure T Lx) ∧ AEMeasurable aqx (activePriceMeasure T Lx) ∧
    (∀ᵐ t ∂activeTimeMeasure T,
      HasPeriodicIntervalWeakDerivative Lx (fun x => q (t,x)) (fun x => qx (t,x))) ∧
    (∀ᵐ t ∂activeTimeMeasure T,
      HasPeriodicIntervalWeakDerivative Lx (fun x => (d t).a x*q (t,x)) (fun x => aqx (t,x))) := by
  intro q qx aqx
  let R := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  have cq : ContinuousOn q R :=
    continuousOn_marginal_cylinder hT.le hx.le hy.le _ p₂.continuous_density
  have cs t (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (fun x => q (t,x)) :=
    (marginal_contDiff_two Ly _ (p₂.spatial_regular t ht)).of_le (by norm_num)
  have cq' : ContinuousOn qx R := by
    refine (continuousOn_marginal_cylinder hT.le hx.le hy.le _ hj.partialX).congr ?_
    intro tx ht
    exact (marginal_derivative_of_contDiff_one Ly _ ((p₂.spatial_regular tx.1 ht.1).of_le (by norm_num)) tx.2).deriv
  have ca := hd.price.continuousOn.mono (show R ⊆ Icc 0 T ×ˢ univ from fun _ hw => ⟨hw.1,mem_univ _⟩)
  have ca' := (continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1).mono
    (show R ⊆ Icc 0 T ×ˢ univ from fun _ hw => ⟨hw.1,mem_univ _⟩)
  have caq' : ContinuousOn aqx R := (ca'.mul cq).add (ca.mul cq')
  have hm (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F R) : AEMeasurable F (activePriceMeasure T Lx) := by
    unfold activePriceMeasure activeTimeMeasure
    rw [Measure.prod_restrict]
    exact (hF.mono (show Ioc (0:ℝ) T ×ˢ Icc 0 Lx ⊆ R from fun _ hw =>
      ⟨Ioc_subset_Icc_self hw.1,hw.2⟩)).aemeasurable (measurableSet_Ioc.prod measurableSet_Icc)
  have ht : ∀ᵐ t ∂activeTimeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have qp t (ht : t ∈ Icc 0 T) : Function.Periodic (fun x => q (t,x)) Lx :=
    periodic_marginal (fun z => p₂.density (t,z)) Lx Ly (p₂.periodic t ht).1
  refine ⟨hm _ cq',hm _ caq',ht.mono ?_,ht.mono ?_⟩
  · intro t h
    exact periodic_interval_weak_of_ac Lx hx _ _ _ Filter.EventuallyEq.rfl
      (cs t h).contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [zero_add] using qp t h 0)
      (ae_of_all _ (fun x => ((cs t h).differentiable (by simp) x).hasDerivAt))
  · intro t h
    have sa : ContDiff ℝ 1 (d t).a := (d t).sa.of_le (by simp)
    have ht' : Function.Periodic (fun x => (d t).a x*q (t,x)) Lx :=
      (perX t h) ▸ ((d t).per_a.mul (by rw [perX t h]; exact qp t h))
    exact periodic_interval_weak_of_ac Lx hx _ _ _ Filter.EventuallyEq.rfl
      (sa.mul (cs t h)).contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [zero_add] using ht' 0)
      (ae_of_all _ (fun x =>
        ((sa.differentiable (by simp) x).hasDerivAt.mul ((cs t h).differentiable (by simp) x).hasDerivAt)))

/-- The weak–strong relative entropy inequality in current form, with
the initial relative entropy. The calibration quotient stays calculated
from the weak density and its price marginal. -/
theorem weak_relative_entropy_initial_current_balance (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    (hD : ∀ t ∈ Icc 0 T, Continuous (fun z => p₂.temporalDerivative (t,z)) ∧
      PeriodicXY (fun z => p₂.temporalDerivative (t,z)) Lx Ly)
    (p₀ : ℝ × ℝ → ℝ) (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Iio T) :
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let M := p₁.varianceMoment V q
    let mLog := p₁.varianceMomentLogDerivative V Vx q qx
    let n := p₁.tiltedVarianceLogDerivative V Vx
    let S := fun tx => qx tx/q tx
    let A := p₁.entropyPriceField d M S mLog n
    let B := p₁.entropyFactorField d
    let F := p₁.entropyPriceSource d M S n
    let Z := p₁.entropyFactorSource d
    let σ := PeriodicFisherDensity.entropyVolatility d M
    let μ := activeRectMeasure T Lx Ly
    let ν := rectangleMeasure Lx Ly
    let E := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/q (t,z.1)) ∂ν
    let E₀ := ∫ z, p₀ z*Real.log (p₀ z/q (0,z.1)) ∂ν
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂ν
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂ν
    TestsPeriodicForward T Lx Ly p₁.density p₀ (p₁.forwardFluxes d M) →
    (∀ j, Integrable (p₁.forwardFluxes d M j) μ) →
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.priceFlux d M)
      (p₁.priceFluxDerivative d M mLog) (1,0) →
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.mixedFlux d M) (p₁.mixedFluxDerivative d M) (0,1) →
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (p₁.factorFlux d) (p₁.factorFluxDerivative d) (0,1) →
    Integrable (p₁.driftFlux d) μ →
    (∀ᵐ tx ∂activePriceMeasure T Lx, 0 < M tx) →
    MemLp σ ∞ μ → MemLp A 2 μ → MemLp B 2 μ → MemLp F 2 μ → MemLp Z 2 μ →
    Integrable (fun w : ℝ × (ℝ × ℝ) => p₁.density w*Real.log (p₁.density w/q (w.1,w.2.1))) μ →
    Integrable (fun z => p₀ z*Real.log (p₀ z/q (0,z.1))) ν →
    (-(∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-E₀*β 0+
      (∫ w, β w.1*((A w)^2+2*(d w.1).rho w.2*A w*B w+(B w)^2) ∂μ)/2 ≤
        ∫ w, β w.1*(A w*F w+B w*Z w) ∂μ) →
    -(∫ t, deriv (β : ℝ → ℝ) t*R t ∂activeTimeMeasure T)-R₀*β 0 ≤
      ∫ w, β w.1*p₂.weakRelativeCurrentWork p₁ M S mLog n w ∂μ := by
  intro q qx V Vx M mLog n S A B F Z σ μ ν E E₀ R R₀ hw hW hp hc hh hb hM bσ iA iB iF iZ iE iE₀ hEnt
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hβT : β T=0 :=
    Function.notMem_support.mp (fun h => (lt_irrefl T) (hs (subset_tsupport _ h)))
  have cβ : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have cβ' : Continuous (deriv (β : ℝ → ℝ)) := β.property.1.continuous_deriv (by simp)
  have hQ : ∀ᵐ tx ∂activePriceMeasure T Lx, 0 < q tx := by
    have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx, tx.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    exact ht.mono (fun w hw' => p₂.price_pos hy w.1 (Ioc_subset_Icc_self hw') w.2)
  obtain ⟨cq',caq',hQx,hAQ⟩ := p₂.periodic_price_weak_derivatives hT hx hy perX hd hj
  have hCancel := p₁.entropyScalarCorrection_zero d q qx mLog n hx hy (fun _ => rfl)
    hM hQ hq cq' hQx caq' hAQ hp hc
  have hsum := (p₂.weakRelativeCurrentWork_integral p₁ hT hx.le hy perX perY hd hj M mLog n β cβ
    hM bσ iA iB iF iZ hCancel).2
  have hlog := p₂.weak_conditionalLog_current_test hT.le hx hy hj hD p₁ p₀ M mLog hw hp₀ hW hp hc hh hb hq β hβT
  have hrel := p₂.weak_relative_classical_time_pairing hT hx hy perX perY p₁ β cβ hd hj
  dsimp only at hlog hrel hsum
  rw [hrel] at hlog
  let Q := fun w : ℝ × (ℝ × ℝ) => q (w.1,w.2.1)
  let L := p₂.conditionalLog
  have hpp : ∀ᵐ w ∂μ, 0 < p₂.density w :=
    (active_rect_ae_cylinder T Lx Ly).mono (fun w hw' => p₂.positive w.1 hw'.1 w.2)
  have hqq : ∀ᵐ w ∂μ, 0 < Q w :=
    (active_rect_ae_cylinder T Lx Ly).mono (fun w hw' => p₂.price_pos hy w.1 hw'.1 w.2.1)
  have ci : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => deriv (β : ℝ → ℝ) w.1)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := (cβ'.comp continuous_fst).continuousOn
  have iEβ := integrable_cylinder_continuousOn_mul ci iE
  have iLβ : Integrable (fun w => deriv (β : ℝ → ℝ) w.1*(p₁.density w*L w)) μ := by
    have hh := integrable_cylinder_continuousOn_mul
      (ci.mul (p₂.continuousOn_conditionalLog hT.le hx.le hy)) (p₁.density_L2.integrable (by norm_num))
    convert hh using 1
    funext w
    simp only [L,Pi.mul_apply]
    ring
  have ht := conditional_entropy_time_test_sub_log_pairing p₁.density p₂.density Q
    (deriv (β : ℝ → ℝ)) hpp hqq iEβ iLβ
  let C₀ := Icc (0:ℝ) Lx ×ˢ Icc 0 Ly
  have cL₀ : ContinuousOn (fun z => L (0,z)) C₀ :=
    (p₂.continuousOn_conditionalLog hT.le hx.le hy).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨ht0,hz⟩)
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cL₀
  have mL₀ : AEStronglyMeasurable (fun z => L (0,z)) ν := by
    change AEStronglyMeasurable _ (rectangleMeasure Lx Ly)
    rw [rectangleMeasure,Measure.prod_restrict]
    exact cL₀.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have iL₀ : Integrable (fun z => p₀ z*L (0,z)) ν :=
    hp₀.mul_bdd mL₀ ((rectangleMeasure_ae_mem Lx Ly).mono hN)
  have eq₀ (z : ℝ × ℝ) : Real.log (p₂.density (0,z)/q (0,z.1))=L (0,z) :=
    Real.log_div (p₂.positive 0 ht0 z).ne' (p₂.price_pos hy 0 ht0 z.1).ne'
  have hj₀ : Integrable (fun z => p₀ z*Real.log (p₂.density (0,z)/q (0,z.1))) ν :=
    iL₀.congr (ae_of_all _ (fun z => congrArg (p₀ z*·) (eq₀ z).symm))
  have hi := (conditional_entropy_sub_log_pairing p₀ (fun z => p₂.density (0,z))
    (fun z => q (0,z.1)) (ae_of_all _ (p₂.positive 0 ht0))
    (ae_of_all _ (fun z => p₂.price_pos hy 0 ht0 z.1)) iE₀ hj₀).2
  simp_rw [eq₀] at hi
  change R₀=E₀-(∫ z, p₀ z*L (0,z) ∂ν) at hi
  change (∫ t, deriv (β : ℝ → ℝ) t*R t ∂activeTimeMeasure T) =
    (∫ t, deriv (β : ℝ → ℝ) t*E t ∂activeTimeMeasure T)-
      (∫ w, deriv (β : ℝ → ℝ) w.1*(p₁.density w*L w) ∂μ) at ht
  rw [ht,hi]
  linarith only [hEnt,hlog,hsum]

end LSV.ClassicalCalibratedPeriodicSolution
