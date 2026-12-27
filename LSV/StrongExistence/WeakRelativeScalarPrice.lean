/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalCylinderRegularity
import LSV.StrongExistence.PeriodicWeakClassicalTests
import LSV.StrongExistence.WeakCalibratedEntropyFields
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Identification of the prescribed scalar marginal of the admissible
weak solution with the price marginal of the classical comparator. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- A classical solution of the scalar price equation on a periodic
cylinder. Only the closed-cylinder traces and classical jets used in
scalar uniqueness are included. -/
structure ClassicalScalarPriceCurve (d : ℝ → PeriodicLSVCoefficients) (T Lx : ℝ) where
  density : ℝ × ℝ → ℝ
  temporalDerivative : ℝ × ℝ → ℝ
  continuous_density : ContinuousOn density (Icc 0 T ×ˢ Icc 0 Lx)
  continuous_temporalDerivative : ContinuousOn temporalDerivative (Icc 0 T ×ˢ Icc 0 Lx)
  time_derivative : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 Lx,
    HasDerivAt (fun s => density (s,x)) (temporalDerivative (t,x)) t
  spatial_regular : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x => density (t,x))
  periodic : ∀ t ∈ Icc 0 T, Function.Periodic (fun x => density (t,x)) Lx
  forward : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc 0 Lx,
    temporalDerivative (t,x) = scalarForward (d t).a (fun y => density (t,y)) x

/-- Equality of the initial price marginals implies the prescribed
scalar curve is the comparator price marginal at every time. -/
theorem ClassicalCalibratedPeriodicSolution.price_eq_scalar_curve
    {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
    (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (Q : ClassicalScalarPriceCurve d T Lx)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, a₀ ≤ (d tx.1).a tx.2)
    (h₀ : (fun x => Q.density (0,x)) =ᵐ[volume.restrict (Icc 0 Lx)] (fun x => p₂.price (0,x))) :
    ∀ t ∈ Icc 0 T, ∀ x, Q.density (t,x)=p₂.price (t,x) := by
  let R := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  let a := fun tx : ℝ × ℝ => (d tx.1).a tx.2
  have hr : R ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have cp := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p₂.continuous_density
  have cd := continuousOn_marginal_cylinder hT.le hx.le hy.le _ p₂.continuous_temporalDerivative
  have pp t (ht : t ∈ Icc 0 T) : Function.Periodic (fun x => p₂.price (t,x)) Lx :=
    periodic_marginal (fun z => p₂.density (t,z)) Lx Ly (p₂.periodic t ht).1
  have pt t (ht : t ∈ Ioo 0 T) : ContDiff ℝ 2 (fun x => p₂.price (t,x)) :=
    marginal_contDiff_two Ly _ (p₂.spatial_regular t (Ioo_subset_Icc_self ht))
  have cax : ContinuousOn (fun tx : ℝ × ℝ => deriv (d tx.1).a tx.2+a tx) R := by
    have hh := ((continuousOn_spatial_fderiv hT (hd.price.of_le (by simp)) 1).mono hr).add
      (hd.price.continuousOn.mono hr)
    exact hh
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cax
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB (0,0) ⟨⟨le_rfl,hT.le⟩,⟨le_rfl,hx.le⟩⟩)
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have eq0 : EqOn (fun x => Q.density (0,x)) (fun x => p₂.price (0,x)) (Icc 0 Lx) := by
    exact Measure.eqOn_Icc_of_ae_eq volume hx.ne h₀
      (Q.continuous_density.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx' => ⟨ht0,hx'⟩))
      (cp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx' => ⟨ht0,hx'⟩))
  refine classical_scalar_forward_unique T Lx a₀ B hT hx ha₀ hB₀ a Q.density p₂.price
    Q.temporalDerivative p₂.priceTimeDerivative Q.continuous_density cp Q.continuous_temporalDerivative cd
    Q.time_derivative (fun _ ht _ hx' => p₂.price_hasDerivAt ht hx') ?_ Q.periodic pp
    (fun t _ => (d t).sa.of_le (by simp)) Q.spatial_regular pt
    (fun t ht x hx' => ha (t,x) ⟨Ioo_subset_Icc_self ht,hx'⟩)
    (fun t ht x hx' => hB (t,x) ⟨Ioo_subset_Icc_self ht,hx'⟩) Q.forward ?_ eq0
  · intro t ht
    rw [← perX t (Ioo_subset_Icc_self ht)]
    exact (d t).per_a
  · intro t ht x hx'
    exact p₂.price_forward ht hx' (perX t (Ioo_subset_Icc_self ht)) (perY t (Ioo_subset_Icc_self ht))

/-- The weak equation is independent of the extension of the calibration
moment outside the time-price integration cylinder. -/
theorem TestsPeriodicForward.congr_calibrated_moment {T Lx Ly : ℝ} (p : PeriodicFisherDensity T Lx Ly)
    (d : ℝ → PeriodicLSVCoefficients) (p₀ : ℝ × ℝ → ℝ) {M N : ℝ × ℝ → ℝ}
    (h : TestsPeriodicForward T Lx Ly p.density p₀ (p.forwardFluxes d M))
    (hM : M =ᵐ[activePriceMeasure T Lx] N) :
    TestsPeriodicForward T Lx Ly p.density p₀ (p.forwardFluxes d N) := by
  intro ψ hψ hper β β' C hβ hβ' hder hT
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have he : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, M (w.1,w.2.1)=N (w.1,w.2.1) :=
    e.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hM)
  have ee (j : Fin 6) : p.forwardFluxes d M j =ᵐ[activeRectMeasure T Lx Ly] p.forwardFluxes d N j := by
    refine he.mono (fun w hw => ?_)
    fin_cases j <;> simp [PeriodicFisherDensity.forwardFluxes,periodicGeneratorJetFluxes,
      PeriodicFisherDensity.priceFlux,PeriodicFisherDensity.mixedFlux,hw]
  have hw := h ψ hψ hper β β' C hβ hβ' hder hT
  unfold periodicForwardPairing at hw ⊢
  have hh :
      (∑ j : Fin 6, ∫ w, (β w.1*spatialTestJet ψ j w.2)*p.forwardFluxes d M j w ∂activeRectMeasure T Lx Ly) =
      (∑ j : Fin 6, ∫ w, (β w.1*spatialTestJet ψ j w.2)*p.forwardFluxes d N j w ∂activeRectMeasure T Lx Ly) := by
    refine Finset.sum_congr rfl (fun j _ => integral_congr_ae ?_)
    exact (ee j).mono (fun w hw => congrArg (fun x => (β w.1*spatialTestJet ψ j w.2)*x) hw)
  rwa [← hh]

end LSV
