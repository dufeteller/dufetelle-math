/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicFirstOrderInverse
import LSV.StrongExistence.EntropyInitialGronwall

/-! The tested scalar equation with its initial term determines the
time primitive of the price flux. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Weak scalar equation for a density and its price flux, including the
prescribed initial density. The flux can already include the price coefficient. -/
def TestsScalarFluxWithInitial (T L : ℝ) (r F : ℝ × ℝ → ℝ) (r₀ : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ L → ∀ β : scalarCompactTests,
    tsupport (β : ℝ → ℝ) ⊆ Iio T →
    (∫ t, deriv (β : ℝ → ℝ) t*(∫ x in Icc 0 L, r (t,x)*ψ x) ∂activeTimeMeasure T) +
      (∫ t, β t*(∫ x in Icc 0 L, F (t,x)*(deriv (deriv ψ) x-deriv ψ x))/2
        ∂activeTimeMeasure T) +
      β 0*(∫ x in Icc 0 L, r₀ x*ψ x)=0

/-- A continuous weight on the spatial cell preserves joint integrability. -/
theorem integrable_scalar_cell_mul {T L : ℝ} (F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (hF : Integrable F (activePriceMeasure T L)) (hψ : Continuous ψ) :
    Integrable (fun tx => F tx*ψ tx.2) (activePriceMeasure T L) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) L)).exists_bound_of_continuousOn hψ.continuousOn
  exact hF.mul_bdd (hψ.comp continuous_snd).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem measurableSet_Icc).mono hB))

/-- The initial time term gives the tested moments of the time primitive,
with no continuity assumption on the original density representative. -/
theorem TestsScalarFluxWithInitial.moment_primitive {T L : ℝ} (hT : 0 < T)
    (r F : ℝ × ℝ → ℝ) (r₀ : ℝ → ℝ)
    (hr : Integrable r (activePriceMeasure T L)) (hF : Integrable F (activePriceMeasure T L))
    (hw : TestsScalarFluxWithInitial T L r F r₀)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hp : Function.Periodic ψ L) :
    ∀ᵐ t ∂activeTimeMeasure T,
      (∫ x in Icc 0 L, r (t,x)*ψ x) =
        (∫ x in Icc 0 L, r₀ x*ψ x)+(∫ s in 0..t,
          (∫ x in Icc 0 L, F (s,x)*(deriv (deriv ψ) x-deriv ψ x))/2) := by
  let m := fun t => ∫ x in Icc 0 L, r (t,x)*ψ x
  let g := fun t => (∫ x in Icc 0 L, F (t,x)*(deriv (deriv ψ) x-deriv ψ x))/2
  let z := ∫ x in Icc 0 L, r₀ x*ψ x
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have im : Integrable m (activeTimeMeasure T) :=
    (integrable_scalar_cell_mul r ψ hr hψ.continuous).integral_prod_left
  have ig : Integrable g (activeTimeMeasure T) :=
    ((integrable_scalar_cell_mul F _ hF ((hψ'.continuous_deriv (by simp)).sub
      hψ'.continuous)).integral_prod_left).div_const 2
  have hh (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Iio T) :
      -(∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)-z*β 0 =
        ∫ t, g t*β t ∂activeTimeMeasure T := by
    have e := hw ψ hψ hp β hs
    change (∫ t, deriv (β : ℝ → ℝ) t*m t ∂activeTimeMeasure T) +
      (∫ t, β t*(∫ x in Icc 0 L, F (t,x)*(deriv (deriv ψ) x-deriv ψ x))/2
        ∂activeTimeMeasure T)+β 0*z=0 at e
    have h₁ : (∫ t, deriv (β : ℝ → ℝ) t*m t ∂activeTimeMeasure T) =
        ∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T :=
      integral_congr_ae (ae_of_all _ (fun t => mul_comm _ _))
    have h₂ : (∫ t, β t*(∫ x in Icc 0 L, F (t,x)*(deriv (deriv ψ) x-deriv ψ x))/2
        ∂activeTimeMeasure T) =
        ∫ t, g t*β t ∂activeTimeMeasure T :=
      integral_congr_ae (ae_of_all _ (fun t => by dsimp [g]; ring))
    rw [h₁,h₂] at e
    linarith
  have h₁ := entropy_le_primitive_of_initial_test hT m g z im ig (fun β hs _ => (hh β hs).le)
  have h₂ := entropy_le_primitive_of_initial_test hT (-m) (-g) (-z) im.neg ig.neg (by
    intro β hs _
    simp only [Pi.neg_apply,neg_mul,integral_neg]
    linarith [hh β hs])
  filter_upwards [h₁,h₂] with t h₁ h₂
  change -m t ≤ -z+(∫ s in 0..t, -g s) at h₂
  rw [intervalIntegral.integral_neg] at h₂
  change m t = _
  linarith

/-- Time integration commutes with spatial testing of an integrable
flux on the original physical cell. -/
theorem scalar_flux_primitive_pair {T L : ℝ}
    (F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (hF : Integrable F (activePriceMeasure T L)) (hψ : Continuous ψ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in Icc 0 L, (∫ s in 0..t, F (s,x))*ψ x) =
      ∫ s in 0..t, (∫ x in Icc 0 L, F (s,x)*ψ x) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 L)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hi := (integrable_scalar_cell_mul F ψ hF hψ).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  simp_rw [intervalIntegral.integral_of_le ht.1]
  change (∫ x, (∫ s, F (s,x) ∂μ)*ψ x ∂ν) =
    ∫ s, (∫ x, F (s,x)*ψ x ∂ν) ∂μ
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap hi).symm

/-- The periodic inverse of the density difference evolves by the
divergence of the original price flux and has zero initial trace. -/
theorem TestsScalarFluxWithInitial.first_order_evolution {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    (r F : ℝ × ℝ → ℝ) (hr : Integrable r (activePriceMeasure T L))
    (hF : Integrable F (activePriceMeasure T L))
    (hw : TestsScalarFluxWithInitial T L r F 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hp : Function.Periodic ψ L) :
    let w := fun t => periodicFirstOrderValue L (fun x => r (t,x))
    let g := fun t => -(∫ x in Icc 0 L, F (t,x)*deriv ψ x)
    let m := fun t => ∫ s in 0..t, g s
    ContinuousOn m (Icc 0 T) ∧ m 0=0 ∧
      (∀ᵐ t ∂activeTimeMeasure T, m t=∫ x in Icc 0 L, w t x*ψ x) ∧
      ∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Ioo 0 T →
        -(∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)=
          ∫ t, g t*β t ∂activeTimeMeasure T := by
  intro w g m
  have ig : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2
      (integrable_scalar_cell_mul F _ hF (hψ.continuous_deriv (by simp))).integral_prod_left.neg
  have hm := ig.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  refine ⟨by simpa only [uIcc_of_le hT.le] using hm.continuousOn, intervalIntegral.integral_same,?_,?_⟩
  · obtain ⟨φ,hφ,hφp,he⟩ := exists_periodic_sub_deriv_eq L hL ψ hψ hp
    have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
    have c : Continuous (fun x => deriv (deriv φ) x-deriv φ x) :=
      (hφ'.continuous_deriv (by simp)).sub hφ'.continuous
    filter_upwards [hw.moment_primitive hT r F 0 hr hF φ hφ hφp,hr.prod_right_ae,
      ae_restrict_mem measurableSet_Ioc] with t ht ir hmem
    have htime := Ioc_subset_Icc_self hmem
    have hD := scalar_flux_primitive_pair F _ hF c htime
    have i₁ : 2*(∫ x in Icc 0 L, r (t,x)*φ x) =
        ∫ x in Icc 0 L, (∫ s in 0..t, F (s,x))*(deriv (deriv φ) x-deriv φ x) := by
      rw [hD]
      simp only [Pi.zero_apply,zero_mul,integral_zero,zero_add,intervalIntegral.integral_div] at ht
      linarith
    have ie := periodic_integrated_flux_test_pair (fun x => r (t,x))
      (fun x => ∫ s in 0..t, F (s,x)) (w t) ψ φ ir (periodicFirstOrderValue_weak hL _ ir) hφ hφp he i₁
    rw [ie,scalar_flux_primitive_pair F _ hF (hψ.continuous_deriv (by simp)) htime]
    exact intervalIntegral.integral_neg
  · intro β hs
    have h := scalar_primitive_test_integration_by_parts g 0 T hT ig β hs
    have e₁ : (∫ t, m t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)=
        ∫ t, m t*deriv (β : ℝ → ℝ) t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        change m t*deriv (β : ℝ → ℝ) t=0
        rw [Function.notMem_support.mp (fun h => ht (Ioo_subset_Ioc_self (hs (support_deriv_subset h)))),mul_zero])
    have e₂ : (∫ t, g t*β t ∂activeTimeMeasure T)=∫ t, g t*β t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        change g t*β t=0
        rw [Function.notMem_support.mp (fun h => ht (Ioo_subset_Ioc_self (hs (subset_tsupport _ h)))),mul_zero])
    rw [e₁,e₂]
    exact neg_eq_iff_eq_neg.mpr h

end LSV
