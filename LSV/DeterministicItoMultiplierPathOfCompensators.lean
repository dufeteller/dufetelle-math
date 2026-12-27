/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.DeterministicItoMultiplier

/-! Simultaneous pathwise deterministic Itô products from actual compensators. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV

/-- The compensator product identity holds on one common event for every
fixed or random date, by continuity and a countable dense set. -/
theorem deterministicItoMultiplier_path_eq_of_compensators
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M N : Ω → C(Icc (0 : ℝ) T,ℝ)) (q : ℝ → Ω → ℝ)
    (c c' : ℝ → ℝ) (hc : Continuous c) (hc' : Continuous c')
    (hcDer : ∀ t, HasDerivAt c (c' t) t)
    {K R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hK : ∀ t ∈ Icc 0 T, |c t| ≤ K) (hD' : ∀ t ∈ Icc 0 T, |c' t| ≤ D)
    (hMM : Martingale (fun t w => M w t) ℱ μ)
    (hNM : Martingale (fun t w => N w t) ℱ μ) (hMm : Measurable M)
    (hMb : ∀ᵐ w ∂μ, ∀ t, |M w t| ≤ R) (hN₂ : ∀ t, MemLp (fun w => N w t) 2 μ)
    (hM₀ : ∀ᵐ w ∂μ, M w ⟨0,le_rfl,hT⟩ = 0) (hN₀ : ∀ᵐ w ∂μ, N w ⟨0,le_rfl,hT⟩ = 0)
    (hMa : Martingale (fun t w => (M w t)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N w t)^2 - ∫ r in Ioc 0 t.val,(c (scalarTimeClamp T hT r).val)^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M w t*N w t - ∫ r in Ioc 0 t.val,c (scalarTimeClamp T hT r).val*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T)))) :
    ∀ᵐ w ∂μ, ∀ t, c t.val*M w t = N w t+∫ r in Ioc 0 t.val,M w (scalarTimeClamp T hT r)*c' r := by
  let I := Icc (0 : ℝ) T
  let t₀ : I := ⟨0,le_rfl,hT⟩
  let U (w : Ω) (r : ℝ) := M w (scalarTimeClamp T hT r)*c' r
  let P (w : Ω) (t : I) := ∫ r in Ioc 0 t.val,U w r
  obtain ⟨S,hSc,hS⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable S := hSc.to_subtype
  have hMsm : Measurable (fun z : I × Ω => M z.2 z.1) :=
    continuous_eval.measurable.comp ((hMm.comp measurable_snd).prodMk measurable_fst)
  have hSame : ∀ᵐ w ∂μ, ∀ t : S, c t.val.val*M w t.val = N w t.val+P w t.val := by
    apply ae_all_iff.mpr
    intro t
    have h := deterministicItoMultiplier_increment_eq hT μ ℱ (fun t w => M w t) (fun t w => N w t)
      q c c' hc hc' hcDer hR hD hK hD' hMM hNM hMsm (ae_of_all _ (fun w => (M w).continuous))
      hMb hN₂ hMa hNa hMN hqm hqi t₀ t.val t.val.2.1
    filter_upwards [h,hM₀,hN₀] with w hw hmw hnw
    rw [hmw,hnw,mul_zero,sub_zero,sub_zero] at hw
    exact hw
  filter_upwards [hSame] with w hw
  have hU : Continuous (U w) := ((M w).continuous.comp (scalarTimeClamp T hT).continuous).mul hc'
  have hP : Continuous (P w) := by
    have hpc : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t,U w r) :=
      continuous_iff_continuousAt.mpr fun t => (hU.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
    have hEq : P w = fun t : I => ∫ r in (0 : ℝ)..t.val,U w r :=
      funext fun t => (intervalIntegral.integral_of_le t.2.1).symm
    exact hEq ▸ (hpc.comp continuous_subtype_val)
  have hLeft : Continuous (fun t : I => c t.val*M w t) := (hc.comp continuous_subtype_val).mul (M w).continuous
  have hRight : Continuous (fun t : I => N w t+P w t) := (N w).continuous.add hP
  have hOn : EqOn (fun t : I => c t.val*M w t) (fun t : I => N w t+P w t) S := fun t ht => hw ⟨t,ht⟩
  exact fun t => hOn.closure hLeft hRight (hS t)

end LSV
