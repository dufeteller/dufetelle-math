/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DiscreteProductIncrements
import LSV.StrongExistence.LocalItoMesh
import LSV.StrongExistence.ContinuousClockDensitySums
import LSV.StrongExistence.SemimartingaleMeshVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Simultaneous martingale and ordinary time-product increments for a deterministic multiplier. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 3700000

namespace LSV

open DufetelleMath.Analysis

/-- The actual weighted martingale integral is the deterministic product
increment minus the finite-variation correction. Its square and cross
compensators are those of the original weighted stochastic integral. -/
theorem deterministicItoMultiplier_increment_eq
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M N : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (c c' : ℝ → ℝ) (hc : Continuous c) (hc' : Continuous c')
    (hcDer : ∀ t, HasDerivAt c (c' t) t)
    {K R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hK : ∀ t ∈ Icc 0 T, |c t| ≤ K) (hD' : ∀ t ∈ Icc 0 T, |c' t| ≤ D)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hMm : Measurable (fun w : Icc (0 : ℝ) T × Ω => M w.1 w.2))
    (hMc : ∀ᵐ w ∂μ, Continuous (M · w)) (hMb : ∀ᵐ w ∂μ, ∀ t, |M t w| ≤ R)
    (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hMa : Martingale (fun t w => (M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N t w)^2 - ∫ r in Ioc 0 t.val,(c (scalarTimeClamp T hT r).val)^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M t w*N t w - ∫ r in Ioc 0 t.val,c (scalarTimeClamp T hT r).val*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ∀ᵐ w ∂μ, c t.val*M t w-c s.val*M s w = N t w-N s w+
      ∫ r in Ioc s.val t.val,M (scalarTimeClamp T hT r) w*c' r := by
  let ν := μ.prod (volume.restrict (Ioc 0 T))
  let νst := μ.prod (volume.restrict (Ioc s.val t.val))
  let G (t : Icc (0 : ℝ) T) (_ : Ω) := c t.val
  let dm (n k : ℕ) (w : Ω) := M (uniformIntervalSubdivision s t hst n (k+1)) w-
    M (uniformIntervalSubdivision s t hst n k) w
  let τ := uniformIntervalSubdivision s t hst
  let dc (n k : ℕ) := c (τ n (k+1)).val-c (τ n k).val
  let I (w : Ω) := ∫ r in Ioc s.val t.val,M (scalarTimeClamp T hT r) w*c' r
  let L (n : ℕ) (w : Ω) := N t w-N s w-∑ k ∈ Finset.range (n+1),c (τ n k).val*dm n k w
  let P (n : ℕ) (w : Ω) := (∑ k ∈ Finset.range (n+1),M (τ n k) w*dc n k)-I w
  let Q (n : ℕ) (w : Ω) := ∑ k ∈ Finset.range (n+1),dc n k*dm n k w
  let e (n : ℕ) (w : Ω) := ‖fun k : Fin (n+1) => dm n k.val w‖
  let E (w : Ω) := c t.val*M t w-c s.val*M s w-(N t w-N s w+I w)
  have hMsm (u : Icc (0 : ℝ) T) := (hM.stronglyAdapted u).mono (ℱ.le u)
  have hM₂ (u : Icc (0 : ℝ) T) : MemLp (M u) 2 μ :=
    MemLp.of_bound (hMsm u).aestronglyMeasurable R
      (hMb.mono fun w hw => by simpa only [Real.norm_eq_abs] using hw u)
  have hG : StronglyAdapted ℱ G := fun _ => stronglyMeasurable_const
  have hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2) :=
    hc.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hGc : ∀ᵐ w ∂μ, Continuous (G · w) := ae_of_all _ fun _ => hc.comp continuous_subtype_val
  have hGb : ∀ᵐ w ∂μ, ∀ u, |G u w| ≤ K := ae_of_all _ fun _ u => hK u u.prop
  have hLimL : Tendsto (fun n => ∫ w, |L n w| ∂μ) atTop (𝓝 0) :=
    scaled_martingale_mesh_error hT μ ℱ M N G q hM hN hM₂ hN₂ hMa hNa hMN hqm hqi hG hGm hGc K hGb s t hst
  have hc'm : Measurable (fun w : Ω × ℝ => c' w.2) := hc'.measurable.comp measurable_snd
  have hTime : ∀ᵐ w : Ω × ℝ ∂ν, w.2 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hc'i : Integrable (fun w : Ω × ℝ => c' w.2) ν :=
    (integrable_const D).mono' hc'm.aestronglyMeasurable
      (hTime.mono fun w hw => by simpa only [Real.norm_eq_abs] using hD' w.2 (Ioc_subset_Icc_self hw))
  have hClock (u : Icc (0 : ℝ) T) : (∫ v in Ioc 0 u.val,c' v) = c u.val-c 0 := by
    rw [← intervalIntegral.integral_of_le u.2.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hcDer v) (hc'.intervalIntegrable _ _)
  have hLf : Tendsto (fun n => ∫ w, |P n w| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_clock_density_sums_L1 hT μ s t hst M (fun v _ => c' v) hMm hc'm hc'i hMc R
      (hMb.mono fun w hw u => by simpa only [Real.norm_eq_abs] using hw u)
    simp only [hClock,sub_sub_sub_cancel_right] at h
    exact h
  have hΔc (u v : Icc (0 : ℝ) T) (huv : u ≤ v) : |c v.val-c u.val| ≤ D*(v.val-u.val) := by
    have hI : Icc u.val v.val ⊆ Icc (0 : ℝ) T := Icc_subset_Icc u.2.1 v.2.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (hcDer x).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hD' x (hI (Ico_subset_Icc_self hx)))
      v.val ⟨huv,le_rfl⟩
    simpa only [Real.norm_eq_abs] using h
  have hStep (n k : ℕ) : (τ n k).val ≤ (τ n (k+1)).val :=
    uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k)
  have hQ (n : ℕ) (w : Ω) : |Q n w| ≤ (D*(t.val-s.val))*e n w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (k : ℕ) (hk : k ∈ Finset.range (n+1)) : |dm n k w| ≤ e n w := by
      let i : Fin (n+1) := ⟨k,Finset.mem_range.mp hk⟩
      exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (fun j : Fin (n+1) => dm n j.val w) i)
    have hb (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        |dc n k*dm n k w| ≤ (D*e n w)*((τ n (k+1)).val-(τ n k).val) := by
      rw [abs_mul]
      have h := mul_le_mul (hΔc (τ n k) (τ n (k+1)) (hStep n k)) (he k hk) (abs_nonneg _)
        (mul_nonneg hD (sub_nonneg.mpr (hStep n k)))
      exact h.trans_eq (by ring)
    refine (Finset.sum_le_sum hb).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => (τ n k).val)]
    simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]
    ring
  have hE (n : ℕ) (w : Ω) : E w = -L n w+P n w+Q n w := by
    have h := sum_discreteProduct_increments (fun k => c (τ n k).val) (fun k => M (τ n k) w) (n+1)
    simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero] at h
    change (∑ k ∈ Finset.range (n+1), c (τ n k).val*dm n k w)+
        (∑ k ∈ Finset.range (n+1), M (τ n k) w*dc n k)+Q n w = c t.val*M t w-c s.val*M s w at h
    dsimp only [E,L,P]
    linarith only [h]
  have hDmm (n k : ℕ) : Measurable (dm n k) := by
    change Measurable (fun w : Ω => M (τ n (k+1)) w-M (τ n k) w)
    exact ((hMsm (τ n (k+1))).measurable : Measurable (M (τ n (k+1)))).sub
      ((hMsm (τ n k)).measurable : Measurable (M (τ n k)))
  have hem (n : ℕ) : Measurable (e n) := (Measurable.of_eval (fun k : Fin (n+1) => hDmm n k.val)).norm
  have hei (n : ℕ) : Integrable (e n) μ := (integrable_const (2*R)).mono' (hem n).aestronglyMeasurable (by
    filter_upwards [hMb] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ e n w from norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two hR)).mpr fun k => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hw (τ n k.val),hw (τ n (k.val+1))]))
  have heLim : Tendsto (fun n => ∫ w, e n w ∂μ) atTop (𝓝 0) :=
    continuous_bounded_expected_max_mesh_increment_tendsto μ M (fun u => (hMsm u).measurable) hMc R hR hMb s t hst
  have hFMeas : Measurable (fun w : Ω × ℝ => M (scalarTimeClamp T hT w.2) w.1*c' w.2) :=
    (hMm.comp (((scalarTimeClamp T hT).measurable.comp measurable_snd).prodMk measurable_fst)).mul hc'm
  have hFI : Integrable (fun w : Ω × ℝ => M (scalarTimeClamp T hT w.2) w.1*c' w.2) ν :=
    (integrable_const (R*D)).mono' hFMeas.aestronglyMeasurable (by
      filter_upwards [hTime,Measure.quasiMeasurePreserving_fst.ae hMb] with w hw hm
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul (hm _) (hD' _ (Ioc_subset_Icc_self hw)) (abs_nonneg _) hR)
  have hI : Integrable I μ := (hFI.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl))).integral_prod_left
  have hLi (n : ℕ) : Integrable (L n) μ := (hN.integrable t).sub (hN.integrable s) |>.sub
    (integrable_finsetSum _ fun k _ => (((hM.integrable (τ n (k+1))).sub
      (hM.integrable (τ n k))).const_mul (c (τ n k).val)))
  have hPi (n : ℕ) : Integrable (P n) μ :=
    (integrable_finsetSum _ fun k _ => (hM.integrable (τ n k)).mul_const (dc n k)).sub hI
  have hEi : Integrable E μ := (((hM.integrable t).const_mul (c t.val)).sub
    ((hM.integrable s).const_mul (c s.val))).sub (((hN.integrable t).sub (hN.integrable s)).add hI)
  have hAll := (hLimL.add hLf).add (heLim.const_mul (D*(t.val-s.val)))
  have hZero : (∫ w, |E w| ∂μ) = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [zero_add,mul_zero] using hAll) fun n => ?_) (integral_nonneg (fun _ => abs_nonneg _))
    let c₀ := D*(t.val-s.val)
    let ub (w : Ω) := |L n w|+|P n w|+c₀*e n w
    have hUb : Integrable ub μ := ((hLi n).abs.add (hPi n).abs).add ((hei n).const_mul c₀)
    have hPoint (w : Ω) : |E w| ≤ ub w := by
      change |E w| ≤ |L n w|+|P n w|+c₀*e n w
      rw [hE n w]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans_eq (by rw [abs_neg])) (hQ n w))
    calc
      _ ≤ ∫ w, ub w ∂μ := integral_mono hEi.abs hUb hPoint
      _ = (∫ w, |L n w|+|P n w| ∂μ)+(∫ w, c₀*e n w ∂μ) :=
        integral_add ((hLi n).abs.add (hPi n).abs) ((hei n).const_mul c₀)
      _ = ((∫ w, |L n w| ∂μ)+(∫ w, |P n w| ∂μ))+(∫ w, c₀*e n w ∂μ) :=
        congrArg (fun r : ℝ => r+(∫ w, c₀*e n w ∂μ)) (integral_add (hLi n).abs (hPi n).abs)
      _ = _ := by rw [integral_const_mul]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hEi.abs).mp hZero] with w hw
  exact sub_eq_zero.mp (abs_eq_zero.mp hw)

end LSV
