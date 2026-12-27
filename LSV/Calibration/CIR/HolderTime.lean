/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.HolderPair

/-!
# Contribution of the actual price flux integrated over a time interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B m : ℝ}
namespace Frequency
variable (F : Frequency)

theorem modIntegral (ha : Admissible F.mass F.velocity s a)
    (hr : Fine r) (ht : t ∈ slab r) :
    (∫ x, flux (coefficient F.mass F.velocity a) (density F.mass a) (t,x) *
      grad (F.probe r) (t,x)) = F.modTotal a r t := by
  have he : ContinuousOn (fun x => F.modulated (t,x)*grad (F.probe r) (t,x)) prices :=
    ((F.modulated_cont hr).mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have hg : ContinuousOn (fun x => grad background (t,x)*F.probe r (t,x)) prices :=
    (background_grad.mul (F.probe_smooth hr.1).continuous.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨slab_time hr ht,hx⟩)
  have hf : ContinuousOn (fun x => background (t,x)*grad (F.probe r) (t,x)) prices :=
    (background_cont.mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨slab_time hr ht,hx⟩)
  have hi := he.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hj := hg.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hu := hf.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := prices) (fun x hx =>
    by rw [F.grad_zero hr.1 (fun h => hx h.2),mul_zero]),modTotal]
  unfold modPair
  rw [integral_sub (hi.const_mul _) hj,sub_eq_add_neg,← F.background_parts hr (slab_time hr ht),
    ← integral_add (hi.const_mul _) hu]
  apply integral_congr_ae
  rw [prices,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [F.modulated_flux ha hr ht (abs_lt.mpr hx)]
  ring

theorem modTerm (ha : Admissible F.mass F.velocity s a)
    (hν : ν ∈ Ioo (0:ℝ) 1) (hr : Fine r) (m : ℝ) :
    priceTerm (coefficient F.mass F.velocity a) (density F.mass a) (F.sectionLaw ν r) m =
      Layer.size ν (F.width r)/2 * ∫ t in slab r, t^m*F.modTotal a r t := by
  let G := flux (coefficient F.mass F.velocity a) (density F.mass a)
  have he (t : ℝ) : (∫ x, G (t,x)*deriv (fun z => log (mean (F.sectionLaw ν r) (t,z))) x) =
      -(Layer.size ν (F.width r)) * ∫ x, G (t,x)*grad (F.probe r) (t,x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [(F.log_deriv hν hr t x).deriv]
    ring
  let H := fun t => t^m * ∫ x, G (t,x)*grad (F.probe r) (t,x)
  have hz (t : ℝ) (ht : t ∉ slab r) : H t = 0 := by
    have hu (x : ℝ) := F.grad_zero (x := x) (t := t) hr.1 (fun h => ht h.1)
    simp [H,hu]
  have hs : slab r ⊆ Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [(slab_time hr ht).1],by linarith [(slab_time hr ht).2]⟩
  have hi : (∫ t in Icc (0:ℝ) 1, H t) = ∫ t in slab r, t^m*F.modTotal a r t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hz t (mt (@hs t) ht)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact setIntegral_congr_fun isCompact_Icc.measurableSet
      fun t ht => congrArg (t^m * ·) (F.modIntegral ha hr ht)
  rw [← hi,priceTerm]
  unfold G at he
  simp_rw [he, mul_left_comm (_ ^ m) (-Layer.size ν (F.width r))]
  rw [integral_const_mul]
  unfold H G
  ring

theorem modTotal_integrable (a : ℝ) (hr : Fine r) (m : ℝ) :
    IntegrableOn (fun t => t^m*F.modTotal a r t) (slab r) := by
  have hh : ContinuousOn (fun z : Pt => z.1^m*F.modPair a r z) (slab r ×ˢ prices) :=
    (continuousOn_fst.rpow_const (fun z hz => Or.inl (show z.1 ≠ 0 by
      linarith [(slab_clock hr hz.1).1]))).mul (F.modPair_cont a hr)
  have hi := hh.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  have hu : Integrable (fun t => ∫ x in prices, t^m*F.modPair a r (t,x))
      (volume.restrict (slab r)) := hi.integral_prod_left
  simpa only [integral_const_mul,IntegrableOn,modTotal] using hu

theorem modTime (ha : 0 < a) (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hc : 0 ≤ B) (hB : ∀ z ∈ box, |grad background z| ≤ B)
    (hr : Fine r) (hm : 0 ≤ m) :
    F.gain a m*r^F.b/F.width r * r - 2*r*(4*a*F.debit K+2*B) ≤
      ∫ t in slab r, t^m * F.modTotal a r t := by
  let A := F.gain a m*r^F.b/F.width r
  let C := 4*a*F.debit K+2*B
  have hp := hr.1
  have hd := (F.width_small hr).1
  have hl := F.debit_nonneg hk
  have hc' : 0 ≤ C := by unfold C; positivity
  have hi := (window_smooth r).continuous.continuousOn.integrableOn_compact (μ := volume)
    (show IsCompact (slab r) from isCompact_Icc)
  have : IsFiniteMeasure (volume.restrict (slab r)) := by unfold slab; infer_instance
  have hh : ∀ᵐ t ∂volume.restrict (slab r), A*window r t-C ≤ t^m * F.modTotal a r t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (slab r) from measurableSet_Icc)] with t ht
    have hu := (slab_clock hr ht).1
    have ht₀ : 0 < t := by linarith
    have ht₁ : t ≤ 1 := by linarith [(slab_time hr ht).2]
    have hw : 0 ≤ window r t := (cut_range _).1
    apply le_trans _ (mul_le_mul_of_nonneg_left (F.modTotal_lower ha hk hK hB hr ht)
      (by positivity : 0 ≤ t^m))
    rw [mul_sub]
    apply sub_le_sub _ (mul_le_of_le_one_left hc' (Real.rpow_le_one ht₀.le ht₁ hm))
    have hg : A * window r t = (1/2:ℝ)^m * (a*r^F.b/(2*3^F.m*F.width r) * window r t) := by
      unfold A gain
      ring
    rw [hg]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by norm_num) hu.le hm) (by positivity)
  have hu := integral_mono_ae ((hi.const_mul A).sub (integrable_const C))
    (F.modTotal_integrable a hr m) hh
  have hv : volume.real (slab r) = 2*r := by
    rw [slab,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (hi.const_mul A) (integrable_const C),integral_const_mul,
    setIntegral_const,hv,smul_eq_mul] at hu
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (window_lower hp)
    (div_pos (mul_pos (F.gain_pos ha m) (pow_pos hp _)) hd).le) le_rfl).trans hu


end Frequency
end Wave
end
end LSV.Calibration.CIR
