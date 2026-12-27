/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.HighDifferences

/-!
# Testing the gradient using only the centered flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


structure Probe where
  k : ℝ → ℝ
  l : ℝ → ℝ
  p : ℝ → ℝ
  dk : ∀ x, HasDerivAt k (l x) x
  dl : ∀ x, HasDerivAt l (p x) x
  cp : Continuous p
  left : k (-1) = 0 ∧ l (-1) = 0
  right : k 1 = 0 ∧ l 1 = 0

theorem Probe.ck (P : Probe) : Continuous P.k := continuous_iff_continuousAt.mpr fun x =>
  (P.dk x).continuousAt

theorem Probe.cl (P : Probe) : Continuous P.l := continuous_iff_continuousAt.mpr fun x =>
  (P.dl x).continuousAt

def Probe.sub (P Q : Probe) : Probe where
  k x := P.k x-Q.k x
  l x := P.l x-Q.l x
  p x := P.p x-Q.p x
  dk x := (P.dk x).sub (Q.dk x)
  dl x := (P.dl x).sub (Q.dl x)
  cp := P.cp.sub Q.cp
  left := by simp [P.left,Q.left]
  right := by simp [P.right,Q.right]

theorem probe_parts {u v f g : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (v x) x)
    (hf : ∀ x, HasDerivAt f (g x) x) (hv : Continuous v) (hg : Continuous g)
    (hl : u (-1) = 0) (hr : u 1 = 0) :
    (∫ x in space 1, u x * g x) = -(∫ x in space 1, v x * f x) := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -1) (b := 1) (fun x _ => hu x) (fun x _ => hf x)
    (hv.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [hr,hl,zero_mul,zero_mul,sub_zero,zero_sub] at he
  rw [space,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact he

def pair (k : ℝ → ℝ) (f : Field) (t : ℝ) := ∫ x in space 1, k x * f (t,x)

def drift (U : Flow) (a : ℝ → ℝ) (b : ℝ) : Field := fun z => U.v z - a z.1*b

theorem Flow.cu (U : Flow) (t : ℝ) : Continuous (fun x => U.u (t,x)) :=
  continuous_iff_continuousAt.mpr fun x => (U.dx t x).continuousAt

theorem Flow.cv (U : Flow) (t : ℝ) : Continuous (fun x => U.v (t,x)) :=
  continuous_iff_continuousAt.mpr fun x => (U.dv t x).continuousAt

theorem Flow.cx (U : Flow) (b t : ℝ) : Continuous (fun x => centered b U.g (t,x)) :=
  (U.cg.comp (continuous_const.prodMk continuous_id)).sub continuous_const

theorem Flow.integrated (U : Flow) {t : ℝ} (ht : t ∈ time 1) {k : ℝ → ℝ} (hk : Continuous k) :
    pair k U.u 0 - pair k U.u t = ∫ s in Icc t 0, pair k U.p s := by
  let G (z : ℝ × ℝ) := k z.2 * U.p z
  have hi : IntegrableOn G (Icc t 0 ×ˢ space 1) (volume.prod volume) :=
    (U.bp.integrable_weight (hk.comp continuous_snd) 1).mono_set
      (prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  unfold pair
  erw [← integral_sub ((hk.mul (U.cu 0)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))
    ((hk.mul (U.cu t)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))]
  refine Eq.trans ?_ (integral_prod G hi)
  rw [integral_prod_symm G hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change k x * U.u (0,x) - k x * U.u (t,x) = ∫ s in Icc t 0, k x * U.p (s,x)
  rw [← mul_sub,U.dt _ ht _ ⟨by norm_num,le_rfl⟩ x,integral_const_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.2]

theorem Flow.pairing (U : Flow) (a : ℝ → ℝ) (b : ℝ) (P : Probe)
    {t : ℝ} (ht : t ∈ time 1) :
    pair P.k (centered b U.g) 0 - pair P.k (centered b U.g) t =
      ∫ s in Icc t 0, pair P.p (drift U a b) s := by
  have he (s : ℝ) : pair P.k (centered b U.g) s =
      -(pair P.l U.u s - ∫ x in space 1, P.l x * (x*b)) := by
    have h := probe_parts P.dk
      (fun x => (U.dx s x).sub ((hasDerivAt_id' x).mul_const b)) P.cl
      ((U.cg.comp (continuous_const.prodMk continuous_id)).sub (continuous_const.mul continuous_const))
      P.left.1 P.right.1
    unfold pair
    erw [← integral_sub ((P.cl.mul (U.cu s)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))
      ((P.cl.mul (continuous_id'.mul continuous_const)).integrableOn_Icc (a := -1) (b := 1) (μ := volume))]
    simpa only [centered,one_mul,Pi.sub_apply,mul_sub,id_eq,Pi.mul_apply,space] using h
  rw [he,he,neg_sub_neg,sub_sub_sub_cancel_right,← neg_sub,U.integrated ht P.cl,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h := probe_parts P.dl (fun x => (U.dv s x).sub_const (a s*b)) P.cp (U.cp s)
    P.left.2 P.right.2
  exact neg_eq_iff_eq_neg.mpr h

end
end LSV.Calibration.V5.Parabolic
