/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualDensity

/-!
# Reducing space-time norms to the active half-period
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


theorem full_line (hf : Bdd f) (hr : repeats f) (he : ∀ t x, |f (t,-x)| = |f (t,x)|)
    (hp : 0 < p) (t : ℝ) :
    (∫ x in space 1, |f (t,x)|^p) = 8*∫ x in half, |f (t,x)|^p := by
  let g (x : ℝ) := |f (t,x)|^p
  have hg : Function.Periodic g (1/2) := fun x => congrArg (fun u : ℝ => |u|^p) (hr t x)
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := by
    have : IsFiniteMeasure (volume.restrict (uIcc x y)) := by unfold uIcc; infer_instance
    exact (show IntegrableOn g (uIcc x y) from
      (power_bdd hf hp.le).integrable (p := fun s => (t,s)) (by fun_prop)).intervalIntegrable
  have hh := hg.intervalIntegral_add_zsmul_eq 4 (-1) hi
  rw [hg.intervalIntegral_add_eq (-1) (-(1/4)),show -(1/4:ℝ)+1/2=1/4 by norm_num,
    show (-1:ℝ)+(4:ℤ) • (1/2:ℝ)=1 by norm_num,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1/4)) 0) (hi 0 (1/4))] at hh
  have hx : (∫ x in -(1/4:ℝ)..0, g x) = ∫ x in (0:ℝ)..1/4, g x := by
    have hu := intervalIntegral.integral_comp_neg (a := 0) (b := 1/4) g
    simp only [neg_zero,g,he] at hu
    exact hu.symm
  rw [hx,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4),zsmul_eq_mul] at hh
  rw [space,half,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  change (∫ x in Ioc (-1) 1, g x) = 8*∫ x in Ioc 0 (1/4), g x
  norm_num at hh
  linarith

theorem full_norm (hf : Bdd f) (hr : repeats f) (he : ∀ t x, |f (t,-x)| = |f (t,x)|)
    (hs : early f) (hp : 0 < p) :
    moment (box 1) f p = 8*moment domain f p := by
  have hi := power_bdd hf hp.le
  have hx : (∫ w in time 1 ×ˢ half, |f w|^p) = moment domain f p := by
    let S := time 1 ×ˢ half
    have hu : domain ⊆ S := prod_mono (Icc_subset_Icc_left (by norm_num)) Subset.rfl
    have h : (fun w => |f w|^p) =ᵐ[volume.restrict S] domain.indicator (fun w => |f w|^p) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc.prod
        measurableSet_Icc)] with w hw
      by_cases hh : w ∈ domain
      · rw [indicator_of_mem hh]
      have ht : w.1 < -(1/16:ℝ) := lt_of_not_ge fun h => hh ⟨⟨h,hw.1.2⟩,hw.2⟩
      rw [indicator_of_notMem hh,show f w = 0 from hs _ hw.1 ht _,abs_zero,zero_rpow hp.ne']
    rw [integral_congr_ae h,setIntegral_indicator domain_compact.measurableSet,
      inter_eq_right.mpr hu]
    rfl
  rw [← hx,moment]
  have h₁ : IntegrableOn (fun w => |f w|^p) (box 1) (volume.prod volume) := hi.on_box 1
  have h₂ : IntegrableOn (fun w => |f w|^p) (time 1 ×ˢ half) (volume.prod volume) :=
    on_compact hi (isCompact_Icc.prod isCompact_Icc)
  erw [setIntegral_prod _ h₁,setIntegral_prod _ h₂,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (full_line hf hr he hp))

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
