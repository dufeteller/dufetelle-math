/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogMollifier

/-!
# Parameter differentiation of a spatial average on compact sets
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}


variable {G : ℝ × ℝ → ℝ} {t : ℝ}

theorem slice_cont (hc : ContinuousOn Q (slab I)) (ht : t ∈ I) : Continuous (row Q t) :=
  continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun x : ℝ => (t,x)) univ (slab I) from fun _ _ => ht))

theorem differentiate (hn : N ≠ 0) (hr : 0 < r) (hi : IsOpen I) (ht : t ∈ I)
    (hc : ContinuousOn Q (slab I)) (hg : ContinuousOn G (slab I))
    (hd : ∀ u ∈ I, ∀ y, HasDerivAt (fun v => Q (v,y)) (G (u,y)) u) :
    HasDerivAt (fun u => ∫ y, kernel N r y * Q (u,y))
      (∫ y, kernel N r y * G (t,y)) t := by
  let k := kernel N r
  let R := ball r 0
  have he (f : ℝ → ℝ) : (∫ y, kernel N r y * f y) = (∫ y in R, k y*f y) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [show kernel N r y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (support hn hr h)),
      zero_mul]
  simp_rw [he (fun y => Q (_,y)),he (fun y => G (t,y))]
  obtain ⟨a,b,_,hab,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hi.mem_nhds ht)
  have hk : Continuous k := (kernel_smooth _ _).continuous
  have hR : IsCompact R := isCompact_Icc
  have hm : ContinuousOn (fun z : ℝ × ℝ => k z.2*G z) (Icc a b ×ˢ R) :=
    (hk.comp continuous_snd).continuousOn.mul (hg.mono (fun _ hz => hs hz.1))
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hR).exists_bound_of_continuousOn hm
  have h₀ (s : ℝ) (hu : s ∈ I) : Continuous (fun y => k y*Q (s,y)) :=
    hk.mul (slice_cont hc hu)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => k y*Q (u,y)) (F' := fun u y => k y*G (u,y))
    (bound := fun _ => C) (μ := volume.restrict R) hab
    (Eventually.mono hab fun u hu => (h₀ u (hs hu)).aestronglyMeasurable)
    ((h₀ t ht).continuousOn.integrableOn_compact hR)
    (hk.mul (slice_cont hg ht)).aestronglyMeasurable
    ((ae_restrict_mem hR.measurableSet).mono fun y hy u hu => hC (u,y) ⟨hu,hy⟩)
    (continuous_const.continuousOn.integrableOn_compact hR)
    (ae_of_all _ fun y u hu => (hd u (hs hu) y).const_mul _)).2

theorem smooth_directions (hn : N ≠ 0) (hr : 0 < r)
    (hi : IsOpen I) (hq : ContDiffOn ℝ ∞ Q (slab I)) (hz : z ∈ slab I) :
    time (smoothMass N Q r) z = mix N r (row (time Q) z.1) z.2 ∧
    price (smoothMass N Q r) z = mix N r (row (price Q) z.1) z.2 := by
  have ho : IsOpen (slab I) := hi.preimage continuous_fst
  have hc := (mass_smooth hn hr hi hq).contDiffAt (ho.mem_nhds hz)
  have hg := hq.continuousOn_fderiv_of_isOpen ho (by simp)
  have h₁ : ContinuousOn (time Q) (slab I) := hg.clm_apply continuousOn_const
  have h₂ : ContinuousOn (price Q) (slab I) := hg.clm_apply continuousOn_const
  constructor
  · rw [← (ht hc).deriv]
    simp only [smoothMass,mix_shift,row]
    let F := fun w : ℝ × ℝ => (w.1,z.2-w.2)
    have hF : ContinuousOn F (slab I) := by unfold F; fun_prop
    have hm : MapsTo F (slab I) (slab I) := fun _ h => h
    exact (differentiate hn hr hi hz (hq.continuousOn.comp hF hm)
      (h₁.comp hF hm) (fun u hu y => ht (hq.contDiffAt
        (ho.mem_nhds (show F (u,y) ∈ slab I from hu))))).deriv
  rw [← (hx hc).deriv]
  simp only [smoothMass,mix_shift,row]
  let F := fun w : ℝ × ℝ => (z.1,w.1-w.2)
  have hF : ContinuousOn F (slab univ) := by unfold F; fun_prop
  have hm : MapsTo F (slab univ) (slab I) := fun _ _ => hz
  apply HasDerivAt.deriv
  apply differentiate hn hr isOpen_univ (mem_univ _) (hq.continuousOn.comp hF hm)
    (h₂.comp hF hm)
  intro u _ y
  have hd := hx (hq.contDiffAt (ho.mem_nhds (show (z.1,u-y) ∈ slab I from hz)))
  simpa only [Function.comp_def,mul_one] using!
    hd.comp u ((hasDerivAt_id' u).sub_const y)

end LogApprox
end
end LSV.Calibration.CIR
