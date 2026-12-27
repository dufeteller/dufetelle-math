/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveRegular

/-!
# Spatial bounds on smooth perturbations supported in a fixed price interval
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


def grad (f : Field) : Field := fun z => fderiv ℝ f z (0,1)

structure Local (f : Field) (r : ℝ) : Prop where
  smooth : ∀ z : Pt, z.1 ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ f z
  support : ∀ t ∈ Icc (0:ℝ) 1, tsupport (fun x => f (t,x)) ⊆ Icc (-r) r

namespace Local

theorem sup (h : Local f r) : Sup f := by
  let E := Icc (0:ℝ) 1 ×ˢ Icc (-r) r
  have hc : ContinuousOn f E := fun z hz => (h.smooth z hz.1).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,fun t ht x => ?_⟩
  by_cases hx : x ∈ Icc (-r) r
  · exact (Real.norm_eq_abs _).symm.le.trans ((hB (t,x) ⟨ht,hx⟩).trans (le_max_left _ _))
  have hz : f (t,x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => f (t,x)) (mt (@h.support t ht x) hx)
  rw [hz,abs_zero]
  exact le_max_right _ _

theorem derivative (h : Local f r) : Derivative f (grad f) := by
  intro t ht x
  have hd := ((h.smooth (t,x) ht).differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

theorem next (h : Local f r) : Local (grad f) r := by
  refine ⟨fun z hz => ((h.smooth z hz).fderiv_right (by simp)).clm_apply contDiffAt_const,?_⟩
  intro t ht
  have he : (fun x => grad f (t,x)) = deriv (fun x => f (t,x)) :=
    funext fun x => (h.derivative t ht x).deriv.symm
  rw [he]
  exact tsupport_deriv_subset.trans (h.support t ht)

theorem regularity (h : Local f r) (hs : s ∈ Icc (0:ℝ) 1) : Regular s f := by
  obtain ⟨K,hK,hk⟩ := h.next.derivative.lip h.next.next.sup
  exact regular hs h.sup h.derivative (modulus_of_lip h.next.sup hs.2 hK hk hs.1)

end Local

def space (k : ℝ → ℝ) : Field := fun z => k z.2
def reciprocal (k : ℝ → ℝ) : Field := fun z => k z.2 / base z

theorem space_regular {k : ℝ → ℝ} (hc : ContDiff ℝ ∞ k) (hk : tsupport k ⊆ Icc (-r) r)
    (hs : s ∈ Icc (0:ℝ) 1) : Regular s (space k) :=
  Local.regularity (r := r) ⟨fun _ _ => (hc.comp contDiff_snd).contDiffAt,fun _ _ => hk⟩ hs

theorem reciprocal_regular {k : ℝ → ℝ} (hc : ContDiff ℝ ∞ k) (hk : tsupport k ⊆ Icc (-r) r)
    (hs : s ∈ Icc (0:ℝ) 1) : Regular s (reciprocal k) := by
  apply Local.regularity (r := r) _ hs
  refine ⟨fun z hz => (hc.comp contDiff_snd).contDiffAt.div (base_smooth hz.1)
    (base_pos hz.1 _).ne',fun t _ => closure_minimal ?_ isClosed_Icc⟩
  intro x hx
  exact hk (subset_tsupport _ (fun h => hx (by simp [reciprocal,h])))

end Wave
end
end LSV.Calibration.CIR
