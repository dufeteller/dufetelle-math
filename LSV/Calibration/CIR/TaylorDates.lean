/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyPrice

/-!
# Common dates for the spatial Hölder hypothesis
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}


def SmoothDate (f : Field) (s L t : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ x, HasDerivAt (fun y => f (t,y)) (g x) x) ∧
    ∀ x y, |g x-g y| ≤ L*|x-y|^s

def SpatialHolder (T : ℝ) (f : Field) (s : ℝ) : Prop :=
  ∃ L ≥ 0, ∀ᵐ t ∂volume.restrict (Ioc 0 T), SmoothDate f s L t

theorem SmoothDate.taylor (h : SmoothDate f s L t) (hL : 0 ≤ L) (hs : 0 < s) (x : ℝ) :
    ∃ l, ∀ y, |f (t,y)-f (t,x)-l*(y-x)| ≤ L*|x-y|^s*|x-y| := by
  obtain ⟨g,hd,hh⟩ := h
  refine ⟨g x,fun y => ?_⟩
  let F (z : ℝ) := f (t,z)-g x*z
  have hF (z : ℝ) : HasDerivAt F (g z-g x) z := by
    simpa only [F,Pi.sub_def,mul_one] using (hd z).sub ((hasDerivAt_id' z).const_mul (g x))
  have hb (z : ℝ) (hz : z ∈ Icc (x-|x-y|) (x+|x-y|)) : ‖g z-g x‖ ≤ L*|x-y|^s := by
    rw [Real.norm_eq_abs]
    refine (hh z x).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) ?_ hs.le) hL)
    exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hx : x ∈ Icc (x-|x-y|) (x+|x-y|) :=
    ⟨sub_le_self _ (abs_nonneg _), le_add_of_nonneg_right (abs_nonneg _)⟩
  have hy : y ∈ Icc (x-|x-y|) (x+|x-y|) :=
    ⟨by linarith [le_abs_self (x-y)],by linarith [neg_le_abs (x-y)]⟩
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hF z).hasDerivWithinAt) hb hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y x] at he
  rwa [show f (t,y)-f (t,x)-g x*(y-x) = F y-F x by unfold F; ring]

theorem uniform_representative (H : Elliptic f T) (hl : 0 ≤ L)
    (hh : ∀ᵐ t ∂volume.restrict (Ioc 0 T), SmoothDate f s L t) :
    ∃ (g : Field) (G : Elliptic g T), H.SameBounds G ∧
      (∀ t, SmoothDate g s L t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x, g (t,x) = f (t,x)) ∧
      ∀ Q, PriceEquation f T Q → PriceEquation g T Q := by
  classical
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioc).mp hh))
  let E := Ioc 0 T \ N
  let g : Field := fun z => if z.1 ∈ E then f z else H.lo
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x, g (t,x) = f (t,x) := by
    have hu : ∀ᵐ t ∂volume,t ∉ N := by simpa [ae_iff] using hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hu] with t ht ht'
      using fun x => ite_eq_left (show t ∈ E from ⟨ht,ht'⟩)
  refine ⟨g,⟨H.lo,H.hi,H.K,H.positive,H.measurable.ite
    ((measurableSet_Ioc.diff hm).preimage measurable_fst) measurable_const,?_,?_⟩,⟨rfl,rfl,rfl⟩,?_,he,?_⟩
  · intro t ht x
    by_cases h : t ∈ E
    · simpa only [g,ite_eq_left h] using H.bounds _ ht x
    simp only [g,ite_eq_right h]
    exact ⟨le_rfl,(H.bounds _ ht x).1.trans (H.bounds _ ht x).2⟩
  · intro t ht
    by_cases h : t ∈ E
    · simpa only [g,ite_eq_left h] using H.lip t ht
    simpa only [g,ite_eq_right h] using (LipschitzWith.const H.lo).weaken (show 0 ≤ H.K from bot_le)
  · intro t
    by_cases h : t ∈ E
    · have h' : SmoothDate f s L t := by
        by_contra hf
        exact h.2 (hn fun hi => hf (hi h.1))
      simpa only [SmoothDate,g,ite_eq_left h] using h'
    simp only [SmoothDate,g,ite_eq_right h]
    refine ⟨fun _ => 0,fun _ => hasDerivAt_const _ _,fun x y => ?_⟩
    rw [sub_self,abs_zero]
    positivity
  intro Q hQ
  refine ⟨hQ.1,fun k hc hk t ht => ?_⟩
  rw [hQ.2 k hc hk t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  filter_upwards [ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) he]
    with v hv
  simp only [hv]

theorem representative (H : Elliptic f T) (h : SpatialHolder T f s) :
    ∃ (g : Field) (_ : Elliptic g T) (L : ℝ), 0 ≤ L ∧
      (∀ t, SmoothDate g s L t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x, g (t,x) = f (t,x)) ∧
      ∀ Q, PriceEquation f T Q → PriceEquation g T Q := by
  obtain ⟨L,hl,hh⟩ := h
  obtain ⟨g,G,_,hg,he,hq⟩ := uniform_representative H hl hh
  exact ⟨g,G,L,hl,hg,he,hq⟩

end Morrey

end
end LSV.Calibration.CIR
