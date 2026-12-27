/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveModulus
import LSV.Calibration.CIR.TaylorDates

/-!
# Algebra of spatially differentiable fields with uniform Hölder derivatives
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


def Derivative (f g : Field) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ x, HasDerivAt (fun y => f (t,y)) (g (t,x)) x

structure Regular (s : ℝ) (f : Field) : Prop where
  value : Modulus s f
  slope : ∃ g, Derivative f g ∧ Modulus s g

theorem Derivative.lip (h : Derivative f g) (hg : Sup g) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ x y, |f (t,x)-f (t,y)| ≤ B*|x-y| := by
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨B,hB,fun t ht x y => ?_⟩
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (h t ht z).hasDerivWithinAt) (fun z _ => hb t ht z) (mem_univ y) (mem_univ x)

theorem regular (hs : s ∈ Icc (0:ℝ) 1) (hf : Sup f) (h : Derivative f g)
    (hg : Modulus s g) : Regular s f := by
  obtain ⟨B,hB,hb⟩ := h.lip hg.bound
  exact ⟨modulus_of_lip hf hs.2 hB hb hs.1,g,h,hg⟩

theorem Regular.time (s : ℝ) (k : ℝ → ℝ) (h : Sup (fun z => k z.1)) :
    Regular s (fun z => k z.1) :=
  ⟨Modulus.constant s h (fun _ _ _ => rfl),fun _ => 0,
    fun t _ x => hasDerivAt_const x (k t),Modulus.const s 0⟩

theorem Regular.const (s a : ℝ) : Regular s (fun _ => a) :=
  Regular.time s (fun _ => a) (Modulus.const s a).bound

theorem Regular.add (hf : Regular s f) (hg : Regular s g) :
    Regular s (fun z => f z+g z) := by
  obtain ⟨d,hd,hm⟩ := hf.slope
  obtain ⟨e,he,hn⟩ := hg.slope
  exact ⟨hf.value.add hg.value,_,fun t ht x => (hd t ht x).add (he t ht x),hm.add hn⟩

theorem Regular.mul (hf : Regular s f) (hg : Regular s g) :
    Regular s (fun z => f z*g z) := by
  obtain ⟨d,hd,hm⟩ := hf.slope
  obtain ⟨e,he,hn⟩ := hg.slope
  exact ⟨hf.value.mul hg.value,_,fun t ht x => (hd t ht x).mul (he t ht x),
    (hm.mul hg.value).add (hf.value.mul hn)⟩

theorem Regular.neg (hf : Regular s f) : Regular s (fun z => -f z) := by
  simpa only [neg_one_mul] using (Regular.const s (-1)).mul hf

theorem Regular.sub (hf : Regular s f) (hg : Regular s g) :
    Regular s (fun z => f z-g z) := hf.add hg.neg

theorem Regular.inv (hf : Regular s f) (ha : 0 < a)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, a ≤ f (t,x)) : Regular s (fun z => (f z)⁻¹) := by
  obtain ⟨d,hd,hm⟩ := hf.slope
  have hh := hf.value.inv ha h
  refine ⟨hh,_,?_,(((Modulus.const s (-1)).mul hm).mul hh).mul hh⟩
  intro t ht x
  have hx := (hd t ht x).inv (ha.trans_le (h t ht x)).ne'
  convert hx using 1
  ring

theorem Regular.holder (hf : Regular s f) : Morrey.SpatialHolder 1 f s := by
  obtain ⟨d,hd,_,B,hB,hb⟩ := hf.slope
  refine ⟨B,hB,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨fun x => d (t,x),hd _ (Ioc_subset_Icc_self ht),hb _ (Ioc_subset_Icc_self ht)⟩

theorem Regular.elliptic (hf : Regular s f) (hm : Measurable f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, f (t,x) ∈ Icc (1/3:ℝ) 3) : Nonempty (Elliptic f 1) := by
  obtain ⟨g,hd,hg⟩ := hf.slope
  obtain ⟨K,hK,hk⟩ := hd.lip hg.bound
  refine ⟨⟨1/3,3,⟨K,hK⟩,by norm_num,hm,h,fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩⟩
  rw [Real.dist_eq,Real.dist_eq]
  exact hk _ ht x y

end Wave
end
end LSV.Calibration.CIR
