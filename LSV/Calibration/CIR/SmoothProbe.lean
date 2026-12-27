/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootEnergy

/-!
# Every smooth compact test of the open cylinder is an admissible probe
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)
open scoped ContDiff

def Market.interior (D : Market) : Set Cylinder :=
  (Ioo 0 D.T ×ˢ univ) ×ˢ Ioi 0

theorem Interior.of_compact {D : Market} {f : Cylinder → ℝ} (hc : Continuous f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ D.interior) :
    Interior D f := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  refine ⟨hc.measurable,⟨C,fun z => hC z⟩,?_⟩
  rcases (tsupport f).eq_empty_or_nonempty with h|h
  · exact ⟨D.T,D.T,D.pos,le_rfl,le_rfl,(subset_tsupport f).trans (by simp [h])⟩
  have hh : IsCompact (tsupport f) := hk
  let a (z : Cylinder) := min z.1.1 z.2
  obtain ⟨u,hu,hl⟩ := hh.exists_isMinOn h
    (show ContinuousOn a _ from ((continuous_fst.comp continuous_fst).min continuous_snd).continuousOn)
  let b (z : Cylinder) := max |z.1.2| z.2
  obtain ⟨v,hv,hr⟩ := hh.exists_isMaxOn h
    (show ContinuousOn b _ from ((continuous_snd.comp continuous_fst).abs.max continuous_snd).continuousOn)
  have ht := hs hu
  have ha : 0 < a u := lt_min ht.1.1.1 ht.2
  have hb : a u ≤ b v := (min_le_right _ _).trans ((le_max_right _ _).trans (hr hu))
  refine ⟨a u,b v,ha,(min_le_left _ _).trans ht.1.1.2.le,hb,(subset_tsupport f).trans ?_⟩
  intro z hz
  have hx : |z.1.2| ≤ b v := (le_max_left _ _).trans (hr hz)
  exact ⟨⟨⟨(hl hz).trans (min_le_left _ _),(hs hz).1.1.2.le⟩,abs_le.mp hx⟩,
    (hl hz).trans (min_le_right _ _),(le_max_right _ _).trans (hr hz)⟩

def Axis.direction : Axis → Cylinder
  | .price => ((0,1),0)
  | .factor => ((0,0),1)

def Probe.smooth {D : Market} (i : Axis) {f : Cylinder → ℝ} (hc : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ D.interior) : Probe D i where
  f := f
  df z := fderiv ℝ f z i.direction
  left := Interior.of_compact hc.continuous hk hs
  right := Interior.of_compact ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hk.fderiv_apply ℝ i.direction) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  derivative := by
    intro t x y _
    have hd := (hc.differentiable (by simp) ((t.val,x),y)).hasFDerivAt
    cases i
    · have h : HasDerivAt (fun z : ℝ => ((t.val,z),y)) ((0,1),0) x :=
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
      exact hd.comp_hasDerivAt x h
    have h : HasDerivAt (fun z : ℝ => ((t.val,x),z)) ((0,0),1) y :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact hd.comp_hasDerivAt y h


end
end LSV.Calibration.CIR
