/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalNorm

/-!
# Transport of both Sobolev norms to every compact positive variance interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.V5
noncomputable section


open LSV.Interval (Point Cylinder)
open scoped ContDiff
namespace CIRLoading
namespace Change

variable {g : ℝ} {κ : Measure ℝ} [SFinite κ]

variable {f D : Point → ℝ} {w : ℝ → ℝ} {p r : ℝ}


/-- For p = r this records Lʳ in both variables. For p = 1 it also
records the Lʳ norm in time of each spatial L¹ norm. -/
def Regular (κ : Measure ℝ) (p r : ℝ) (f : Point → ℝ) : Prop :=
  Mixed κ p r f ∧ ∃ x y : Point → ℝ, Mixed κ p r x ∧ Mixed κ p r y ∧
    ∀ᵐ t ∂κ, HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => x (t,z)) (1,0) ∧
      HasWeakDirectionalDerivative (fun z => f (t,z)) (fun z => y (t,z)) (0,1)

theorem mapping (hg : 0 < g) (hw : Weight w) (h : Regular κ p r f) (hp : 1 ≤ p) :
    Regular κ p r (mapped hg w f) := by
  obtain ⟨hf,x,y,hx,hy,hd⟩ := h
  have hp₀ := one_pos.trans_le hp
  have ha := Mixed.mapping hg hw hf hp₀
  have hi := Mixed.mapping hg hw hx hp₀
  have hj : Mixed κ p r (mapped hg (vertical g w) y + mapped hg (vertical g (deriv w)) f) :=
    (Mixed.mapping hg (hw.inverse g) hy hp₀).sum
      (Mixed.mapping hg (hw.derivative.inverse g) hf hp₀)
  refine ⟨ha,_,_,hi,hj,?_⟩
  filter_upwards [hd,ha.local_slice hp,hi.local_slice hp,hj.local_slice hp] with t ht hu hv hz
  exact ⟨horizontal_weak hg hw ht.1 hu hv,vertical_weak hg hw ht.2 hu hz⟩

theorem original {d : Interval.Model} {δ : ℝ} (hr : 1 < r)
    (hf : Measurable f) (hi : Integrable f (d.slab δ)) (h : Interval.Sobolev d f δ r) :
    Regular (d.late δ) r r (fun z => f z^(1/r)) ∧ Regular (d.late δ) 1 r f := by
  obtain ⟨gx,dx,hgx,hdx,_,hxi,hxd,hxt,hx⟩ := h.price
  obtain ⟨gy,dy,hgy,hdy,_,hyi,hyd,hyt,hy⟩ := h.factor
  refine ⟨⟨⟨hf.pow_const _,h.root,fun he => (hr.ne he.symm).elim⟩,gx,gy,
    ⟨hgx,hxi,fun he => (hr.ne he.symm).elim⟩,⟨hgy,hyi,fun he => (hr.ne he.symm).elim⟩,
    (hx.and hy).mono fun _ he => ⟨he.1.1,he.2.1⟩⟩,
    ⟨hf,by simpa using memLp_one_iff_integrable.mpr hi,fun _ => h.mass⟩,dx,dy,
    ⟨hdx,by simpa using memLp_one_iff_integrable.mpr hxd,fun _ => hxt⟩,
    ⟨hdy,by simpa using memLp_one_iff_integrable.mpr hyd,fun _ => hyt⟩,
    (hx.and hy).mono fun _ he => ⟨he.1.2.2.2,he.2.2.2.2⟩⟩

/-- Extensions on the full plane must agree with the specified density and its root
on the entire vertical strip, without restricting the price. -/
def LocalSobolev (κ : Measure ℝ) (r : ℝ) (q : Point → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ U V : Point → ℝ, Regular κ r r U ∧ Regular κ 1 r V ∧
      ∀ z : Point, z.2.2 ∈ Icc a b → U z = q z^(1/r) ∧ V z = q z

theorem transport (hg : 0 < g) {d : Interval.Model} {δ : ℝ} (hr : 1 < r)
    (hf : Measurable f) (hi : Integrable f (d.slab δ)) (hn : ∀ z, 0 ≤ f z)
    (h : Interval.Sobolev d f δ r) :
    LocalSobolev (d.late δ) r (density hg f) := by
  obtain ⟨hu,hv⟩ := original hr hf hi h
  intro a b ha hb
  obtain ⟨u,hw,he⟩ := strip hg ha hb (1/r)
  obtain ⟨v,hz,hk⟩ := strip hg ha hb 1
  refine ⟨_,_,mapping hg hw hu hr.le,mapping hg hz hv le_rfl,?_⟩
  intro z h
  simp only [mapped,density,he _ h,hk _ h,rpow_one,mul_rpow (nonneg g _) (hn _),and_self]

end Change
end CIRLoading

end
end LSV.Calibration.V5
