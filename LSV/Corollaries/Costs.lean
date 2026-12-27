/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Sections

/-!
# From scalar growth orders to the two inequalities of the interval theorem
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

variable {d : Model} {P : Potential d} {J : Sections d d.eta} {a v i : ℝ}

def weight (P : Potential d) (w : Point) := P.R (w.1,w.2.2)

theorem weight_one (P : Potential d) (w : Point) (hw : w ∈ d.domain) : 1 ≤ weight P w :=
  (P.one_le hw.1 hw.2).trans (P.upper _ hw.1 _ hw.2)

theorem domain_measurable (d : Model) : MeasurableSet d.domain :=
  (measurable_fst measurableSet_Icc).inter
    ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)

/-- The set S only restricts estimates involving derivatives. -/
structure Costs (P : Potential d) (J : Sections d d.eta) (a v i : ℝ) where
  S : Set Point
  subset : S ⊆ d.domain
  full : ∀ᵐ w ∂volume.restrict d.domain, w ∈ S
  na : 0 ≤ a
  nv : 0 ≤ v
  ni : 0 ≤ i
  drift : Rate d.domain (weight P) d.b 0
  diff : Rate d.domain (weight P) d.eta 0
  inv : Rate d.domain (weight P) (fun w => (d.eta w)⁻¹) a
  variance : Rate d.domain (weight P) d.V v
  reciprocal : Rate d.domain (weight P) (fun w => (d.V w)⁻¹) i
  price : Rate S (weight P) J.l 0
  factor : Rate S (weight P) J.sy a
  mixed : Rate S (weight P) J.k a

namespace Costs
variable (H : Costs P J a v i)
include H

theorem drift_cost : Rate H.S (weight P) J.dirs.drift a := by
  apply (((H.drift.left H.inv).restrict H.subset).sub H.factor).mono
  intro w hw
  rw [J.drift (H.subset hw)]

theorem mixed_cost : Rate H.S (weight P) J.dirs.mixed a := by
  apply H.mixed.mono
  intro w hw
  rw [J.mixed (H.subset hw)]

theorem power_bound {β : ℝ} (hb : 1 < β) (ha : a*(2*β) < 1)
    (hv : v*β+i*β < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, ∀ z ∈ d.I,
      (d.eta (t,x,y))^(-2*β) + (d.V (t,x,y) / d.V (t,x,z))^β ≤
        B*(P.R (t,y) + P.R (t,z)) := by
  have hp : 0 < β := by linarith
  have hη (w : Point) (h : w ∈ d.domain) : 0 < d.eta w := d.eta_pos _ h.1 _ _ h.2
  have hV (w : Point) (h : w ∈ d.domain) : 0 < d.V w := d.V_pos _ h.1 _ _ h.2
  obtain ⟨C,hC,hc⟩ := (H.inv.power (by positivity : 0 ≤ 2*β)
    (fun w hw => (inv_pos.mpr (hη w hw)).le)).linear ha (weight_one P)
  obtain ⟨B,hB,hb'⟩ := (H.variance.power hp.le (fun w hw => (hV w hw).le)).pair
    (H.reciprocal.power hp.le (fun w hw => (inv_pos.mpr (hV w hw)).le))
    (mul_nonneg H.nv hp.le) (mul_nonneg H.ni hp.le) hv (weight_one P) (weight_one P)
  refine ⟨C+B,by positivity,fun t ht x y hy z hz => ?_⟩
  have hw : (t,x,y) ∈ d.domain := ⟨ht,hy⟩
  have hu : (t,x,z) ∈ d.domain := ⟨ht,hz⟩
  rw [add_mul,neg_mul,rpow_neg (hη _ hw).le,← Real.inv_rpow (hη _ hw).le,
    div_eq_mul_inv (d.V _),Real.mul_rpow (hV _ hw).le (inv_pos.mpr (hV _ hu)).le]
  exact add_le_add ((hc _ hw).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (P.R_pos ht hz).le) hC.le)) (hb' _ hw _ hu)

theorem entropy_bound {h : ℝ} (hh : 1 < h) (ha : a+a < 1) (hv : v+i < 1) :
    ∃ C : ℝ, 0 < C ∧
    (∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I, ∀ z ∈ d.I,
      (|d.b (t,x,y)| + d.eta (t,x,y)^2)^h ≤ C*(P.R (t,y) + P.R (t,z))) ∧
    ∀ᵐ w ∂volume.restrict d.domain, ∀ z ∈ d.I,
      (|d.b w| + d.eta w^2)^h + J.dirs.drift w^2 + J.dirs.mixed w^2 +
        d.V w / d.V (w.1,w.2.1,z)*J.dirs.l w^2 ≤ C*(P.R (w.1,w.2.2) + P.R (w.1,z)) := by
  have hs : ∀ w ∈ H.S, 1 ≤ weight P w := fun w hw => weight_one P _ (H.subset hw)
  obtain ⟨C,hC,hc⟩ := ((H.drift.abs.add H.diff.sq0).power0 (by linarith : 0 ≤ h)
    (fun _ _ => by positivity)).linear zero_lt_one (weight_one P)
  obtain ⟨D,hD,hd⟩ := (H.drift_cost.sq.add H.mixed_cost.sq).linear ha hs
  obtain ⟨E,hE,he⟩ := ((H.variance.restrict H.subset).right H.price.sq0).pair
    H.reciprocal H.nv H.ni hv hs (weight_one P)
  refine ⟨C+D+E,by positivity,?_,?_⟩
  · intro t ht x y hy z hz
    have hu := P.R_pos ht hz
    exact (hc (t,x,y) ⟨ht,hy⟩).trans (mul_le_mul (by linarith)
      (le_add_of_nonneg_right hu.le) (P.R_pos ht hy).le (by positivity))
  filter_upwards [H.full] with w hw
  intro z hz
  have h₁ := H.subset hw
  have h₂ : (w.1,w.2.1,z) ∈ d.domain := ⟨h₁.1,hz⟩
  rw [show d.V w / d.V (w.1,w.2.1,z)*J.dirs.l w^2 =
    d.V w * J.l w^2 * (d.V (w.1,w.2.1,z))⁻¹ by
      change d.V w / _ * J.l w^2 = _
      rw [div_eq_mul_inv]; ring,add_mul,add_mul,add_assoc _ (J.dirs.drift w^2)]
  have hp := (P.R_pos h₁.1 hz).le
  exact add_le_add (add_le_add
    ((hc w h₁).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) hC.le))
    ((hd w hw).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) hD.le)))
    (he w hw _ h₂)

theorem assemble (h : ℝ) (M : WithTop ℝ) (hh : 1 < h) (hM : ↑h < M)
    (ha : a+a < 1) (hv : v+i < 1)
    (range : ∀ β : ℝ, 1 < β → (β : WithTop ℝ) < M →
      a*(2*β) < 1 ∧ v*β+i*β < 1) :
    ∃ B : Bounds P J.dirs, B.betaMax = M := by
  obtain ⟨C,hC,hg,he⟩ := H.entropy_bound hh ha hv
  exact ⟨⟨h,M,hh,hM,C,hC,hg,he,fun β hb hm =>
    H.power_bound hb (range β hb hm).1 (range β hb hm).2⟩,rfl⟩

end Costs

end
end LSV.Interval.Corollaries
