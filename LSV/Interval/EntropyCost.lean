/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorParts

/-!
# Absorbing the time derivative of the entropy scale

For any positive share of the factor dissipation, twice time times
conditional entropy costs at most this share and a fixed multiple
of the R moment. The estimate does not grow at the initial time.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Bounds.inverse_factor (B : Bounds P D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ, ∀ y ∈ d.I,
      ((d.eta (t,x,y))⁻¹)^2 ≤ C * P.R (t,y) := by
  obtain ⟨K,hK,h⟩ := B.powers B.h B.one_lt B.lt_max
  refine ⟨1+2*K,by positivity,fun t ht x y hy => ?_⟩
  let u := d.eta (t,x,y)
  have hu : 0 < u := d.eta_pos _ ht _ _ hy
  have he : ((u⁻¹)^2) ^ B.h = u^(-2*B.h) := by
    rw [Real.rpow_mul hu.le,Real.rpow_neg hu.le,Real.rpow_two,inv_pow]
  have hv := d.V_pos t ht x y hy
  have hh := h t ht x y hy y hy
  rw [div_self hv.ne',Real.one_rpow] at hh
  have hR := (P.one_le ht hy).trans (P.upper t ht y hy)
  change (u⁻¹)^2 ≤ _
  rcases le_total ((u⁻¹)^2) 1 with h' | h'
  · refine (h'.trans hR).trans (le_mul_of_one_le_left (P.R_pos ht hy).le ?_)
    linarith
  refine (Real.self_le_rpow_of_one_le h' B.one_lt.le).trans ?_
  rw [he]
  change d.eta (t,x,y)^(-2*B.h) ≤ _
  linarith

private theorem entropy_young {ε u t : ℝ} (hε : 0 < ε) (hu : 0 < u) (g : ℝ) :
    2*t*|g| ≤ ε*t^2*(u*g)^2 + ε⁻¹*(u⁻¹)^2 := by
  have hh := div_nonneg (sq_nonneg (ε*t*u*|g| - u⁻¹)) hε.le
  have he : (ε*t*u*|g| - u⁻¹)^2 / ε = ε*t^2*(u*g)^2 + ε⁻¹*(u⁻¹)^2 - 2*t*|g| := by
    rw [sub_sq, mul_pow (ε*t*u),sq_abs]
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ hh)

theorem Bounds.entropy_cost (B : Bounds P D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → InteriorTest d),
      A.test = (fun i => (φ i).bounded) → ∀ (v : ι → ℝ) (x : ℝ),
      2*A.t*(A.fibre v x).entropy ≤
        ε*A.t^2*(∫ y, (d.eta (A.t,x,y) * A.factorScore φ v x y)^2 ∂(A.fibre v x).law) +
          C * (∫ y, P.R (A.t,y) ∂(A.fibre v x).law) := by
  obtain ⟨K,hK,h⟩ := B.inverse_factor
  refine ⟨ε⁻¹ * K,by positivity,fun ι _ A φ hφ v x => ?_⟩
  let F := A.fibre v x
  let g := A.factorScore φ v x
  have he := (B.basic_growth A.ht x).2.2.1
  have hg := A.factorScore_slow φ v x
  have hi := F.integrable_slow (he.mul hg).sq
  have hR : Integrable (fun y => P.R (A.t,y)) F.law := F.integrable_R
  have hb := A.entropy_estimate φ hφ v x
  have hu := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) A.ht.1)
  refine hu.trans ?_
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hR.const_mul _)]
  apply integral_mono_ae ((F.integrable_slow hg).abs.const_mul _)
    ((hi.const_mul _).add (hR.const_mul _))
  filter_upwards [F.supported] with y hy
  refine (entropy_young (t := A.t) hε (d.eta_pos _ A.ht x y hy) (g y)).trans ?_
  simp only [Pi.add_apply, mul_assoc ε⁻¹]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h _ A.ht x y hy)
    (inv_pos.mpr hε).le) _

end
end LSV.Interval
