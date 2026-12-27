/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualNorming

/-!
# Taking the norming limit over finite cosine tests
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

variable {V : Flow} {q : ℝ}

theorem compare (h : p.HolderConjugate q) (hb : Bdd f) (hf : Continuous f)
    (ha : Bdd (frozen a)) {c D : ℝ} (hc : 0 < c) (hB : 0 < B)
    (HH : ∀ {V F}, Profile a V F → (∫ z in domain, f z*F z) ≤ D+B*moment domain F q)
    (hε : 0 < ε) :
    c*moment domain f p - ε*(∫ z in domain, |f z|) ≤
      D + B*((2:ℝ)^q*(c^q*moment domain f p + ε^q*(∫ _ in domain, (1:ℝ)))) := by
  obtain ⟨V,F,hv,hk⟩ := approximate ha (norming f hf (holderConjugate_iff.mp h).1 c) hε
  have hi := on_compact (power_bdd hb h.pos.le) domain_compact
  have hj := on_compact (absolute hb) domain_compact
  have hu := on_compact (Bdd.const 1) domain_compact
  have he := on_compact (power_bdd hv.bounded h.symm.pos.le) domain_compact
  have hp := on_compact (hb.mul hv.bounded) domain_compact
  have hx := ae_restrict_mem (μ := volume) domain_compact.measurableSet
  have hh (z : Pt) (hz : z ∈ domain) := near_test h (x := f z) (y := F z) hc.le (hk ⟨z,hz⟩)
  have hlo := integral_mono_ae ((hi.const_mul c).sub (hj.const_mul ε)) hp
    (hx.mono fun z hz => (hh z hz).1)
  have hhi := integral_mono_ae he
    (((hi.const_mul (c^q)).fun_add (hu.const_mul (ε^q))).const_mul ((2:ℝ)^q))
    (hx.mono fun z hz => by simpa only [mul_one] using (hh z hz).2)
  simp only [Pi.sub_apply] at hlo
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at hlo
  rw [integral_const_mul,integral_add (hi.const_mul _) (hu.const_mul _),integral_const_mul,
    integral_const_mul] at hhi
  exact hlo.trans ((HH hv).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhi hB.le)))

theorem norm_limit (h : p.HolderConjugate q) (hb : Bdd f) (hf : Continuous f)
    (ha : Bdd (frozen a)) {c D : ℝ} (hc : 0 < c) (hB : 0 < B)
    (HH : ∀ {V F}, Profile a V F → (∫ z in domain, f z*F z) ≤ D+B*moment domain F q) :
    c*moment domain f p ≤ D + B*(2:ℝ)^q*c^q*moment domain f p := by
  let l (e : ℝ) := c*moment domain f p - e*(∫ z in domain, |f z|)
  let r (e : ℝ) := D+B*((2:ℝ)^q*(c^q*moment domain f p + e^q*(∫ _ in domain, (1:ℝ))))
  have hl : Continuous l := by unfold l; fun_prop
  have hr : Continuous r := by
    have hh := Real.continuous_rpow_const h.symm.pos.le
    exact continuous_const.add (continuous_const.mul (continuous_const.mul
      (continuous_const.add (hh.mul continuous_const))))
  have he : l ≤ᶠ[𝓝[>] 0] r := (eventually_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0).mono
    fun _ hu => compare h hb hf ha hc hB HH hu
  have hz : l 0 ≤ r 0 := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt.tendsto) (hr.continuousWithinAt.tendsto) he
  simpa [l,r,zero_rpow h.symm.pos.ne',mul_assoc] using hz

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
