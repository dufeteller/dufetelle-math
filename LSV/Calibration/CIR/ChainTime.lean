/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainCone

/-!
# Testing the homogeneous time derivative of an absolutely continuous pair
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

variable {φ α β : ℝ → ℝ} {p q : ℝ × ℝ}


abbrev spanTime (c d : ℝ) := volume.restrict (Icc c d)

structure Trace (a b c d : ℝ) (P Q D G : ℝ → ℝ) : Prop where
  reps : ∃ f g, AbsolutelyContinuousOnInterval f c d ∧ AbsolutelyContinuousOnInterval g c d ∧
    (∀ t ∈ uIcc c d, (f t,g t) ∈ cone a b) ∧
    ∀ᵐ t ∂spanTime c d, f t = P t ∧ g t = Q t ∧ 0 < Q t ∧
      P t/Q t ∈ Icc a b ∧ HasDerivAt f (D t) t ∧ HasDerivAt g (G t) t

structure TimeTest (c d : ℝ) (ψ η : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval ψ c d
  dt : ∀ᵐ t ∂spanTime c d, HasDerivAt ψ (η t) t
  left : ψ c = 0
  right : ψ d = 0

theorem Trace.integrate {P Q D G ψ η : ℝ → ℝ} (ht : Trace a b c d P Q D G)
    (hs : Shape a b L φ α β) (hcd : c ≤ d) (hp : TimeTest c d ψ η) :
    (∫ t, ((η t * α (P t/Q t))*P t + (ψ t * α (P t/Q t))*D t) +
      ((η t * β (P t/Q t))*Q t + (ψ t * β (P t/Q t))*G t) ∂spanTime c d) = 0 := by
  obtain ⟨f,g,hf,hg,he,ha⟩ := ht.reps
  have hc := hp.ac.fun_mul (hs.ac hf hg he)
  have hz : (∫ t, deriv (fun s => ψ s * lift φ (f s,g s)) t ∂spanTime c d) = 0 := by
    rw [spanTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd,
      hc.integral_deriv_eq_sub,hp.left,hp.right,zero_mul,zero_mul,sub_zero]
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [ha,hp.dt] with t ht hu
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ht
  rw [← h1] at h4
  rw [← h2] at h3 h4
  have hw := (hu.fun_mul (hs.derivative h5 h6 h3 h4)).deriv
  rw [hw,← h1,← h2,hs.db _ h4,lift]
  field_simp
  ring

end Chain

end
end LSV.Calibration.CIR
