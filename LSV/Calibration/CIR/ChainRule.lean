/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainConvergence

/-!
# Distributional chain rule for homogeneous functions of two masses
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_pos radius_le)
variable {P Q B S E U F G R J ψ η : Field} {α β φ : ℝ → ℝ}


def rate (F R : Field) (n : ℕ) :=
  smear (scalarScaledBump (radius n)) R - smear (deriv (scalarScaledBump (radius n))) F

/-- Spatially tested continuity equations. The time representatives can be chosen
separately for every spatial test and may both vanish at exceptional times. -/
structure Equations (a b c d : ℝ) (P Q B F G R J : Field) : Prop where
  data : Data a b c d P Q B
  first : Terms c d P F R
  second : Terms c d Q G J
  dt : ∀ n : ℕ, ∀ᵐ y : ℝ, Trace a b c d
    (fun t => smear (scalarScaledBump (radius n)) P (t,y))
    (fun t => smear (scalarScaledBump (radius n)) Q (t,y))
    (fun t => rate F R n (t,y)) (fun t => rate G J n (t,y))

theorem side_form (ψ η : Field) (α : ℝ → ℝ) (P Q U F R : Field) (n : ℕ) (z : ℝ × ℝ) :
    let k := scalarScaledBump (radius n)
    let w := α (smear k P z/smear k Q z)
    side ψ η α P Q U F R n z = η z*w*smear k U z + ψ z*w*rate F R n z := by
  simp only [side,mass,flux,pair,coeff,avg,smear,Pi.add_apply,Pi.sub_apply,rate,mul_sub]

theorem Equations.chain (H : Equations a b c d P Q B F G R J)
    (hcd : c ≤ d) (hK : 0 < K) (W : Budget c d K B S E F) (W' : Budget c d K B S E G)
    (hs : Shape a b M φ α β)
    (ht : ∀ᵐ y : ℝ, TimeTest c d (fun t => ψ (t,y)) (fun t => η (t,y)))
    (ha : Probe a b c d K L ψ α) (ha' : Probe a b c d K L η α)
    (hb : Probe a b c d K δ ψ β) (hb' : Probe a b c d K δ η β) :
    action c d K ψ η α B P F R + action c d K ψ η β B Q G J = 0 := by
  obtain ⟨hi,hl⟩ := H.data.side_limit ha ha' hK H.first W
  obtain ⟨hj,hm⟩ := H.data.side_limit hb hb' hK H.second W'
  refine tendsto_nhds_unique (hl.add hm) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n => Eq.symm ?_
  dsimp only
  rw [← integral_add (hi n) (hj n)]
  have he := (hi n).add (hj n)
  rw [show (∫ z, side ψ η α P Q P F R n z + side ψ η β P Q Q G J n z ∂area c d) =
    (∫ y, ∫ t, side ψ η α P Q P F R n (t,y) + side ψ η β P Q Q G J n (t,y) ∂spanTime c d)
    from integral_prod_symm _ he]
  rw [← MeasureTheory.integral_zero ℝ ℝ]
  apply integral_congr_ae
  filter_upwards [H.dt n,ht] with y hy hty
  simp_rw [side_form]
  exact hy.integrate hs hcd hty

end Chain

end
end LSV.Calibration.CIR
