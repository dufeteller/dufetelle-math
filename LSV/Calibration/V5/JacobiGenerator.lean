/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiOrders

/-!
# Both singular terms in the Jacobi Lyapunov inequality
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace Jacobi

namespace Orders
variable {H : Inputs} (O : Orders H) {t x y z p q : ℝ}


theorem left (hy : y ∈ I H) :
    H.κ*(H.θ-y)*first O.p (L H y)+H.σ^2*J H y/2*second O.p (L H y)+
      O.c*loss O.p (L H y) ≤ O.p*H.κ*L H y^(-O.p) := by
  have h := estimate H O.hp O.smallLeft (lower H hy)
  rw [show L H H.θ-L H y = H.θ-y by unfold L;ring,
    show width H-L H y = R H y by linarith [sum H y]] at h
  exact h

theorem right (hy : y ∈ I H) :
    -(H.κ*(H.θ-y))*first O.q (R H y)+H.σ^2*J H y/2*second O.q (R H y)+
      O.e*loss O.q (R H y) ≤ O.q*H.κ*R H y^(-O.q) := by
  have h := estimate H O.hq O.smallRight (upper H hy)
  rw [show H.κ*(R H H.θ-R H y) = -(H.κ*(H.θ-y)) by unfold R;ring,
    show width H-R H y = L H y by linarith [sum H y],mul_comm (R H y) (L H y)] at h
  exact h

theorem left_le (hy : y ∈ I H) : L H y^(-O.p) ≤ O.U y := by
  have := upper H hy
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem right_le (hy : y ∈ I H) : R H y^(-O.q) ≤ O.U y := by
  have := lower H hy
  exact le_add_of_nonneg_left (by positivity)

theorem generator (hy : y ∈ I H) :
    H.κ*(H.θ-y)*O.Uy y+(H.σ*√(J H y))^2/2*O.Uyy y+O.budget y ≤ O.cost*O.U y := by
  rw [mul_pow,sq_sqrt (J_pos H hy).le]
  unfold Uy Uyy budget cost
  linarith only [O.left hy,O.right hy,
    mul_le_mul_of_nonneg_left (O.left_le hy) (mul_pos O.hp H.hk).le,
    mul_le_mul_of_nonneg_left (O.right_le hy) (mul_pos O.hq H.hk).le]

theorem deriv₁ (hy : y ∈ I H) : HasDerivAt O.U (O.Uy y) y := by
  have hl : HasDerivAt (L H) 1 y := (hasDerivAt_id' y).sub_const _
  have hr : HasDerivAt (R H) (-1) y := (hasDerivAt_id' y).const_sub _
  convert ((hl.rpow_const (p := -O.p) (Or.inl (lower H hy).ne')).const_add 1).add
    (hr.rpow_const (p := -O.q) (Or.inl (upper H hy).ne')) using 1
  · rfl
  unfold Uy first
  ring

theorem deriv₂ (hy : y ∈ I H) : HasDerivAt O.Uy (O.Uyy y) y := by
  have hl : HasDerivAt (L H) 1 y := (hasDerivAt_id' y).sub_const _
  have hr : HasDerivAt (R H) (-1) y := (hasDerivAt_id' y).const_sub _
  convert ((hl.rpow_const (p := -O.p-1) (Or.inl (lower H hy).ne')).const_mul (-O.p)).sub
    ((hr.rpow_const (p := -O.q-1) (Or.inl (upper H hy).ne')).const_mul (-O.q)) using 1
  · rfl
  unfold Uyy second
  ring

theorem proper (N : ℝ) : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I H ∧
    ∀ y ∈ I H, O.U y ≤ N → y ∈ K := by
  let M := max 1 N
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hl : 0 < (M^(1/O.p))⁻¹ := by positivity
  have hr : 0 < (M^(1/O.q))⁻¹ := by positivity
  have hb {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (hu : z^(-p) ≤ M) :
      (M^(1/p))⁻¹ ≤ z := by
    have hh : z⁻¹^p ≤ M := by rw [Real.inv_rpow hz.le,← rpow_neg hz.le]; exact hu
    simpa only [inv_inv] using (inv_le_inv₀ (by positivity : 0 < M^(1/p)) (inv_pos.mpr hz)).mpr
      (Series.root_le (inv_pos.mpr hz) hp hh)
  refine ⟨Icc (H.lo+(M^(1/O.p))⁻¹) (H.hi-(M^(1/O.q))⁻¹),isCompact_Icc,
    fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩,?_⟩
  intro y hy hu
  have hm' : O.U y ≤ M := hu.trans (le_max_right _ _)
  have ha := hb O.hp (lower H hy) ((O.left_le hy).trans hm')
  have hd := hb O.hq (upper H hy) ((O.right_le hy).trans hm')
  unfold L at ha
  unfold R at hd
  constructor <;> linarith

end Orders

end Jacobi


end
end LSV.Calibration.V5
