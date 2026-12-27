/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyRatios

/-!
# Summing the coordinate energies to control the common vector of ratios
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {f : ι → ℝ → ℝ} {g u v : ℝ → ℝ} {h : ℝ → ι → ℝ}
  {A : ℝ → (ι → ℝ) → ℝ} {C : ℝ} {s E : ℝ → ℝ}

structure Energy (K : ℝ) (h : ℝ → ι → ℝ) (s E : ℝ → ℝ) : Prop where
  sc : ContinuousOn s (box K)
  sp : ∀ x ∈ box K, s x ∈ Ioc 0 1
  ep : ∀ z, 0 ≤ E z
  ei : Integrable E
  inc : ∀ x ∈ box K, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ z, |z-x| ≤ 2*δ →
    s x * ‖h z-h x‖^2 ≤ 2*δ*near E δ x


theorem combined [Nonempty ι] {e : ι → ℝ → ℝ}
    (H : ∀ i, Chain.Energy K (fun x => h x i) s (e i)) :
    Energy K h s (fun z => ∑ i, e i z) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(H i₀).sc,(H i₀).sp,fun z => Finset.sum_nonneg fun i _ => (H i).ep z,
    integrable_finsetSum _ (fun i _ => (H i).ei),?_⟩
  intro x hx δ hd z hz
  let e' := fun t => ∑ i, e i t
  have hp := (H i₀).sp x hx
  have hd' := hd.1
  have hi : Integrable e' := integrable_finsetSum _ fun i _ => (H i).ei
  have ha (t) : 0 ≤ e' t := Finset.sum_nonneg fun i _ => (H i).ep t
  have hu := near_nonneg ha δ x
  rw [mul_comm,← le_div_iff₀ hp.1]
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq
    (sq_sqrt (show 0 ≤ 2*δ*near e' δ x/s x from div_nonneg (by positivity) hp.1.le))
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hp.1,mul_comm]
  apply ((H i).inc x hx δ hd z hz).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (t : ℝ) : e i t ≤ e' t :=
    Finset.single_le_sum (f := fun j => e j t) (fun j _ => (H j).ep t) (Finset.mem_univ _)
  let A := {w : ℝ | |w-x| ≤ 2*δ}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  exact integral_mono (((H i).ei).indicator hm) (hi.indicator hm)
    (fun t => by split <;> first | exact he t | exact le_rfl)

end Chain.Many
end
end LSV.Calibration.CIR
