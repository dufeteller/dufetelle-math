/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Weak lower semicontinuity at the full, unabsorbed entropy production. -/

open Filter
open scoped Topology InnerProductSpace

namespace LSV

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A weakly convergent Hilbert field can be tested against a strongly
convergent field, provided its norms are uniformly bounded. -/
theorem weak_strong_inner_tendsto {l : Filter ι} {u w : ι → H} {U W : H} {B : ℝ}
    (hu : ∀ F : H, Tendsto (fun n => ⟪u n,F⟫_ℝ) l (𝓝 ⟪U,F⟫_ℝ))
    (hw : Tendsto w l (𝓝 W)) (hB : ∀ᶠ n in l, ‖u n‖ ≤ B) :
    Tendsto (fun n => ⟪u n,w n⟫_ℝ) l (𝓝 ⟪U,W⟫_ℝ) := by
  have he : Tendsto (fun n => ⟪u n,w n-W⟫_ℝ) l (𝓝 0) := by
    have hw' : Tendsto (fun n => ‖w n-W‖) l (𝓝 0) := by
      simpa only [sub_self,norm_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hw)
    have hb : Tendsto (fun n => B*‖w n-W‖) l (𝓝 0) := by
      simpa only [mul_zero] using hw'.const_mul B
    apply squeeze_zero_norm' _ hb
    filter_upwards [hB] with n hn
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hs := (hu W).add he
  simpa only [inner_sub_right,add_sub_cancel,add_zero] using hs

/-- Two weakly convergent square fields give the lower-semicontinuity
estimate needed for the decomposition
((A+ρB)^2+(1-ρ^2)B^2), with a nonnegative test incorporated in the fields. -/
theorem full_entropy_weak_lower_bound {l : Filter ι} {u v : ι → H} {U V : H}
    (hu : ∀ F : H, Tendsto (fun n => ⟪u n,F⟫_ℝ) l (𝓝 ⟪U,F⟫_ℝ))
    (hv : ∀ F : H, Tendsto (fun n => ⟪v n,F⟫_ℝ) l (𝓝 ⟪V,F⟫_ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖U‖^2+‖V‖^2-ε ≤ ‖u n‖^2+‖v n‖^2 := by
  have h := (hu U).add (hv V)
  simp only [real_inner_self_eq_norm_sq] at h
  have he := h.eventually (lt_mem_nhds (show ‖U‖^2+‖V‖^2-ε/2 < ‖U‖^2+‖V‖^2 by linarith))
  filter_upwards [he] with n hn
  have hp := sq_nonneg ‖u n-U‖
  have hq := sq_nonneg ‖v n-V‖
  rw [norm_sub_sq_real] at hp hq
  linarith

/-- The order passage for the weighted inequality. In an application to
the Fourier curve the initial entropy term is part of the linear term,
and the two strongly tested source pairings are on the right. -/
theorem full_entropy_passage {l : Filter ι} [l.NeBot]
    {F S : ι → ℝ} {a b : ℝ} {u v : ι → H} {U V : H}
    (hF : Tendsto F l (𝓝 a)) (hS : Tendsto S l (𝓝 b))
    (hu : ∀ Z : H, Tendsto (fun n => ⟪u n,Z⟫_ℝ) l (𝓝 ⟪U,Z⟫_ℝ))
    (hv : ∀ Z : H, Tendsto (fun n => ⟪v n,Z⟫_ℝ) l (𝓝 ⟪V,Z⟫_ℝ))
    (h : ∀ᶠ n in l, F n+(‖u n‖^2+‖v n‖^2)/2 ≤ S n) :
    a+(‖U‖^2+‖V‖^2)/2 ≤ b := by
  by_contra! hbad
  let ε := (a+(‖U‖^2+‖V‖^2)/2-b)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have he := full_entropy_weak_lower_bound hu hv ε hε
  have hk := (hS.sub hF).eventually (gt_mem_nhds (show b-a < b-a+ε by linarith))
  obtain ⟨n,hn,hk,hl⟩ := (he.and (hk.and h)).exists
  dsimp only [ε] at hn hk
  linarith

end LSV
