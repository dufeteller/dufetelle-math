/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery

/-! Reconstruction of a continuous energy representative from its
absolutely continuous Fourier coefficients. -/

open Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- A summable bound on the squared coefficients gives a continuous
Hilbert-space representative of the continuous modes. -/
theorem continuousOn_hilbert_of_modes {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (S : Set ℝ) (u : ι → ℝ → ℂ) (B : ι → ℝ)
    (hB : Summable B) (hU : ∀ i, ContinuousOn (u i) S)
    (hb : ∀ t ∈ S, ∀ i, ‖u i t‖^2≤B i) :
    ∃ U : ℝ → H, ContinuousOn U S ∧ ∀ t ∈ S, ∀ i, ⟪b i,U t⟫_ℂ=u i t := by
  classical
  have hm (t : ℝ) (ht : t∈S) : Memℓp (fun i => u i t) 2 := by
    refine memℓp_gen ?_
    have hs := hB.of_nonneg_of_le (fun i => sq_nonneg ‖u i t‖) (hb t ht)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs
  let L : ℝ → lp (fun _ : ι => ℂ) 2 := fun t => if ht : t∈S then ⟨_,hm t ht⟩ else 0
  let U := fun t => b.repr.symm (L t)
  have he (t : ℝ) (ht : t∈S) (i : ι) : ⟪b i,U t⟫_ℂ=u i t := by
    rw [← b.repr_apply_apply]
    change b.repr (b.repr.symm (L t)) i = _
    rw [b.repr.apply_symm_apply]
    rw [show L t = ⟨_,hm t ht⟩ by simp [L,ht]]
  have hn (t s : ℝ) (ht : t∈S) (hs : s∈S) :
      ‖U t-U s‖^2=∑' i, ‖u i t-u i s‖^2 := by
    have hh := lp.norm_rpow_eq_tsum (p := (2:ℝ≥0∞)) (by norm_num) (b.repr (U t-U s))
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr.norm_map] at hh
    rw [hh]
    apply tsum_congr
    intro i
    rw [b.repr_apply_apply,inner_sub_right,he t ht i,he s hs i]
  refine ⟨U,?_,he⟩
  intro t ht
  change Tendsto U (𝓝[S] t) (𝓝 (U t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmem : ∀ᶠ s in 𝓝[S] t, s∈S := self_mem_nhdsWithin
  have hlim : Tendsto (fun s => ∑' i, ‖u i s-u i t‖^2) (𝓝[S] t) (𝓝 0) := by
    have hh := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[S] t)
      (f := fun s i => ‖u i s-u i t‖^2) (g := fun _ => (0:ℝ)) (hB.mul_left 4)
      (fun i => by
        have hi : Tendsto (u i) (𝓝[S] t) (𝓝 (u i t)) := hU i t ht
        have h := hi.sub (tendsto_const_nhds (x := u i t))
        simpa only [Pi.sub_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2)
      (hmem.mono (fun s (hs : s∈S) i => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i s) (u i t)) 2
        nlinarith only [h₁,hb s hs i,hb t ht i,sq_nonneg (‖u i s‖-‖u i t‖)]))
    simpa only [tsum_zero] using hh
  have hnlim : Tendsto (fun s => ‖U s-U t‖^2) (𝓝[S] t) (𝓝 0) :=
    hlim.congr' (hmem.mono (fun s hs => (hn s t hs ht).symm))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnlim
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsqrt

end LSV
