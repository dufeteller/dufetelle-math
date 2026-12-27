/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EntropyRootConvergence
import LSV.StrongExistence.FullEntropyLimit

/-! Weak testing of the actual signed Fourier scores with sampled real
multipliers, including the two squares of the full entropy form. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem L2_inner_mul_real {c u v : X → ℝ} (hc : MemLp c ∞ μ)
    (huLp : MemLp u 2 μ) (hvLp : MemLp v 2 μ) :
    ⟪(hc.mul (r := 2) huLp).toLp (fun x => c x*u x), hvLp.toLp v⟫_ℝ =
      ⟪huLp.toLp u,(hc.mul (r := 2) hvLp).toLp (fun x => c x*v x)⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hc.mul (r := 2) huLp).coeFn_toLp, huLp.coeFn_toLp,
    (hc.mul (r := 2) hvLp).coeFn_toLp, hvLp.coeFn_toLp] with x hcu hu hcv hv
  change ((hc.mul (r := 2) huLp).toLp (fun x => c x*u x)) x = c x*u x at hcu
  change ((hc.mul (r := 2) hvLp).toLp (fun x => c x*v x)) x = c x*v x at hcv
  rw [hcu,hu,hcv,hv]
  rw [Real.inner_apply,Real.inner_apply]
  ring

/-- Bounded sampled scalar multipliers preserve weak (L^2) convergence
of a bounded family, using the same filter for every term. -/
theorem weak_L2_mul_bounded_ae {l : Filter ℕ} (hl : l ≤ atTop)
    (c u : ℕ → X → ℝ) (C U : X → ℝ)
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hC : AEStronglyMeasurable C μ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hU : MemLp U 2 μ)
    (B R : ℝ)
    (hcb : ∀ n, ∀ᵐ x ∂μ, |c n x| ≤ B) (hCb : ∀ᵐ x ∂μ, |C x| ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 (C x)))
    (hub : ∀ᶠ n in l, ‖(hu n).toLp (u n)‖ ≤ R)
    (hw : ∀ v : Lp ℝ 2 μ, Tendsto (fun n => ⟪(hu n).toLp (u n),v⟫_ℝ) l (𝓝 ⟪hU.toLp U,v⟫_ℝ)) :
    let hc₂ := fun n => memLp_top_of_bound (hc n) B (by simpa only [Real.norm_eq_abs] using hcb n)
    let hC₂ := memLp_top_of_bound hC B (by simpa only [Real.norm_eq_abs] using hCb)
    ∀ v : Lp ℝ 2 μ, Tendsto (fun n => ⟪((hc₂ n).mul (r := 2) (hu n)).toLp (fun x => c n x*u n x),v⟫_ℝ) l
      (𝓝 ⟪(hC₂.mul (r := 2) hU).toLp (fun x => C x*U x),v⟫_ℝ) := by
  intro hc₂ hC₂ v
  have hv := Lp.memLp v
  have hs := tendsto_L2_mul_bounded_ae c (fun _ => (v : X → ℝ)) C v hc hC
    (fun _ => hv) hv B hcb hCb hae tendsto_const_nhds
  have he := weak_strong_inner_tendsto hw (hs.mono_left hl) hub
  simpa only [← L2_inner_mul_real (hc₂ _) (hu _) hv, ← L2_inner_mul_real hC₂ hU hv,
    Lp.toLp_coeFn] using he


/-- The nonnegative time-weighted full production is the sum of two
(L^2) squared norms. The norms are evaluated on the genuine fields. -/
theorem full_entropy_quadratic_as_L2_norms (A B ρ ξ : X → ℝ)
    (hξ : ∀ᵐ x ∂μ, 0 ≤ ξ x) (hρ : ∀ᵐ x ∂μ, |ρ x| ≤ 1) :
    let F := fun x => Real.sqrt (ξ x)*(A x+ρ x*B x)
    let G := fun x => Real.sqrt (ξ x)*Real.sqrt (1-(ρ x)^2)*B x
    ∀ (hF : MemLp F 2 μ) (hG : MemLp G 2 μ),
      Integrable (fun x => ξ x*((A x)^2+2*ρ x*A x*B x+(B x)^2)) μ ∧
        ‖hF.toLp F‖^2+‖hG.toLp G‖^2 = ∫ x, ξ x*((A x)^2+2*ρ x*A x*B x+(B x)^2) ∂μ := by
  intro F G hF hG
  have he : (fun x => (F x)^2+(G x)^2) =ᵐ[μ]
      (fun x => ξ x*((A x)^2+2*ρ x*A x*B x+(B x)^2)) := by
    filter_upwards [hξ,hρ] with x hx hρx
    have hr := pow_le_pow_left₀ (abs_nonneg (ρ x)) hρx 2
    rw [sq_abs,one_pow] at hr
    dsimp [F,G]
    simp only [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt (sub_nonneg.mpr hr)]
    ring
  have hnorm (u : X → ℝ) (hu : MemLp u 2 μ) : ‖hu.toLp u‖^2 = ∫ x, (u x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,pow_two]
  refine ⟨(hF.integrable_sq.add hG.integrable_sq).congr he,?_⟩
  rw [hnorm F hF,hnorm G hG,← integral_add hF.integrable_sq hG.integrable_sq]
  exact integral_congr_ae he

end LSV
