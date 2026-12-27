/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EntropyWeakMultipliers

/-! Lower semicontinuity of the full entropy quadratic form with sampled
correlations. The time test multiplies the whole quadratic form. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- Weak convergence of the two scores and bounded a.e. convergence of
the correlations imply the lower bound for the full weighted production.
This retains the cross term under the same weak filter. -/
theorem full_entropy_quadratic_weak_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ℕ} (hl : l ≤ atTop)
    (u v ρn : ℕ → X → ℝ) (U V ρ ξ : X → ℝ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : ∀ n, MemLp (v n) 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (B : ℝ) (hbu : ∀ᶠ n in l, ‖(hu n).toLp (u n)‖ ≤ B)
    (hbv : ∀ᶠ n in l, ‖(hv n).toLp (v n)‖ ≤ B)
    (wu : ∀ h : Lp ℝ 2 μ, Tendsto (fun n => ⟪(hu n).toLp (u n),h⟫_ℝ) l (𝓝 ⟪hU.toLp U,h⟫_ℝ))
    (wv : ∀ h : Lp ℝ 2 μ, Tendsto (fun n => ⟪(hv n).toLp (v n),h⟫_ℝ) l (𝓝 ⟪hV.toLp V,h⟫_ℝ))
    (hρn : ∀ n, AEStronglyMeasurable (ρn n) μ) (hρ : AEStronglyMeasurable ρ μ)
    (hn : ∀ n, ∀ᵐ w ∂μ, |ρn n w| ≤ 1) (h : ∀ᵐ w ∂μ, |ρ w| ≤ 1)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => ρn n w) atTop (𝓝 (ρ w)))
    (hξ : AEStronglyMeasurable ξ μ) (C : ℝ) (hξb : ∀ᵐ w ∂μ, ξ w ∈ Icc 0 C) :
    let Q := fun a b r w => ξ w*(a w^2+2*r w*a w*b w+b w^2)
    Integrable (Q U V ρ) μ ∧ (∀ n, Integrable (Q (u n) (v n) (ρn n)) μ) ∧
      ∀ ε > 0, ∀ᶠ n in l, (∫ w, Q U V ρ w ∂μ)-ε ≤ ∫ w, Q (u n) (v n) (ρn n) w ∂μ := by
  intro Q
  let k := fun w => Real.sqrt (ξ w)
  let c := fun (r : X → ℝ) w => k w*r w
  let d := fun (r : X → ℝ) w => k w*Real.sqrt (1-(r w)^2)
  let K := Real.sqrt C
  have hk : AEStronglyMeasurable k μ := Real.continuous_sqrt.comp_aestronglyMeasurable hξ
  have hkb : ∀ᵐ w ∂μ, |k w| ≤ K := by
    filter_upwards [hξb] with w hw
    exact (abs_of_nonneg (Real.sqrt_nonneg _)).le.trans (Real.sqrt_le_sqrt hw.2)
  have hc {r : X → ℝ} (hr : AEStronglyMeasurable r μ) : AEStronglyMeasurable (c r) μ := hk.mul hr
  have hd {r : X → ℝ} (hr : AEStronglyMeasurable r μ) : AEStronglyMeasurable (d r) μ :=
    hk.mul (Real.continuous_sqrt.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub (hr.pow 2)))
  have hbC {r : X → ℝ} (hr : ∀ᵐ w ∂μ, |r w| ≤ 1) : ∀ᵐ w ∂μ, |c r w| ≤ K := by
    filter_upwards [hkb,hr] with w hkw hrw
    exact (abs_mul _ _).le.trans ((mul_le_mul hkw hrw (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hbD (r : X → ℝ) : ∀ᵐ w ∂μ, |d r w| ≤ K := by
    filter_upwards [hkb] with w hw
    have hs : Real.sqrt (1-(r w)^2) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg (r w)))
    dsimp only [d]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg (1-(r w)^2))]
    exact (mul_le_mul hw hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  let mk := memLp_top_of_bound hk K (by simpa only [Real.norm_eq_abs] using hkb)
  let mc := fun (r : X → ℝ) (hr : AEStronglyMeasurable r μ) (hb : ∀ᵐ w ∂μ, |r w| ≤ 1) => memLp_top_of_bound (hc (r := r) hr) K
    (by simpa only [Real.norm_eq_abs] using hbC hb)
  let md := fun (r : X → ℝ) (hr : AEStronglyMeasurable r μ) => memLp_top_of_bound (hd (r := r) hr) K
    (by simpa only [Real.norm_eq_abs] using hbD r)
  have wc : ∀ᵐ w ∂μ, Tendsto (fun n => c (ρn n) w) atTop (𝓝 (c ρ w)) :=
    ht.mono (fun w hw => hw.const_mul (k w))
  have wd : ∀ᵐ w ∂μ, Tendsto (fun n => d (ρn n) w) atTop (𝓝 (d ρ w)) := by
    filter_upwards [ht] with w hw
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hw.pow 2))).const_mul (k w)
  have w1 := weak_L2_mul_bounded_ae hl (fun _ => k) u k U (fun _ => hk) hk hu hU
    K B (fun _ => hkb) hkb (ae_of_all _ (fun _ => tendsto_const_nhds)) hbu wu
  have w2 := weak_L2_mul_bounded_ae hl (fun n => c (ρn n)) v (c ρ) V
    (fun n => hc (hρn n)) (hc hρ) hv hV K B (fun n => hbC (hn n)) (hbC h) wc hbv wv
  have w3 := weak_L2_mul_bounded_ae hl (fun n => d (ρn n)) v (d ρ) V
    (fun n => hd (hρn n)) (hd hρ) hv hV K B (fun n => hbD (ρn n)) (hbD ρ) wd hbv wv
  let F := fun (a b r : X → ℝ) w => k w*(a w+r w*b w)
  let G := fun (b r : X → ℝ) w => d r w*b w
  have fLp {a b r : X → ℝ} (ma : MemLp a 2 μ) (mb : MemLp b 2 μ)
      (mr : AEStronglyMeasurable r μ) (br : ∀ᵐ w ∂μ, |r w| ≤ 1) : MemLp (F a b r) 2 μ := by
    have he : F a b r = k*a+c r*b := by ext w; dsimp [F,c]; ring
    rw [he]
    exact (mk.mul (r := 2) ma).add ((mc r mr br).mul (r := 2) mb)
  let hFn := fun n => fLp (hu n) (hv n) (hρn n) (hn n)
  let hGn := fun n => (md (ρn n) (hρn n)).mul (r := 2) (hv n)
  let hF := fLp hU hV hρ h
  let hG := (md ρ hρ).mul (r := 2) hV
  let f := fun n => (hFn n).toLp (F (u n) (v n) (ρn n))
  let g := fun n => (hGn n).toLp (G (v n) (ρn n))
  let f₀ := hF.toLp (F U V ρ)
  let g₀ := hG.toLp (G V ρ)
  have hsum {a b r : X → ℝ} (ma : MemLp a 2 μ) (mb : MemLp b 2 μ)
      (mr : AEStronglyMeasurable r μ) (br : ∀ᵐ w ∂μ, |r w| ≤ 1) :
      (fLp ma mb mr br).toLp (F a b r) =
        (mk.mul (r := 2) ma).toLp (k*a)+((mc r mr br).mul (r := 2) mb).toLp (c r*b) := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact ae_of_all _ (fun w => by dsimp [F,c]; ring)
  have ef (n : ℕ) : f n = (mk.mul (r := 2) (hu n)).toLp (k*u n)+
      ((mc (ρn n) (hρn n) (hn n)).mul (r := 2) (hv n)).toLp (c (ρn n)*v n) :=
    hsum (hu n) (hv n) (hρn n) (hn n)
  have e₀ : f₀ = (mk.mul (r := 2) hU).toLp (k*U)+
      ((mc ρ hρ h).mul (r := 2) hV).toLp (c ρ*V) := hsum hU hV hρ h
  have wf (h : Lp ℝ 2 μ) : Tendsto (fun n => ⟪f n,h⟫_ℝ) l (𝓝 ⟪f₀,h⟫_ℝ) := by
    simp only [ef,e₀,inner_add_left]
    exact (w1 h).add (w2 h)
  have wg (h : Lp ℝ 2 μ) : Tendsto (fun n => ⟪g n,h⟫_ℝ) l (𝓝 ⟪g₀,h⟫_ℝ) := w3 h
  have hnform (n : ℕ) := full_entropy_quadratic_as_L2_norms (u n) (v n) (ρn n) ξ
    (hξb.mono (fun _ hw => hw.1)) (hn n) (hFn n) (hGn n)
  have hform := full_entropy_quadratic_as_L2_norms U V ρ ξ
    (hξb.mono (fun _ hw => hw.1)) h hF hG
  refine ⟨hform.1,fun n => (hnform n).1,fun ε hε => ?_⟩
  have hh := full_entropy_weak_lower_bound wf wg ε hε
  filter_upwards [hh] with n hn'
  exact hform.2 ▸ (hnform n).2 ▸ hn'

end LSV
