/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Algebra.Order.ToIntervalMod

/-! A time rescaling that makes the boundary jet series converge in
every derivative order. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Rescale time alone, leaving the price coordinate fixed. -/
def timeDilation (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem norm_timeDilation_le {r : ℝ} (hr : 1 ≤ r) : ‖timeDilation r‖≤r := by
  rw [timeDilation,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  apply max_le
  · rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr)]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ..) (zero_le_one.trans hr)).trans_eq (mul_one _)
  · exact (ContinuousLinearMap.norm_snd_le ..).trans hr

/-- The factor (δⁿ) compensates for derivatives of order below n
when the time support is shrunk by δ. -/
theorem norm_iteratedFDeriv_timeDilation {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {n k : ℕ} (hk : k≤n)
    (w : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun z => δ^n*f (timeDilation δ⁻¹ z)) w‖≤
      δ^(n-k)*‖iteratedFDeriv ℝ k f (timeDilation δ⁻¹ w)‖ := by
  let L := timeDilation δ⁻¹
  have hc : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  have hd : ContDiffAt ℝ k (f ∘ L) w := (hc.of_le (by simp)).contDiffAt
  have eq := iteratedFDeriv_const_smul_apply (a := δ^n) hd
  change iteratedFDeriv ℝ k (fun z => δ^n*f (L z)) w =
    δ^n • iteratedFDeriv ℝ k (f ∘ L) w at eq
  change ‖iteratedFDeriv ℝ k (fun z => δ^n*f (L z)) w‖≤_
  rw [eq,norm_smul,Real.norm_of_nonneg (pow_nonneg hδ.le _),
    L.iteratedFDeriv_comp_right hf w (by simp)]
  have hL : ‖L‖≤δ⁻¹ :=
    norm_timeDilation_le ((one_le_inv₀ hδ).2 hδ₁)
  calc
    _ ≤ δ^n*(‖iteratedFDeriv ℝ k f (L w)‖*‖L‖^k) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ.le _)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ k f (L w)).norm_compContinuousLinearMap_le (fun _ => L)
    _ ≤ δ^n*(‖iteratedFDeriv ℝ k f (L w)‖*(δ⁻¹)^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _)) (pow_nonneg hδ.le _)
    _ = _ := by
      have E : δ^n*(δ⁻¹)^k=δ^(n-k) := calc
        _ = δ^(n-k+k)*(δ⁻¹)^k := by rw [Nat.sub_add_cancel hk]
        _ = _ := by rw [pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hδ.ne',one_pow,mul_one]
      change _ = δ^(n-k)*‖iteratedFDeriv ℝ k f (L w)‖
      have h := mul_comm ‖iteratedFDeriv ℝ k f (L w)‖ ((δ⁻¹)^k)
      rw [h,← mul_assoc,E]

/-- For smooth terms with bounded derivatives, a single shrinking
sequence gives a smooth time-rescaled series in all derivative orders. -/
theorem exists_smooth_time_scaled_series (f : ℕ → ℝ × ℝ → ℝ) (B : ℕ → ℕ → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hB₀ : ∀ n k, 0≤B n k)
    (hB : ∀ n k w, ‖iteratedFDeriv ℝ k (f n) w‖≤B n k) :
    ∃ δ : ℕ → ℝ, (∀ n, 0<δ n ∧ δ n≤1) ∧
      let F := fun n (w : ℝ × ℝ) => (δ n)^n*f n (timeDilation (δ n)⁻¹ w)
      ContDiff ℝ ∞ (fun w => ∑' n, F n w) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ∀ w, ‖iteratedFDeriv ℝ k (F n) w‖≤(1/2:ℝ)^n := by
  let A := fun n => ∑ k ∈ Finset.range n, B n k
  let δ := fun n => (1/2:ℝ)^n/(1+A n)
  have hA (n : ℕ) : 0≤A n := Finset.sum_nonneg (fun _ _ => hB₀ _ _)
  have hδ (n : ℕ) : 0<δ n ∧ δ n≤1 := by
    refine ⟨div_pos (by positivity) (by linarith [hA n]),?_⟩
    exact (div_le_one₀ (by linarith [hA n])).2
      ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith [hA n]))
  let F := fun n w => (δ n)^n*f n (timeDilation (δ n)⁻¹ w)
  have hD (k : ℕ) : ∀ᶠ n in atTop, ∀ w, ‖iteratedFDeriv ℝ k (F n) w‖≤(1/2:ℝ)^n := by
    filter_upwards [eventually_gt_atTop k] with n hn w
    have hBn : B n k≤A n := Finset.single_le_sum (fun j _ => hB₀ n j) (Finset.mem_range.mpr hn)
    have hle : (δ n)^(n-k)≤δ n := by
      simpa only [pow_one] using pow_le_pow_of_le_one (hδ n).1.le (hδ n).2 (show 1≤n-k by omega)
    calc
      _ ≤ (δ n)^(n-k)*‖iteratedFDeriv ℝ k (f n) (timeDilation (δ n)⁻¹ w)‖ :=
        norm_iteratedFDeriv_timeDilation (hδ n).1 (hδ n).2 (hf n) hn.le _
      _ ≤ δ n*B n k := mul_le_mul hle (hB _ _ _) (norm_nonneg _) (hδ n).1.le
      _ ≤ (1/2:ℝ)^n := by
        change ((1/2:ℝ)^n/(1+A n))*B n k≤_
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by linarith [hA n])).2 (mul_le_mul_of_nonneg_left
          (by linarith) (pow_nonneg (by norm_num) _))
  refine ⟨δ,hδ,?_⟩
  change ContDiff ℝ ∞ (fun w => ∑' n, F n w) ∧ _
  refine ⟨contDiff_tsum_of_eventually (fun n => contDiff_const.mul ((hf n).comp (timeDilation (δ n)⁻¹).contDiff))
    (v := fun _ n => (1/2:ℝ)^n) (fun _ _ => summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun k _ => by rw [Nat.cofinite_eq_atTop]; exact hD k),hD⟩

/-- A smooth function supported on a bounded time interval and
periodic in price has uniformly bounded derivatives of each order. -/
theorem norm_iteratedFDeriv_le_of_time_support_periodic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {R L : ℝ} (hL : 0 < L)
    (hs : ∀ w : ℝ × ℝ, R < |w.1| → f w=0)
    (hp : ∀ t, Function.Periodic (fun x => f (t,x)) L) (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ w, ‖iteratedFDeriv ℝ n f w‖≤B := by
  let G := iteratedFDeriv ℝ n f
  have cG : Continuous G := hf.continuous_iteratedFDeriv (by simp)
  have he : (fun w : ℝ × ℝ => f (w+(0,L))) = f := by
    funext w
    change f (w.1+0,w.2+L)=f w
    simpa only [add_zero,Prod.mk.eta] using hp w.1 w.2
  have pG (t : ℝ) : Function.Periodic (fun x => G (t,x)) L := by
    intro x
    have H := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) n (0,L) (t,x)
    rw [he] at H
    change iteratedFDeriv ℝ n f (t,x)=iteratedFDeriv ℝ n f (t+0,x+L) at H
    simpa only [G,add_zero] using H.symm
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc 0 L) cG.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro w
  by_cases hw : |w.1|≤R
  · have h : (w.1,toIcoMod hL 0 w.2) ∈ Icc (-R) R ×ˢ Icc 0 L :=
      ⟨abs_le.mp hw,Ico_subset_Icc_self (toIcoMod_mem_Ico' hL _)⟩
    have H := hB _ h
    rw [← self_sub_toIcoDiv_zsmul hL,(pG w.1).sub_zsmul_eq] at H
    exact H.trans (le_max_left _ _)
  · have h : {z : ℝ × ℝ | R < |z.1|} ∈ 𝓝 w :=
      (isOpen_lt continuous_const continuous_fst.abs).mem_nhds (lt_of_not_ge hw)
    have E : f =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [h] with z hz
      exact hs z hz
    have H := (E.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
    rw [H]
    simp

end LSV
