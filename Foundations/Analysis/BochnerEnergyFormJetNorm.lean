/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BilinearJetNorm
import Foundations.Analysis.BochnerEnergyFormClass
import Foundations.Analysis.BochnerBilinearMixed

/-! Essential-norm bounds for derivative jets of the physical energy form. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {α R S X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
private theorem norm_bochnerConstant_le (v : X) : ‖boundedBochnerConstant μ v‖ ≤ ‖v‖ := by
  let u := boundedBochnerConstant μ v
  change ‖u‖ ≤ ‖v‖
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable u),← ENNReal.toReal_ofReal (norm_nonneg v)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    ((boundedBochnerConstant_ae μ v).mono fun _ ht => ht.symm ▸ le_rfl))

private theorem norm_lpTopBilinear_le (B : X →L[ℝ] X →L[ℝ] Y) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x y, ‖B x y‖ ≤ K*‖x‖*‖y‖) : ‖lpTopBilinear (μ := μ) B‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg u))
  intro v
  exact norm_bochnerBilinearMixed_le B hK hB u v

private theorem iteratedDeriv_linearBochner (L : R →L[ℝ] X) {b : ℝ → Lp R ⊤ μ} {n : ℕ} {d : ℝ}
    (hb : ContDiffAt ℝ n b d) :
    iteratedDeriv n (fun t => L.compLpL ⊤ μ (b t)) d = L.compLpL ⊤ μ (iteratedDeriv n b d) := by
  let U := L.compLpL ⊤ μ
  change iteratedDeriv n (U ∘ b) d = _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [U.iteratedFDeriv_comp_left hb (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

private theorem norm_iteratedDeriv_const_bochn_le (v : X) (n : ℕ) (d : ℝ) :
    ‖iteratedDeriv n (fun _ : ℝ => boundedBochnerConstant μ v) d‖ ≤ ‖v‖ := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact norm_bochnerConstant_le v
  | succ n => simp [iteratedDeriv_const]

private theorem norm_iteratedDeriv_linearBochner_le (L : R →L[ℝ] X)
    {b : ℝ → Lp R ⊤ μ} {n : ℕ} {d : ℝ} (hb : ContDiffAt ℝ n b d) :
    ‖iteratedDeriv n (fun t => L.compLpL ⊤ μ (b t)) d‖ ≤ ‖L‖*‖iteratedDeriv n b d‖ := by
  rw [iteratedDeriv_linearBochner L hb]
  exact ((L.compLpL ⊤ μ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _))

private theorem norm_iteratedDeriv_affineBochner_le (L : R →L[ℝ] X) (x₀ : X)
    {b : ℝ → Lp R ⊤ μ} {n : ℕ} {d : ℝ} (hb : ContDiffAt ℝ n b d) :
    ‖iteratedDeriv n (fun t => boundedBochnerConstant μ x₀+L.compLpL ⊤ μ (b t)) d‖ ≤
      ‖x₀‖+‖L‖*‖iteratedDeriv n b d‖ := by
  let U := L.compLpL ⊤ μ
  let f (t : ℝ) := U (b t)
  let c (t : ℝ) := boundedBochnerConstant μ x₀
  have hf : ContDiffAt ℝ n f d := U.contDiff.contDiffAt.comp d hb
  change ‖iteratedDeriv n (c+f) d‖ ≤ _
  rw [iteratedDeriv_add contDiffAt_const hf]
  exact (norm_add_le _ _).trans (add_le_add (norm_iteratedDeriv_const_bochn_le x₀ n d)
    (norm_iteratedDeriv_linearBochner_le L hb))

/-- The spatial form derivative is bounded by the coefficient jets and
fixed geometry maps. All three pairings retain the binomial factor of the
bilinear product rule. -/
theorem norm_iteratedDeriv_bochnerEnergyFormClass_le_of_pair_bound (B : X →L[ℝ] X →L[ℝ] Y)
    {K : ℝ} (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K*‖x‖*‖y‖) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    {b : ℝ → Lp R ⊤ μ} {ℓ σ q : ℝ → Lp S ⊤ μ} {d : ℝ} {n : ℕ}
    (hb : ContDiff ℝ n b) (hℓ : ContDiff ℝ n ℓ) (hσ : ContDiff ℝ n σ) (hq : ContDiff ℝ n q)
    {Kb Kℓ Kσ Kq : ℝ} (hb' : ∀ i ≤ n, ‖iteratedDeriv i b d‖ ≤ Kb)
    (hℓ' : ∀ i ≤ n, ‖iteratedDeriv i ℓ d‖ ≤ Kℓ) (hσ' : ∀ i ≤ n, ‖iteratedDeriv i σ d‖ ≤ Kσ)
    (hq' : ∀ i ≤ n, ‖iteratedDeriv i q d‖ ≤ Kq) :
    ‖iteratedDeriv n (fun t => bochnerEnergyFormClass B F L M Q x₀ y₀ g₀ s₀ (b t) (ℓ t) (σ t) (q t)) d‖ ≤
      K*(2 : ℝ)^n*(‖F‖*Kb)*(‖x₀‖+‖L‖*Kℓ) +
      K*(2 : ℝ)^n*‖g₀‖*(‖y₀‖+‖M‖*Kσ) + K*(2 : ℝ)^n*(‖Q‖*Kq)*‖s₀‖ := by
  let U (t : ℝ) := F.compLpL ⊤ μ (b t)
  let V (t : ℝ) := Q.compLpL ⊤ μ (q t)
  let x (t : ℝ) := boundedBochnerConstant μ x₀+L.compLpL ⊤ μ (ℓ t)
  let y (t : ℝ) := boundedBochnerConstant μ y₀+M.compLpL ⊤ μ (σ t)
  let g (t : ℝ) := boundedBochnerConstant μ g₀
  let s (t : ℝ) := boundedBochnerConstant μ s₀
  let W := lpTopBilinear (μ := μ) B
  let P (t : ℝ) := W (U t) (x t)
  let R₀ (t : ℝ) := W (g t) (y t)
  let R₁ (t : ℝ) := W (V t) (s t)
  have hU : ContDiff ℝ n U := (F.compLpL ⊤ μ).contDiff.comp hb
  have hV : ContDiff ℝ n V := (Q.compLpL ⊤ μ).contDiff.comp hq
  have hx : ContDiff ℝ n x := contDiff_const.add ((L.compLpL ⊤ μ).contDiff.comp hℓ)
  have hy : ContDiff ℝ n y := contDiff_const.add ((M.compLpL ⊤ μ).contDiff.comp hσ)
  have hg : ContDiff ℝ n g := contDiff_const
  have hs : ContDiff ℝ n s := contDiff_const
  have hW : ‖W‖ ≤ K := norm_lpTopBilinear_le B hK hB
  have hP := norm_iteratedDeriv_bilinear_le_of_jet_budgets W (d := d) hU hx hW
    (fun i hi => (norm_iteratedDeriv_linearBochner_le F (hb.of_le (by exact_mod_cast hi)).contDiffAt).trans
      (mul_le_mul_of_nonneg_left (hb' i hi) (norm_nonneg F)))
    (fun i hi => (norm_iteratedDeriv_affineBochner_le L x₀ (hℓ.of_le (by exact_mod_cast hi)).contDiffAt).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hℓ' i hi) (norm_nonneg L))))
  have hR₀ := norm_iteratedDeriv_bilinear_le_of_jet_budgets W (d := d) hg hy hW
    (fun i _ => norm_iteratedDeriv_const_bochn_le g₀ i d)
    (fun i hi => (norm_iteratedDeriv_affineBochner_le M y₀ (hσ.of_le (by exact_mod_cast hi)).contDiffAt).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hσ' i hi) (norm_nonneg M))))
  have hR₁ := norm_iteratedDeriv_bilinear_le_of_jet_budgets W (d := d) hV hs hW
    (fun i hi => (norm_iteratedDeriv_linearBochner_le Q (hq.of_le (by exact_mod_cast hi)).contDiffAt).trans
      (mul_le_mul_of_nonneg_left (hq' i hi) (norm_nonneg Q)))
    (fun i _ => norm_iteratedDeriv_const_bochn_le s₀ i d)
  have hp : ContDiffAt ℝ n P d := ContDiffAt.lpTopBilinear hU.contDiffAt hx.contDiffAt B
  have hr₀ : ContDiffAt ℝ n R₀ d := ContDiffAt.lpTopBilinear hg.contDiffAt hy.contDiffAt B
  have hr₁ : ContDiffAt ℝ n R₁ d := ContDiffAt.lpTopBilinear hV.contDiffAt hs.contDiffAt B
  change ‖iteratedDeriv n (P+R₀+R₁) d‖ ≤ _
  have hsum : ContDiffAt ℝ n (P+R₀) d := hp.add hr₀
  rw [iteratedDeriv_add hsum hr₁,iteratedDeriv_add hp hr₀]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hP hR₀)) hR₁)

/-- The spatial form derivative is bounded by the coefficient jets and
fixed geometry maps. All three pairings retain the binomial factor of the
bilinear product rule. -/
theorem norm_iteratedDeriv_bochnerEnergyFormClass_le (B : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X)
    {b : ℝ → Lp R ⊤ μ} {ℓ σ q : ℝ → Lp S ⊤ μ} {d : ℝ} {n : ℕ}
    (hb : ContDiff ℝ n b) (hℓ : ContDiff ℝ n ℓ) (hσ : ContDiff ℝ n σ) (hq : ContDiff ℝ n q)
    {Kb Kℓ Kσ Kq : ℝ} (hb' : ∀ i ≤ n, ‖iteratedDeriv i b d‖ ≤ Kb)
    (hℓ' : ∀ i ≤ n, ‖iteratedDeriv i ℓ d‖ ≤ Kℓ) (hσ' : ∀ i ≤ n, ‖iteratedDeriv i σ d‖ ≤ Kσ)
    (hq' : ∀ i ≤ n, ‖iteratedDeriv i q d‖ ≤ Kq) :
    ‖iteratedDeriv n (fun t => bochnerEnergyFormClass B F L M Q x₀ y₀ g₀ s₀ (b t) (ℓ t) (σ t) (q t)) d‖ ≤
      ‖B‖*(2 : ℝ)^n*(‖F‖*Kb)*(‖x₀‖+‖L‖*Kℓ) +
      ‖B‖*(2 : ℝ)^n*‖g₀‖*(‖y₀‖+‖M‖*Kσ) + ‖B‖*(2 : ℝ)^n*(‖Q‖*Kq)*‖s₀‖ :=
  norm_iteratedDeriv_bochnerEnergyFormClass_le_of_pair_bound B (norm_nonneg B)
    (fun x y => ((B x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)))
    F L M Q x₀ y₀ g₀ s₀ hb hℓ hσ hq hb' hℓ' hσ' hq'

end DufetelleMath.Analysis
