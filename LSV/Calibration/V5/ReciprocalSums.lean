/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalLimit

/-!
# Stochastic sums on one almost sure subsequence
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV.Calibration.V5
noncomputable section

open ProbabilityTheory
namespace CIRLoading
namespace Mesh

variable {T : ℝ} {s t : Icc (0:ℝ) T}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {M N A G : Icc (0:ℝ) T → Ω → ℝ} {q : ℝ → Ω → ℝ} {R : ℝ}

omit [IsProbabilityMeasure μ] in
theorem three {F G H : ℕ → Ω → ℝ}
    (hF : TendstoInMeasure μ F atTop (fun _ => 0))
    (hG : TendstoInMeasure μ G atTop (fun _ => 0))
    (hH : TendstoInMeasure μ H atTop (fun _ => 0)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᵐ w ∂μ,
      Tendsto (fun n => F (f n) w) atTop (𝓝 0) ∧ Tendsto (fun n => G (f n) w) atTop (𝓝 0) ∧
        Tendsto (fun n => H (f n) w) atTop (𝓝 0) := by
  obtain ⟨i,hi,hu⟩ := hF.exists_seq_tendsto_ae
  obtain ⟨j,hj,hv⟩ := (hG.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hw⟩ := (hH.comp (hi.tendsto_atTop.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨i ∘ j ∘ k,(hi.comp (hj.comp hk)).tendsto_atTop,?_⟩
  filter_upwards [hu,hv,hw] with w h₁ h₂ h₃
  exact ⟨h₁.comp (hj.comp hk).tendsto_atTop,h₂.comp hk.tendsto_atTop,h₃⟩

theorem bounded {X : Icc (0:ℝ) T → Ω → ℝ} (ha : StronglyAdapted ℱ X)
    (hb : ∀ᵐ w ∂μ, ∀ u, |X u w| ≤ R) (u) : MemLp (X u) 2 μ :=
  MemLp.of_bound ((ha u).mono (ℱ.le u)).aestronglyMeasurable R
    (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h u))

theorem quadratic (hst : s ≤ t) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun u w => (M u w)^2-A u w) ℱ μ)
    (hMc : ∀ᵐ w ∂μ, Continuous (M · w)) (hAc : ∀ᵐ w ∂μ, Continuous (A · w))
    (hG : StronglyAdapted ℱ G) (hR : 0 ≤ R)
    (hb : ∀ᵐ w ∂μ, Monotone (A · w) ∧ ∀ u, |M u w| ≤ R ∧ |A u w| ≤ R ∧ |G u w| ≤ R) :
    TendstoInMeasure μ (fun n w => ∑ k ∈ Finset.range (n+1),
      G (uniformIntervalSubdivision s t hst n k) w *
        ((inc hst (M · w) n k)^2-inc hst (A · w) n k)) atTop (fun _ => 0) := by
  have ha : StronglyAdapted ℱ A := by
    intro u
    convert ((hM.stronglyAdapted u).pow 2).sub (hQ.stronglyAdapted u) using 1
    funext w
    simp only [Pi.pow_apply,Pi.sub_apply,sub_sub_cancel]
  have hm := bounded hM.stronglyAdapted (hb.mono (fun _ h u => (h.2 u).1))
  have hi := bounded ha (hb.mono (fun _ h u => (h.2 u).2.1))
  apply tendstoInMeasure_of_integral_abs_sub_tendsto_zero _ _ _ (integrable_const _)
  · simpa only [sub_zero,inc] using
      weighted_quadratic_mesh_error μ ℱ M A G hM hQ hMc hAc hG R hR hb s t hst
  intro n
  apply integrable_finsetSum
  intro k _
  exact ((((hm _).sub (hm _)).integrable_sq).sub
    (((hi _).sub (hi _)).integrable (by norm_num))).bdd_mul
      ((hG _).mono (ℱ.le _)).aestronglyMeasurable
      (hb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using (h.2
        (uniformIntervalSubdivision s t hst n k)).2.2))

theorem linear (hT : 0 ≤ T) (hst : s ≤ t) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hMa : Martingale (fun t w => (M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N t w)^2 -
      ∫ r in Ioc 0 t.val,(G (scalarTimeClamp T hT r) w)^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M t w*N t w -
      ∫ r in Ioc 0 t.val,G (scalarTimeClamp T hT r) w*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (hG : StronglyAdapted ℱ G)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hGc : ∀ᵐ w ∂μ, Continuous (G · w)) (hGb : ∀ᵐ w ∂μ, ∀ u, |G u w| ≤ R) :
    TendstoInMeasure μ (fun n w => (N t w-N s w) - ∑ k ∈ Finset.range (n+1),
      G (uniformIntervalSubdivision s t hst n k) w * inc hst (M · w) n k) atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_integral_abs_sub_tendsto_zero _ _ _ (integrable_const _)
  · simpa only [sub_zero,inc] using scaled_martingale_mesh_error hT μ ℱ M N G q hM hN
      hM₂ hN₂ hMa hNa hMN hqm hqi hG hGm hGc R hGb s t hst
  intro n
  apply ((hN.integrable t).sub (hN.integrable s)).sub
  apply integrable_finsetSum
  intro k _
  exact (bounded hG hGb _).integrable_mul ((hM₂ _).sub (hM₂ _))

end Mesh
end CIRLoading

end
end LSV.Calibration.V5
