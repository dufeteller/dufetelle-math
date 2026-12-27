/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedCrossCompensatorAlgebra
import LSV.StrongExistence.ContinuousClockDensitySums

/-! Predictable first- and second-order terms of the Itô expansion
of a pair, in expectation on a deterministic time cell. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

/-- A bounded predictable weight cancels a conditionally centered
increment in expectation. -/
theorem integral_predictable_mul_condExp_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (s : ι)
    (W Z : Ω → ℝ) (hW : StronglyMeasurable[ℱ s] W) (K : ℝ)
    (hK : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ K) (hZ : Integrable Z μ)
    (hz : condExp (ℱ s) μ Z =ᵐ[μ] fun _ => 0) :
    (∫ ω, W ω*Z ω ∂μ) = 0 := by
  have hi := hZ.bdd_mul (hW.mono (ℱ.le s)).aestronglyMeasurable hK
  have h : condExp (ℱ s) μ (fun ω => W ω*Z ω) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hi hZ,hz] with ω hw hz
    change condExp (ℱ s) μ (fun w => W w*Z w) ω = W ω*condExp (ℱ s) μ Z ω at hw
    rw [hw,hz,mul_zero]
  simpa only [integral_condExp (ℱ.le s),integral_zero] using integral_congr_ae h

/-- The expected predictable mixed Taylor increment of two martingales
uses their actual cross compensator. The same theorem with equal
coordinates gives the two pure quadratic terms. -/
theorem martingale_pair_expected_mixed_increment
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N C : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hC : Martingale (fun t ω => M t ω*N t ω-C t ω) ℱ μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (s t : ι) (hst : s ≤ t) (W : Ω → ℝ) (hW : StronglyMeasurable[ℱ s] W)
    (K : ℝ) (hK : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ K) :
    (∫ ω, W ω*((M t ω-M s ω)*(N t ω-N s ω)) ∂μ) =
      (∫ ω, W ω*(C t ω-C s ω) ∂μ) := by
  let X := fun ω => (M t ω-M s ω)*(N t ω-N s ω)
  let Y := fun ω => C t ω-C s ω
  have hX : Integrable X μ := ((hM₂ t).sub (hM₂ s)).integrable_mul ((hN₂ t).sub (hN₂ s))
  have hiC (u : ι) : Integrable (C u) μ := by
    convert ((hM₂ u).integrable_mul (hN₂ u)).sub (hC.integrable u) using 1
    funext ω
    dsimp only [Pi.sub_apply,Pi.mul_apply]
    ring
  have hY : Integrable Y μ := (hiC t).sub (hiC s)
  have he := integral_predictable_mul_condExp_zero μ ℱ s W (fun ω => X ω-Y ω)
    hW K hK (hX.sub hY)
    (martingale_cross_increment_condExp_zero μ ℱ M N C hM hN hC hM₂ hN₂ s t hst)
  simp_rw [mul_sub] at he
  rw [integral_sub (hX.bdd_mul (hW.mono (ℱ.le s)).aestronglyMeasurable hK)
    (hY.bdd_mul (hW.mono (ℱ.le s)).aestronglyMeasurable hK)] at he
  exact sub_eq_zero.mp he

/-- The expected mixed quadratic mesh sums converge to the weighted
cross-bracket integral. The weight may depend continuously on both
current positions and need only be measurable in the past filtration. -/
theorem martingale_pair_expected_mixed_density
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (M N : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hC : Martingale (fun t ω => M t ω*N t ω - ∫ r in Ioc 0 t.val, q r ω) ℱ μ)
    (hM₂ : ∀ t, MemLp (M t) 2 μ) (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t)
    (G : Icc (0 : ℝ) T → Ω → ℝ) (hG : StronglyAdapted ℱ G)
    (hGm : Measurable (fun w : Icc (0 : ℝ) T × Ω => G w.1 w.2))
    (hGc : ∀ᵐ ω ∂μ, Continuous (G · ω)) (R : ℝ)
    (hb : ∀ᵐ ω ∂μ, ∀ u, ‖G u ω‖ ≤ R) :
    let τ := uniformIntervalSubdivision s t hst
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
      ((M (τ n (k+1)) ω-M (τ n k) ω)*(N (τ n (k+1)) ω-N (τ n k) ω)) ∂μ) atTop
      (𝓝 (∫ w : Ω × ℝ, G (scalarTimeClamp T hT w.2) w.1*q w.2 w.1 ∂
        μ.prod (volume.restrict (Ioc s.val t.val)))) := by
  intro τ
  let C := fun (t : Icc (0 : ℝ) T) ω => ∫ r in Ioc 0 t.val, q r ω
  have hc' (u : Icc (0 : ℝ) T) : Integrable (C u) μ := by
    have hh := ((hM₂ u).integrable_mul (hN₂ u)).sub (hC.integrable u)
    convert hh using 1
    funext ω
    dsimp only [Pi.sub_apply,Pi.mul_apply,C]
    ring
  have he (n : ℕ) : (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
      (C (τ n (k+1)) ω-C (τ n k) ω) ∂μ) =
      (∫ ω, ∑ k ∈ Finset.range (n+1), G (τ n k) ω*
        ((M (τ n (k+1)) ω-M (τ n k) ω)*(N (τ n (k+1)) ω-N (τ n k) ω)) ∂μ) := by
    have h₁ (k : ℕ) : Integrable (fun ω => G (τ n k) ω*(C (τ n (k+1)) ω-C (τ n k) ω)) μ :=
      ((hc' (τ n (k+1))).sub (hc' (τ n k))).bdd_mul
        ((hG (τ n k)).mono (ℱ.le _)).aestronglyMeasurable (hb.mono (fun _ hw => hw _))
    have h₂ (k : ℕ) : Integrable (fun ω => G (τ n k) ω*
        ((M (τ n (k+1)) ω-M (τ n k) ω)*(N (τ n (k+1)) ω-N (τ n k) ω))) μ :=
      (((hM₂ (τ n (k+1))).sub (hM₂ (τ n k))).integrable_mul
        ((hN₂ (τ n (k+1))).sub (hN₂ (τ n k)))).bdd_mul
          ((hG (τ n k)).mono (ℱ.le _)).aestronglyMeasurable (hb.mono (fun _ hw => hw _))
    rw [integral_finsetSum _ (fun k _ => h₁ k),integral_finsetSum _ (fun k _ => h₂ k)]
    apply Finset.sum_congr rfl
    intro k _
    exact (martingale_pair_expected_mixed_increment μ ℱ M N C hM hN hC hM₂ hN₂
      _ _ (uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k))
      _ (hG _) R (hb.mono (fun _ hw => hw _))).symm
  exact (tendsto_expected_clock_density_sums hT μ s t hst G q hGm hqm hqi hGc R hb).congr'
    (Eventually.of_forall he)

end LSV
