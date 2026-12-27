/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Evolution
import LSV.Calibration.CIR.Entry

/-!
# Local reconstruction from the initial measure and the scalar target
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

theorem entry {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = J.A.initial μ)
    (hμ : J.A.U.Initial μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Ioc (0:ℝ) J.D.T, t.val ≤ η →
      J.energy m t ≤ (∫ z, J.A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  by_contra! h
  choose t ht he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hlim : Tendsto (fun n => (t n).val) atTop (𝓝 0) :=
    squeeze_zero (fun n => (t n).property.1.le) ht tendsto_one_div_add_atTop_nhds_zero_nat
  have hm' : Tendsto (fun n => m (t n)) atTop (𝓝 (J.A.initial μ)) := by
    rw [← h₀]
    exact (hm.tendsto 0).comp hlim
  have hx : ∀ᵐ o ∂(J.Z.ν : Measure Ω), Tendsto (fun n => J.Z.X (t n) o) atTop (𝓝 (J.Z.w o).1) := by
    filter_upwards [J.Z.initial] with o ho
    rw [← ho]
    exact ((J.Z.continuous o).tendsto 0).comp hlim
  have hs := J.A.entry μ (J.Z.ν : Measure Ω) J.Z.w J.Z.mw J.Z.joint
    (J.D.temp_limit J.power hlim) (fun n => J.D.temp_bound J.m (t n))
    (fun n => J.θ (t n,m (t n))) _ hm' hμ J.penalty (fun n => J.Z.Q (t n))
    (fun n => J.Z.X (t n)) (fun _ => J.Z.measurable _) (fun _ => J.Z.price _) hx hδ
  obtain ⟨n,hn⟩ := hs.exists
  exact (he n).not_ge hn

theorem local_solution (hμ : J.A.U.Initial μ) :
    ∃ (m : ℝ → ι → ℝ) (b : ℝ), b ∈ Ioc 0 J.D.T ∧ Continuous m ∧ m 0 = J.A.initial μ ∧
      J.Solves m b ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ t : Ioc (0:ℝ) J.D.T, t.val ≤ η →
          J.energy m t ≤ (∫ z, J.A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let R := ‖J.A.initial μ‖ + 1
  obtain ⟨m,hm,h₀,h⟩ := J.clipped (show 0 ≤ R by unfold R; positivity)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ‖m t‖ < R :=
    hm.norm.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h₀]; unfold R; linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hn
  let b := min (r/2) J.D.T
  have hb : b ∈ Ioc 0 J.D.T := ⟨lt_min (half_pos hr) J.D.pos,min_le_right _ _⟩
  refine ⟨m,b,hb,hm,h₀,h b (Ioc_subset_Icc_self hb) ?_,
    fun _ hδ => J.entry hm h₀ hμ hδ⟩
  intro t ht
  have ht' : t ≤ r/2 := ht.2.trans (min_le_left _ _)
  have hball : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith
  exact le_of_lt (hr' hball)

end Scheme

/-- Sections 4.3–4.4. The same scalar law works for every rank, either mode,
and every positive integer power in the temperature. -/
theorem finite_rank_local (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    ∃ Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P)),
    V5.PriceEquation D.a D.T Z.Q ∧
    ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests)
      (U : Potential), U.Initial μ → ∀ (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε),
      let A : Stage ι := ⟨P,U,φ⟩
      let J : Scheme ι _ μ := ⟨A,D,m,hm,ε,hε,Z⟩
      ∃ (u : ℝ → ι → ℝ) (b : ℝ), b ∈ Ioc 0 D.T ∧ Continuous u ∧ u 0 = A.initial μ ∧
        J.Solves u b ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
          ∀ t : D.Time, t.val ≤ η →
          J.energy u t ≤ (∫ z, U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  obtain ⟨Z,hZ⟩ := (D.target P).coupling μ
  refine ⟨Z,hZ,?_⟩
  intro ι _ φ U hμ m hm ε hε A J
  exact J.local_solution hμ

end
end LSV.Calibration.CIR
