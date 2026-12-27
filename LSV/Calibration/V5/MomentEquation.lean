/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Field
import LSV.Calibration.V5.Evolution
import LSV.Direct.Dynamics

/-!
# Evolution from the given initial measure, equations (40) and (41)

Solve a bounded system on the full horizon and recover the original
system on every prefix where the cutoff is inactive. The initial bound
is a neighbourhood statement for its actual optimized free energy.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval.Direct (clip_bound clip_lip)
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  {ε : ℝ} {A : Stage P ι} {Z : Coupling d μ Ω}

def Stage.initial (A : Stage P ι) (μ : ProbabilityMeasure (ℝ × ℝ)) (i : ι) :=
  ∫ w, A.test i w ∂(μ : Measure (ℝ × ℝ))

namespace Stage.Projection
variable (J : Projection A Z ε) (φ : ι → smoothCompactTests)

def rate (t : ℝ) (v : ι → ℝ) :=
  if ht : t ∈ Ioc 0 d.T then J.field φ (⟨t,ht⟩,v) else 0

def Solves (m : ℝ → ι → ℝ) (b : ℝ) : Prop :=
  IntegrableOn (fun s => J.rate φ s (m s)) (Icc 0 b) ∧
  ∀ t ∈ Icc 0 b, m t = A.initial μ + ∫ s in Ioc 0 t, J.rate φ s (m s)

def energy (m : ℝ → ι → ℝ) (t : Ioc (0:ℝ) d.T) :=
  (A.system Z t).dual ε (m t) (J.θ (t,m t))

variable (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (hε : 0 < ε) (B : Bounds P D) (H : Target d)

include hL hε B H in
theorem clipped {R : ℝ} (hR : 0 ≤ R) :
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = A.initial μ ∧
      ∀ b ∈ Icc 0 d.T, (∀ t ∈ Icc 0 b, ‖m t‖ ≤ R) → J.Solves φ m b := by
  obtain ⟨C,hC,h⟩ := J.bounded hL hε φ B H R
  let G (t : ℝ) (v : ι → ℝ) := J.rate φ t (Interval.Direct.clip R v)
  have hb (t : ℝ) (v : ι → ℝ) : ‖G t v‖ ≤ C := by
    unfold G rate
    split
    · exact h _ (clip_bound hR v)
    rwa [norm_zero]
  have hi (u : ℝ → ι → ℝ) (hu : Continuous u) :
      IntegrableOn (fun s => G s (u s)) (Icc 0 d.T) := by
    have hm : Measurable (fun s : Ioc (0:ℝ) d.T => J.field φ (s,Interval.Direct.clip R (u s))) :=
      (J.measurable hL φ B H).comp (measurable_id.prodMk
        (((clip_lip R).continuous.comp (hu.comp continuous_subtype_val)).measurable))
    have hm' : Measurable (fun s => G s (u s)) :=
      hm.dite (measurable_const (a := (0 : ι → ℝ))) measurableSet_Ioc
    exact Integrable.of_bound hm'.aestronglyMeasurable C (ae_of_all _ fun _ => hb _ _)
  have hc (t : ℝ) (ht : t ∈ Ioc 0 d.T) : Continuous (G t) := by
    simp only [G,rate,ht,dite_true]
    exact (J.continuous_at hL φ B H ⟨t,ht⟩).comp (clip_lip R).continuous
  obtain ⟨m,hm,h₀,hi',he⟩ := bounded_evolution d.T_pos.le (A.initial μ) G hC hb hi hc
  refine ⟨m,hm,h₀,fun b hb' hmb => ?_⟩
  have heq : EqOn (fun t => G t (m t)) (fun t => J.rate φ t (m t)) (Icc 0 b) :=
    fun t ht => congrArg (J.rate φ t) (Interval.Direct.clip_eq (hmb t ht))
  refine ⟨(hi'.mono_set (Icc_subset_Icc_right hb'.2)).congr_fun heq measurableSet_Icc,
    fun t ht => ?_⟩
  rw [he _ (Icc_subset_Icc_right hb'.2 ht)]
  exact congrArg (A.initial μ + ·) (setIntegral_congr_fun measurableSet_Ioc
    (heq.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))

include hε in
theorem entry {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = A.initial μ)
    (hμ : P.Initial μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Ioc (0:ℝ) d.T, t.val ≤ η →
      J.energy m t ≤ A.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  by_contra! h
  choose t ht he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hlim : Tendsto (fun n => (t n).val) atTop (𝓝 0) :=
    squeeze_zero (fun n => (t n).property.1.le) ht tendsto_one_div_add_atTop_nhds_zero_nat
  let S : Start P ι := ⟨A.test,A.L,A.positive,A.large,fun n => t n,fun n => (t n).property,hlim⟩
  have hm' : Tendsto (fun n => m (t n)) atTop (𝓝 (S.initial μ)) := by
    change Tendsto _ _ (𝓝 (A.initial μ))
    rw [← h₀]
    exact (hm.tendsto 0).comp hlim
  have hx : ∀ᵐ o ∂(Z.ν : Measure Ω), Tendsto (fun n => Z.X (t n) o) atTop (𝓝 (Z.w o).1) := by
    filter_upwards [Z.initial] with o ho
    rw [← ho]
    exact ((Z.continuous o).tendsto 0).comp hlim
  have hs := S.entry μ (Z.ν : Measure Ω) Z.w Z.mw Z.joint (fun n => J.θ (t n,m (t n)))
    _ hm' hμ hε (fun n => Z.Q (t n)) (fun n => Z.X (t n)) (fun _ => Z.measurable _)
    (fun _ => Z.price _) hx hδ
  obtain ⟨n,hn⟩ := hs.exists
  apply (he n).not_ge
  unfold energy Problem.dual
  rw [sub_right_comm]
  exact hn

include hL hε B H in
theorem local_solution (hμ : P.Initial μ) :
    ∃ (m : ℝ → ι → ℝ) (b : ℝ), b ∈ Ioc 0 d.T ∧ Continuous m ∧ m 0 = A.initial μ ∧
      J.Solves φ m b ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ t : Ioc (0:ℝ) d.T, t.val ≤ η →
          J.energy m t ≤ A.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let R := ‖A.initial μ‖ + 1
  obtain ⟨m,hm,h₀,h⟩ := J.clipped φ hL hε B H (show 0 ≤ R by unfold R; positivity)
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ‖m t‖ < R :=
    hm.norm.continuousAt.eventually (gt_mem_nhds (by dsimp only; rw [h₀]; unfold R; linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hn
  let b := min (r/2) d.T
  have hb : b ∈ Ioc 0 d.T := ⟨lt_min (half_pos hr) d.T_pos,min_le_right _ _⟩
  refine ⟨m,b,hb,hm,h₀,h b (Ioc_subset_Icc_self hb) ?_,
    fun _ hδ => J.entry hε hm h₀ hμ hδ⟩
  intro t ht
  have ht' : t ≤ r/2 := ht.2.trans (min_le_left _ _)
  have hball : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith
  exact le_of_lt (hr' hball)

end Stage.Projection
end
end LSV.Calibration.V5
