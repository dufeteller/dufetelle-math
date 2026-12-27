/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedBoundedUnitClockStops
import LSV.LocalizedLocalDriverConstruction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A concrete common bounded localization for two continuous zero-started
martingales. No quadratic compensator, square moment or initial price moment
is needed to construct these stops. -/
theorem continuous_martingale_pair_common_bounded_stops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Fin 2→Icc (0:ℝ) d.T→Ω→ℝ) (hM:∀i,Martingale (M i) ℱ μ)
    (hc:∀i u,Continuous (M i · u)) (h0:∀i u,M i ⊥ u=0) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀u,Monotone (σ · u)) ∧ (∀u,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
      (∀n i t u,‖M i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
      ∀n i,Martingale (fun t u=>M i (min t (σ n u)) u) ℱ μ := by
  let τ:=fun (n:ℕ) (i:Fin 2)=>continuousLevelStop (M i) (hc i) (n+1:ℝ)
  let σ:=fun (n:ℕ) (u:Ω)=>min (τ n 0 u) (τ n 1 u)
  have hτ (n:ℕ) (i:Fin 2) : IsStoppingTime ℱ
      (fun u=>(τ n i u:WithTop (Icc (0:ℝ) d.T))) :=
    continuousLevelStop_isStoppingTime ℱ (M i) (hc i) (hM i).stronglyAdapted (n+1:ℝ)
  have hσ (n:ℕ) : IsStoppingTime ℱ
      (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [σ,WithTop.coe_min] using (hτ n 0).min (hτ n 1)
  refine ⟨σ,hσ,?_,?_,?_,?_⟩
  · intro u m n hmn
    apply min_le_min
    · apply continuousLevelStop_monotone (M 0) (hc 0) u
      exact_mod_cast Nat.add_le_add_right hmn 1
    · apply continuousLevelStop_monotone (M 1) (hc 1) u
      exact_mod_cast Nat.add_le_add_right hmn 1
  · intro u
    obtain ⟨N,hN⟩:=continuousLevelStop_exhausts (M 0) (hc 0) u
    obtain ⟨K,hK⟩:=continuousLevelStop_exhausts (M 1) (hc 1) u
    refine ⟨max N K,fun n hn=>?_⟩
    dsimp only [σ,τ]
    rw [hN n ((le_max_left N K).trans hn),hK n ((le_max_right N K).trans hn),min_self]
  · intro n i t u
    have hi : σ n u≤τ n i u := by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hb:=continuousLevelStop_bound (M i) (hc i) (n+1:ℝ) (by positivity) u
      (by rw [h0 i u,abs_zero]; positivity) (min t (σ n u))
    change |M i (min (min t (σ n u)) (τ n i u)) u|≤(n+1:ℝ) at hb
    rw [min_eq_left ((min_le_right t (σ n u)).trans hi)] at hb
    exact hb
  · intro n i
    exact d.continuous_martingale_stopped hT μ ℱ (M i) (hM i) (hc i) (σ n) (hσ n)

/-- A finite family of continuous zero-started local martingales admits
common bounded localizers, including when the family is empty. -/
theorem continuous_local_martingales_finite_common_bounded_stops
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M : κ → Icc (0 : ℝ) d.T → Ω → ℝ)
    (hM : ∀ i, Locally (fun X => Martingale X ℱ μ) ℱ (M i) μ)
    (ha : ∀ i, StronglyAdapted ℱ (M i))
    (hc : ∀ i ω, Continuous (M i · ω)) (h0 : ∀ i ω, M i ⊥ ω = 0) :
    ∃ σ : ℕ → Ω → Icc (0 : ℝ) d.T,
      (∀ n, IsStoppingTime ℱ (fun ω => (σ n ω : WithTop (Icc (0 : ℝ) d.T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (σ · ω)) ∧ (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, σ n ω = ⊤) ∧
      (∀ n i t ω, ‖M i (min t (σ n ω)) ω‖ ≤ (n + 1 : ℝ)) ∧
      ∀ n i, Martingale (fun t ω => M i (min t (σ n ω)) ω) ℱ μ := by
  classical
  let I := Icc (0 : ℝ) d.T
  choose ρ hρ hρm hρend hρM using
    fun i => locally_martingale_exists_compact_stops μ ℱ (M i) (h0 i) (hM i)
  let β (i : κ) (n : ℕ) := continuousLevelStop (M i) (hc i) (n + 1 : ℝ)
  let τ (i : κ) (n : ℕ) (ω : Ω) := min (ρ i n ω) (β i n ω)
  let σ (n : ℕ) (ω : Ω) : I := Finset.univ.inf (fun i => τ i n ω)
  have hτ (i : κ) (n : ℕ) : IsStoppingTime ℱ (fun ω => (τ i n ω : WithTop I)) := by
    simpa only [τ, WithTop.coe_min] using (hρ i n).min
      (continuousLevelStop_isStoppingTime ℱ (M i) (hc i) (ha i) (n + 1 : ℝ))
  have hσ (n : ℕ) (s : Finset κ) : IsStoppingTime ℱ
      (fun ω => (s.inf (fun i => τ i n ω) : I)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.inf_empty] using isStoppingTime_const ℱ (⊤ : I)
    | @insert i s hi hs =>
      simpa only [Finset.inf_insert, WithTop.coe_min] using (hτ i n).min hs
  have hle (n : ℕ) (ω : Ω) (i : κ) : σ n ω ≤ τ i n ω :=
    Finset.inf_le (Finset.mem_univ i)
  refine ⟨σ, fun n => hσ n Finset.univ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hρm] with ω hm
    intro m n hmn
    apply Finset.le_inf
    intro i _
    exact (hle m ω i).trans (min_le_min (hm i hmn)
      (continuousLevelStop_monotone (M i) (hc i) ω (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  · filter_upwards [ae_all_iff.mpr hρend] with ω hω
    choose N hN using hω
    choose K hK using fun i => continuousLevelStop_exhausts (M i) (hc i) ω
    let L (i : κ) := max (N i) (K i)
    refine ⟨Finset.univ.sup L, fun n hn => top_unique ?_⟩
    apply Finset.le_inf
    intro i hi
    have hn' : L i ≤ n := (Finset.le_sup hi).trans hn
    simp only [τ, β, hN i n ((le_max_left _ _).trans hn'), hK i n ((le_max_right _ _).trans hn'), min_self, le_refl]
  · intro n i t ω
    have hβ : min t (σ n ω) ≤ β i n ω :=
      (min_le_right t (σ n ω)).trans ((hle n ω i).trans (min_le_right _ _))
    have hb := continuousLevelStop_bound (M i) (hc i) (n + 1 : ℝ) (by positivity)
      ω (by rw [h0 i ω, abs_zero]; positivity) (min t (σ n ω))
    change |M i (min (min t (σ n ω)) (β i n ω)) ω| ≤ (n + 1 : ℝ) at hb
    rwa [min_eq_left hβ] at hb
  · intro n i
    have hh := d.continuous_martingale_stopped hT μ ℱ _ (hρM i n)
      (fun ω => (hc i ω).comp (continuous_id.min continuous_const)) (σ n) (hσ n Finset.univ)
    convert hh using 1
    funext t ω
    have hρle : min t (σ n ω) ≤ ρ i n ω :=
      (min_le_right t (σ n ω)).trans ((hle n ω i).trans (min_le_left _ _))
    rw [min_eq_left hρle]

/-- The same construction for local martingales derives the preliminary
integrable localizers from `Locally`, then intersects them with the two
actual amplitude stops. Compensators are not inputs to this theorem. -/
theorem continuous_local_martingale_pair_common_bounded_stops
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Fin 2→Icc (0:ℝ) d.T→Ω→ℝ)
    (hM:∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (M i) μ)
    (ha:∀i,StronglyAdapted ℱ (M i))
    (hc:∀i u,Continuous (M i · u)) (h0:∀i u,M i ⊥ u=0) :
    ∃σ:ℕ→Ω→Icc (0:ℝ) d.T,
      (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
      (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
      (∀n i t u,‖M i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
      ∀n i,Martingale (fun t u=>M i (min t (σ n u)) u) ℱ μ := by
  exact d.continuous_local_martingales_finite_common_bounded_stops hT μ ℱ M hM ha hc h0

end OriginalLSVCoefficientValues
end
end LSV
