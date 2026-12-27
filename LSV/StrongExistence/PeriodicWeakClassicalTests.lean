/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalTestTime
import LSV.UniformWeightedTestConvergence

/-! Closure of the periodic forward equation under genuinely C¹-in-time,
C²-in-space tests, with the original initial boundary pairing. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- The weak density and flux pairings with the original spatial jets,
including the initial density. -/
def periodicForwardPairing (T Lx Ly : ℝ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ)
    (W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ)
    (D : ℝ × (ℝ × ℝ) → ℝ) (J : Fin 6 → ℝ × (ℝ × ℝ) → ℝ)
    (F₀ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ w, D w*p w ∂activeRectMeasure T Lx Ly) +
    (∑ j, ∫ w, J j w*W j w ∂activeRectMeasure T Lx Ly) +
    ∫ z, F₀ z*p₀ z ∂rectangleMeasure Lx Ly

/-- The weak identity on smooth periodic spatial tests times classical
time multipliers vanishing at the terminal time. -/
def TestsPeriodicForward (T Lx Ly : ℝ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ) (W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ → PeriodicXY ψ Lx Ly →
  ∀ (α α' : ℝ → ℝ) (C : NNReal), LipschitzWith C α → Continuous α' →
    (∀ t, HasDerivAt α (α' t) t) → α T=0 →
    periodicForwardPairing T Lx Ly p p₀ W
      (fun w => α' w.1*ψ w.2)
      (fun j w => α w.1*spatialTestJet ψ j w.2)
      (fun z => α 0*ψ z)=0

private theorem compact_restricted_test
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {S K : Set Z} (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K)
    {F : Z → ℝ} (hF : ContinuousOn F K) :
    AEStronglyMeasurable F (μ.restrict S) ∧ ∃ B, ∀ᵐ z ∂μ.restrict S, ‖F z‖ ≤ B := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF
  exact ⟨(hF.mono hSK).aestronglyMeasurable hS, B,
    (ae_restrict_mem hS).mono (fun z hz => hB z (hSK hz))⟩

private theorem cylinder_test {T Lx Ly : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    AEStronglyMeasurable F (activeRectMeasure T Lx Ly) ∧
      ∃ B, ∀ᵐ w ∂activeRectMeasure T Lx Ly, ‖F w‖ ≤ B := by
  rw [activeRectMeasure,activeTimeMeasure,rectangleMeasure,Measure.prod_restrict,Measure.prod_restrict]
  exact compact_restricted_test (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (measurableSet_Ioc.prod (measurableSet_Icc.prod measurableSet_Icc))
    (fun w hw => ⟨Ioc_subset_Icc_self hw.1,hw.2⟩) hF

/-- The restriction of a continuous coefficient to the closed cylinder
is an essentially bounded multiplier. -/
theorem memLp_top_of_continuousOn_cylinder {T Lx Ly : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly))) :
    MemLp F ⊤ (activeRectMeasure T Lx Ly) := by
  obtain ⟨hm,B,hB⟩ := cylinder_test hF
  exact memLp_top_of_bound hm B hB

/-- A continuous coefficient on the closed cylinder preserves the
integrability of a weak density or current. -/
theorem integrable_cylinder_continuousOn_mul {T Lx Ly : ℝ} {F u : ℝ × (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hu : Integrable u (activeRectMeasure T Lx Ly)) :
    Integrable (fun w => F w*u w) (activeRectMeasure T Lx Ly) := by
  obtain ⟨hm,B,hB⟩ := cylinder_test hF
  exact hu.bdd_mul hm hB

private theorem spatial_cell_test {Lx Ly : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 Lx ×ˢ Icc 0 Ly)) :
    AEStronglyMeasurable F (rectangleMeasure Lx Ly) ∧
      ∃ B, ∀ᵐ z ∂rectangleMeasure Lx Ly, ‖F z‖ ≤ B := by
  rw [rectangleMeasure,Measure.prod_restrict]
  exact compact_restricted_test (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc) Subset.rfl hF

/-- Finite sums of admissible separable tests preserve the full weak
identity. Each pairing is absolutely integrable under the L¹ bounds. -/
theorem TestsPeriodicForward.sum_separated {T Lx Ly : ℝ}
    {p : ℝ × (ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ → ℝ} {W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ}
    (hw : TestsPeriodicForward T Lx Ly p p₀ W)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hW : ∀ j, Integrable (W j) (activeRectMeasure T Lx Ly))
    {ι : Type*} (I : Finset ι) (ψ : ι → ℝ × ℝ → ℝ) (α α' : ι → ℝ → ℝ) (C : ι → NNReal)
    (h : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ PeriodicXY (ψ i) Lx Ly ∧
      LipschitzWith (C i) (α i) ∧ Continuous (α' i) ∧
      (∀ t, HasDerivAt (α i) (α' i t) t) ∧ α i T=0) :
    periodicForwardPairing T Lx Ly p p₀ W
      (fun w => ∑ i ∈ I, α' i w.1*ψ i w.2)
      (fun j w => ∑ i ∈ I, α i w.1*spatialTestJet (ψ i) j w.2)
      (fun z => ∑ i ∈ I, α i 0*ψ i z)=0 := by
  have bi (i : ι) := cylinder_test (T := T) (Lx := Lx) (Ly := Ly) (F := fun w => α' i w.1*ψ i w.2)
    (((h i).2.2.2.1.comp continuous_fst).mul ((h i).1.continuous.comp continuous_snd)).continuousOn
  have bj (i : ι) (j : Fin 6) := cylinder_test (T := T) (Lx := Lx) (Ly := Ly)
    (F := fun w => α i w.1*spatialTestJet (ψ i) j w.2)
    ((((h i).2.2.1.continuous).comp continuous_fst).mul
      (((spatialTestJet_smooth _ (h i).1 j).continuous).comp continuous_snd)).continuousOn
  have bz (i : ι) := spatial_cell_test (Lx := Lx) (Ly := Ly) (F := fun z => α i 0*ψ i z)
    (continuous_const.mul (h i).1.continuous).continuousOn
  have hi (i : ι) := hp.bdd_mul (bi i).1 (bi i).2.choose_spec
  have hj (i : ι) (j : Fin 6) := (hW j).bdd_mul (bj i j).1 (bj i j).2.choose_spec
  have hz (i : ι) := hp₀.bdd_mul (bz i).1 (bz i).2.choose_spec
  unfold periodicForwardPairing
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum I (fun i _ => hi i),integral_finsetSum I (fun i _ => hz i)]
  simp_rw [fun j : Fin 6 => integral_finsetSum I (fun i _ => hj i j)]
  rw [Finset.sum_comm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ => hw (ψ i) (h i).1 (h i).2.1 (α i) (α' i) (C i)
    (h i).2.2.1 (h i).2.2.2.1 (h i).2.2.2.2.1 (h i).2.2.2.2.2)

/-- The weak equation extends to the classical time-dependent test.
The closure uses only integrable density and fluxes and includes the
initial term by uniform convergence on the same spatial cell. -/
theorem TestsPeriodicForward.classical_test {T Lx Ly : ℝ}
    {p : ℝ × (ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ → ℝ} {W : Fin 6 → ℝ × (ℝ × ℝ) → ℝ}
    (hw : TestsPeriodicForward T Lx Ly p p₀ W) (hT : 0 ≤ T) (hx : 0 < Lx) (hy : 0 < Ly)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (hp₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hW : ∀ j, Integrable (W j) (activeRectMeasure T Lx Ly))
    (F D : ℝ × (ℝ × ℝ) → ℝ)
    (hD : ContinuousOn D (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hper : ∀ t ∈ Icc 0 T, PeriodicXY (fun z => F (t,z)) Lx Ly)
    (hDs : ∀ t ∈ Icc 0 T, Continuous (fun z => D (t,z)) ∧ PeriodicXY (fun z => D (t,z)) Lx Ly)
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun u => F (w.1,u)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hd : ∀ t ∈ Ioo 0 T, ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, HasDerivAt (fun s => F (s,z)) (D (t,z)) t)
    (hT₀ : ∀ z ∈ Icc 0 Lx ×ˢ Icc 0 Ly, F (T,z)=0) :
    periodicForwardPairing T Lx Ly p p₀ W D
      (fun j w => spatialTestJet (fun u => F (w.1,u)) j w.2) (fun z => F (0,z))=0 := by
  let μ := activeRectMeasure T Lx Ly
  let ν := rectangleMeasure Lx Ly
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose I ψ α α' C hApprox herr using
    (fun n => exists_periodic_classical_test_approximation hT hx hy F D hD hs hper hDs hj hd hT₀ (he n))
  let Dn := fun n (w : ℝ × (ℝ × ℝ)) => ∑ i ∈ I n, α' n i w.1*ψ n i w.2
  let Jn := fun n (j : Fin 6) (w : ℝ × (ℝ × ℝ)) =>
    ∑ i ∈ I n, α n i w.1*spatialTestJet (ψ n i) j w.2
  let Fn := fun n (z : ℝ × ℝ) => ∑ i ∈ I n, α n i 0*ψ n i z
  let J := fun (j : Fin 6) (w : ℝ × (ℝ × ℝ)) => spatialTestJet (fun u => F (w.1,u)) j w.2
  have hDn n : Continuous (Dn n) := continuous_finsetSum _ (fun i _ =>
    (((hApprox n i).2.2.2.1.comp continuous_fst).mul ((hApprox n i).1.continuous.comp continuous_snd)))
  have hJn n j : Continuous (Jn n j) := continuous_finsetSum _ (fun i _ =>
    (((hApprox n i).2.2.1.continuous).comp continuous_fst).mul
      (((spatialTestJet_smooth _ (hApprox n i).1 j).continuous).comp continuous_snd))
  have hFn n : Continuous (Fn n) := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (hApprox n i).1.continuous)
  obtain ⟨dm,Bd,hBd⟩ := cylinder_test hD
  have hdt := (uniform_weighted_tests_integral μ p D Dn hp dm
    (fun n => (hDn n).aestronglyMeasurable) Bd (by simpa only [Real.norm_eq_abs] using hBd)
    ε (fun n => (he n).le)
    (fun n => (active_rect_ae_cylinder T Lx Ly).mono (fun w hw => (herr n _ hw.1 _ hw.2).1)) he₀).2.2
  have hjt (j : Fin 6) : Tendsto (fun n => ∫ w, Jn n j w*W j w ∂μ) atTop
      (𝓝 (∫ w, J j w*W j w ∂μ)) := by
    obtain ⟨jm,Bj,hBj⟩ := cylinder_test (hj j)
    exact (uniform_weighted_tests_integral μ (W j) (J j) (fun n => Jn n j) (hW j) jm
      (fun n => (hJn n j).aestronglyMeasurable) Bj (by simpa only [Real.norm_eq_abs] using hBj)
      ε (fun n => (he n).le)
      (fun n => (active_rect_ae_cylinder T Lx Ly).mono (fun w hw => (herr n _ hw.1 _ hw.2).2 j)) he₀).2.2
  obtain ⟨fm,Bf,hBf⟩ := spatial_cell_test (Lx := Lx) (Ly := Ly) (hs 0 ⟨le_rfl,hT⟩).continuous.continuousOn
  have hft := (uniform_weighted_tests_integral ν p₀ (fun z => F (0,z)) Fn hp₀ fm
    (fun n => (hFn n).aestronglyMeasurable) Bf (by simpa only [Real.norm_eq_abs] using hBf)
    ε (fun n => (he n).le) (fun n => (rectangleMeasure_ae_mem Lx Ly).mono
      (fun z hz => (herr n 0 ⟨le_rfl,hT⟩ z hz).2 0)) he₀).2.2
  have hh := (hdt.add (tendsto_finsetSum Finset.univ (fun j _ => hjt j))).add hft
  change Tendsto (fun n => periodicForwardPairing T Lx Ly p p₀ W (Dn n) (Jn n) (Fn n)) atTop
    (𝓝 (periodicForwardPairing T Lx Ly p p₀ W D J (fun z => F (0,z)))) at hh
  have hzero : (fun n => periodicForwardPairing T Lx Ly p p₀ W (Dn n) (Jn n) (Fn n)) = fun _ => 0 :=
    funext (fun n => hw.sum_separated hp hp₀ hW (I n) (ψ n) (α n) (α' n) (C n) (hApprox n))
  rw [hzero] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

end LSV
