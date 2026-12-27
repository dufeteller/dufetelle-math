/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.UniformGridSources
import LSV.StrongExistence.FullConditionalEntropy
import LSV.Classical.ActualEntropyTimeLimit
import LSV.EntropyQuadratureMass

/-! Initial-boundary testing and quadrature for the actual Fourier entropy. -/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff ENNReal
set_option autoImplicit false

namespace LSV

noncomputable section

namespace PeriodicScalarGrid.FiniteFourierTrajectory

variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- The full production and source can be tested at continuous time.
The error is controlled by their total absolute masses, and the original
initial entropy has the same coefficient for every mesh. -/
theorem full_entropy_initial_quadrature (s : g.FiniteFourierTrajectory m κ)
    (hκ : 0 ≤ κ) (β : scalarCompactTests)
    (hs : tsupport (β : ℝ → ℝ) ⊆ Iio ((N:ℝ)*g.tau)) (hβ : ∀ i : Fin N, 0 ≤ β ((i.val:ℝ)*g.tau))
    (K : NNReal) (hLip : LipschitzWith K (β : ℝ → ℝ)) :
    let A := fun i : Fin N => (s.D i.succ).fullConditionalDissipation/2;
    let G := fun i : Fin N => (s.D i.succ).fullConditionalSource;
    -(∫ t, deriv (β : ℝ → ℝ) t*s.gridEntropy t)-g.initial.conditionalEntropy*β 0+
      (∫ t, β t*finiteCellStep g.tau A t) ≤
      (∫ t, β t*finiteCellStep g.tau G t)+(K:ℝ)*g.tau*
        ((∑ i : Fin N, g.tau * |A i|) + (∑ i : Fin N, g.tau * |G i|)) := by
  intro A G
  have hd := finiteCellStep_left_quadrature_mass_bound g.tau g.positive_tau.le A β K hLip
  have hg := finiteCellStep_left_quadrature_mass_bound g.tau g.positive_tau.le G β K hLip
  have hh := s.full_entropy_initial_test hκ β hs hβ
  have hD (i : Fin N) : β ((i.val:ℝ)*g.tau)*(g.tau/2*(s.D i.succ).fullConditionalDissipation)=
      g.tau*β ((i.val:ℝ)*g.tau)*A i := by
    dsimp [A]
    ring
  have hG (i : Fin N) : β ((i.val:ℝ)*g.tau)*(g.tau*(s.D i.succ).fullConditionalSource)=
      g.tau*β ((i.val:ℝ)*g.tau)*G i := by
    dsimp [G]
    ring
  simp only [hD,hG] at hh
  have hdu := (abs_le.mp hd).2
  have hgl := (abs_le.mp hg).1
  linarith only [hh,hdu,hgl]

end PeriodicScalarGrid.FiniteFourierTrajectory

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Time testing of the actual Fourier entropies converges on the closed
initial boundary. The support restriction to the open interval used by
interior distributional tests is unnecessary for this convergence. -/
theorem actual_entropy_initial_time_test_limit (L : S.StrongDensityLimit) (β : scalarCompactTests) :
    Tendsto (fun n =>
      -(∫ t, deriv (β : ℝ → ℝ) t*S.entropy (L.index n) t)-g.initial.conditionalEntropy*β 0)
      atTop (𝓝 (-(∫ t, deriv (β : ℝ → ℝ) t*S.limitConditionalEntropy L t
        ∂activeTimeMeasure g.T)-g.initial.conditionalEntropy*β 0)) := by
  have he := S.actual_conditional_entropy_time_L1 L
  obtain ⟨K,hK⟩ := scalarCompactTest_lipschitz β
  have hi (n : ℕ) : Integrable (S.entropy (L.index n)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hd := β.property.1.continuous_deriv (by simp)
  have ht := l1_test_integral_tendsto (μ:=activeTimeMeasure g.T)
    (fun n => S.entropy (L.index n)) (S.limitConditionalEntropy L)
    (deriv (β : ℝ → ℝ)) (K:ℝ) hi he.1 hd.measurable.aestronglyMeasurable
    K.coe_nonneg (ae_of_all _ (fun t => by simpa only [Real.norm_eq_abs] using
      (norm_deriv_le_of_lipschitz hK : ‖deriv (β : ℝ → ℝ) t‖≤(K:ℝ)))) he.2
  have hlocal (n : ℕ) : (∫ t, deriv (β : ℝ → ℝ) t*S.entropy (L.index n) t)=
      ∫ t, S.entropy (L.index n) t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure g.T := by
    unfold activeTimeMeasure
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    by_cases h : t ∈ Ioc 0 g.T
    · simp [Set.indicator_of_mem h,mul_comm]
    · rw [Set.indicator_of_notMem h]
      have hzero : S.entropy (L.index n) t=0 := by
        unfold entropy PeriodicScalarGrid.FiniteFourierTrajectory.gridEntropy
        apply finiteCellStep_outside _ (g.tau_positive _ (Nat.succ_pos (L.index n))).le
        simpa only [g.total_grid_time _ (Nat.succ_pos (L.index n))] using h
      change deriv (β : ℝ → ℝ) t*S.entropy (L.index n) t=0
      rw [hzero,mul_zero]
  simp_rw [hlocal]
  simpa only [mul_comm] using ht.neg.sub_const (g.initial.conditionalEntropy*β 0)


/-- The actual entropy limits are essentially bounded, as required by
Definition 15.11. The finite upper bound is inherited from the solved
steps and the lower bound is the entropy bound for probability densities. -/
theorem actual_conditional_entropy_memLp_top (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) : MemLp (S.limitConditionalEntropy L) ⊤ (activeTimeMeasure g.T) := by
  obtain ⟨G,hG,hsrc⟩ := g.solved_grid_sources_uniform hg
  let C := max |Real.log g.initial.Ly| |g.initial.conditionalEntropy+g.T*G|
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have he (n : ℕ) : ∀ᵐ t ∂activeTimeMeasure g.T, |S.entropy n t| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let s := S.trajectory n
    let τ := g.tau (n+1)
    have hτ : 0 < τ := g.tau_positive _ (Nat.succ_pos n)
    have hT : ((n+1:ℕ):ℝ)*τ = g.T := g.total_grid_time _ (Nat.succ_pos n)
    rw [← hT] at ht
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    have hstep (i : Fin (n+1)) :
        (s.D i.succ).conditionalEntropy-(s.D i.castSucc).conditionalEntropy+0+0 ≤ τ*G := by
      have hh := s.actual_grid_entropy_increment (diagonalPenalty_positive n).le i
      have hb := mul_le_mul_of_nonneg_left
        (hsrc _ (Nat.succ_pos n) n _ s.D s.steps i) hτ.le
      have hd := mul_nonneg (mul_nonneg hτ.le
        (div_nonneg (sub_nonneg.mpr g.rhoStar_lt_one.le) (by norm_num : (0:ℝ) ≤ 8)))
        (s.D i.succ).dissipation_nonnegative
      change _+τ*((1-g.rhoStar)/8)*(s.D i.succ).dissipation ≤
        τ*(s.D i.succ).entropySource g.rhoStar at hh
      linarith only [hh,hb,hd]
    have hu := finite_grid_entropy_prefix (fun k => (s.D k).conditionalEntropy)
      (fun _ => 0) (fun _ => 0) τ G (fun _ => le_rfl) (fun _ => le_rfl) hstep i.succ
    rw [s.initial_eq] at hu
    change (s.D i.succ).conditionalEntropy ≤ g.initial.conditionalEntropy+_ at hu
    have hcard : (i.succ.val:ℝ) ≤ ((n+1:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ i.succ.isLt)
    have hiT := mul_le_mul_of_nonneg_right hcard (mul_nonneg hτ.le hG)
    have hupper : (s.D i.succ).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G := by
      rw [← hT]
      linarith only [hu,hiT]
    have hl := (s.D i.succ).shiftedConditionalEntropy_nonnegative
    have hm : (∫ x in Icc 0 (s.D i.succ).Lx, (s.D i.succ).q x) = 1 := by
      rw [(s.profile _).1,(s.profile _).2.2]
      exact (g.toScalarGrid _ (Nat.succ_pos n)).mass_q _
    dsimp [TorusLSVData.shiftedConditionalEntropy] at hl
    rw [hm,one_mul,(s.profile _).2.1] at hl
    change |finiteCellStep τ (fun j => (s.D j.succ).conditionalEntropy) t| ≤ C
    rw [finiteCellStep_on_cell τ hτ _ i t hi]
    have hlo : -Real.log g.initial.Ly ≤ (s.D i.succ).conditionalEntropy :=
      (neg_le_iff_add_nonneg).mpr hl
    simpa only [abs_neg,C] using abs_le_max_abs_abs hlo hupper
  obtain ⟨hI,ht⟩ := S.actual_conditional_entropy_time_L1 L
  let E := S.limitConditionalEntropy L
  let F := fun t => max (|E t|-C) 0
  have hf : Integrable F (activeTimeMeasure g.T) := by
    have hm := (hI.abs.sub (integrable_const C)).aestronglyMeasurable.aemeasurable
    apply hI.abs.mono' (hm.max aemeasurable_const).aestronglyMeasurable
    apply ae_of_all
    intro t
    change ‖max (|E t|-C) 0‖ ≤ |E t|
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hC) (abs_nonneg _)
  have hle (n : ℕ) : (∫ t, F t ∂activeTimeMeasure g.T) ≤
      ∫ t, |S.entropy (L.index n) t-E t| ∂activeTimeMeasure g.T := by
    have hn : Integrable (S.entropy (L.index n)) (activeTimeMeasure g.T) :=
      (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
    apply integral_mono_ae hf (hn.sub hI).abs
    filter_upwards [he (L.index n)] with t h
    change max (|E t|-C) 0 ≤ |S.entropy (L.index n) t-E t|
    have hb := (abs_sub_abs_le_abs_sub (E t) (S.entropy (L.index n) t)).trans_eq (abs_sub_comm _ _)
    exact max_le (by linarith only [h,hb]) (abs_nonneg _)
  have hz : (∫ t, F t ∂activeTimeMeasure g.T) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)
      (integral_nonneg (fun _ => le_max_right _ _))
  have hF := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hf).mp hz
  apply memLp_top_of_bound hI.aestronglyMeasurable C
  filter_upwards [hF] with t ht
  change max (|E t|-C) 0=0 at ht
  rw [Real.norm_eq_abs]
  exact sub_nonpos.mp ((le_max_left (|E t|-C) 0).trans_eq ht)

end ClassicalSelectedFiniteDensitySequence
end
end LSV
