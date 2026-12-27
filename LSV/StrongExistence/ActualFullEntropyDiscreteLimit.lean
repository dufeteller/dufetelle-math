/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FullEntropyStepIntegrals
import LSV.StrongExistence.FullConditionalEntropyBudget
import LSV.StrongExistence.ActualEntropySignedLimit
import LSV.ScalarMomentErrorBounds

/-! Quadrature passage for the full initial-boundary entropy inequality. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology BigOperators

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

private theorem finiteEntropyProduction_integrable (hg : g.SmoothFactorTimeProfile) (n : ℕ) :
    Integrable (S.finiteEntropyProduction n) μ := by
  let ρ := g.sampledField (n+1) g.timeRho
  have hr : MemLp ρ ∞ μ := memLp_top_of_bound
    ((g.sampledField_measurable (n+1) g.timeRho hg.rho.continuous).aestronglyMeasurable) _
    (by simpa only [Real.norm_eq_abs] using g.entropy_sampled_correlation_bound n)
  have hx := S.finiteEntropyPriceField_memLp n
  have hy := S.finiteEntropyFactorField_memLp n
  have hxy := ((hr.mul (r := 2) hx).mul (r := 1) hy).integrable (by norm_num)
  have HH := (hx.integrable_sq.add (hxy.const_mul 2)).add hy.integrable_sq
  convert HH using 1
  funext w
  simp only [Pi.mul_apply,Pi.add_apply,finiteEntropyProduction,ρ]
  ring

private theorem finiteEntropyFullProduction_mass (hg : g.SmoothFactorTimeProfile) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∑ i : Fin (n+1), g.tau (n+1)*|((S.trajectory n).D i.succ).fullConditionalDissipation/2|) ≤ B := by
  obtain ⟨B,hB,hb⟩ := S.actual_dissipation_sum_budget hg
  refine ⟨B,hB,fun n => ?_⟩
  apply le_trans ?_ (hb n)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (g.tau_positive _ (Nat.succ_pos n)).le
  let d := (S.trajectory n).D i.succ
  have hd : d.rho = (g.coeff (g.time (n+1) i.succ)).rho := by
    dsimp [d]
    rw [(S.trajectory n).candidate_eq i]
    rfl
  have h := d.full_conditional_dissipation_bounds g.rhoStar g.rhoStar_lt_one.le (fun z => by
    rw [hd]; exact g.correlation _ (g.time_mem _ (Nat.succ_pos n) _) _)
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact h.2.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr g.rhoStar_lt_one.le) d.dissipation_nonnegative])

private theorem finiteEntropySourcePairing_integrable (n : ℕ)
    (hx : MemLp (S.finiteEntropyPriceSource n) 2 μ) (hy : MemLp (S.finiteEntropyFactorSource n) 2 μ) :
    Integrable (S.finiteEntropySourcePairing n) μ :=
  (((S.finiteEntropyPriceField_memLp n).mul (r := 1) hx).integrable (by norm_num)).add
    (((S.finiteEntropyFactorField_memLp n).mul (r := 1) hy).integrable (by norm_num))

private theorem finiteEntropySource_abs_mass (n : ℕ)
    (hT : MemLp (S.finiteEntropyPriceSource n) 2 μ) (hZ : MemLp (S.finiteEntropyFactorSource n) 2 μ) :
    (∫ w, |S.finiteEntropySourcePairing n w| ∂μ) ≤
      ‖(S.finiteEntropyPriceField_memLp n).toLp (S.finiteEntropyPriceField n)‖*
        ‖hT.toLp (S.finiteEntropyPriceSource n)‖+
      ‖(S.finiteEntropyFactorField_memLp n).toLp (S.finiteEntropyFactorField n)‖*
        ‖hZ.toLp (S.finiteEntropyFactorSource n)‖ := by
  have hup := (S.finiteEntropyPriceField_memLp n).mul (r := 1) hT
  have hvp := (S.finiteEntropyFactorField_memLp n).mul (r := 1) hZ
  have hI := S.finiteEntropySourcePairing_integrable n hT hZ
  have hA := integral_abs_mul_le_sqrt μ _ _ (S.finiteEntropyPriceField_memLp n) hT
  have hB := integral_abs_mul_le_sqrt μ _ _ (S.finiteEntropyFactorField_memLp n) hZ
  simp only [← real_L2_norm_sq (S.finiteEntropyPriceField_memLp n),← real_L2_norm_sq hT,
    ← real_L2_norm_sq (S.finiteEntropyFactorField_memLp n),← real_L2_norm_sq hZ,Real.sqrt_sq (norm_nonneg _)] at hA hB
  have had := integral_mono_ae hI.abs ((hup.integrable (by norm_num)).abs.add (hvp.integrable (by norm_num)).abs)
    (ae_of_all _ (fun w => abs_add_le _ _))
  have hadd := integral_add (hup.integrable (by norm_num)).abs (hvp.integrable (by norm_num)).abs
  simp only [Pi.add_apply,Pi.mul_apply,abs_mul] at had hadd
  exact (had.trans_eq hadd).trans (add_le_add hA hB)

/-- On the selected sequence, the full initial-boundary inequality
holds for the continuous time test up to a residual tending to zero. -/
theorem actual_full_entropy_discrete_limit (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β : scalarCompactTests) (hs : tsupport (β : ℝ → ℝ) ⊆ Iio g.T) (hβ : ∀ t ∈ Icc 0 g.T, 0 ≤ β t) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j,
      -(∫ t, deriv (β : ℝ → ℝ) t*S.entropy (L.index j) t)-g.initial.conditionalEntropy*β 0+
        (∫ w, β w.1*S.finiteEntropyProduction (L.index j) w ∂μ)/2 ≤
        (∫ w, β w.1*S.finiteEntropySourcePairing (L.index j) w ∂μ)+e j := by
  obtain ⟨K,hK⟩ := scalarCompactTest_lipschitz β
  obtain ⟨A,hA,hAB⟩ := S.finiteEntropyFullProduction_mass hg
  obtain ⟨B,hB,hBB⟩ := S.finiteEntropyFields_uniform_L2 hg
  obtain ⟨⟨mn,m,hm⟩,⟨zn,z,hz⟩⟩ := S.actual_full_entropy_sources_L2 L hg
  let source := fun n (i : Fin (n+1)) => ((S.trajectory n).D i.succ).fullConditionalSource
  let prod := fun n (i : Fin (n+1)) => ((S.trajectory n).D i.succ).fullConditionalDissipation/2
  let E := fun j => (K:ℝ)*g.tau (L.index j+1)*
    ((∑ i, g.tau (L.index j+1)*|prod (L.index j) i|)+(∑ i, g.tau (L.index j+1)*|source (L.index j) i|))
  have hsstep (j : ℕ) :=
    finiteCell_spatial_pairing g.T g.initial.Lx g.initial.Ly _ (g.tau_positive _ (Nat.succ_pos (L.index j)))
      (g.total_grid_time _ (Nat.succ_pos (L.index j))) (S.finiteEntropySourcePairing (L.index j))
      (source (L.index j)) (S.finiteEntropySourcePairing_integrable _ (mn j) (zn j))
      ((S.finite_full_entropy_spatial_integrals hg (L.index j)).mono (fun _ hw => hw.2))
  have hqstep (n : ℕ) :=
    finiteCell_spatial_pairing g.T g.initial.Lx g.initial.Ly _ (g.tau_positive _ (Nat.succ_pos n))
      (g.total_grid_time _ (Nat.succ_pos n)) (fun w => S.finiteEntropyProduction n w/2)
      (prod n) ((S.finiteEntropyProduction_integrable hg n).div_const 2) (by
        filter_upwards [S.finite_full_entropy_spatial_integrals hg n,ae_restrict_mem measurableSet_Ioc]
          with t hI ht
        change t ∈ Ioc 0 g.T at ht
        rw [← g.total_grid_time _ (Nat.succ_pos n)] at ht
        obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
        have hτ := g.tau_positive _ (Nat.succ_pos n)
        rw [integral_div,hI.1]
        simp only [prod,finiteCellStep_on_cell _ hτ _ i t hi])
  refine ⟨E,?_,?_⟩
  · have hm' := hm.norm.eventually (gt_mem_nhds (lt_add_one ‖m.toLp (S.limitEntropyPriceSource L)‖))
    have hz' := hz.norm.eventually (gt_mem_nhds (lt_add_one ‖z.toLp (S.limitEntropyFactorSource L)‖))
    let M := A+B*(‖m.toLp (S.limitEntropyPriceSource L)‖+1)+B*(‖z.toLp (S.limitEntropyFactorSource L)‖+1)
    have hmesh := (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g := g)).comp L.strict_index.tendsto_atTop
    have hu := (hmesh.const_mul (K:ℝ)).mul_const M
    have hupper : ∀ᶠ j in atTop, E j ≤ (K:ℝ)*g.tau (L.index j+1)*M := by
      filter_upwards [hm',hz'] with j hj hj'
      have hs := (hsstep j).2.trans (S.finiteEntropySource_abs_mass _ (mn j) (zn j))
      have hB1 := mul_le_mul (hBB (L.index j)).1 hj.le (norm_nonneg _) hB
      have hB2 := mul_le_mul (hBB (L.index j)).2 hj'.le (norm_nonneg _) hB
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg K.coe_nonneg (g.tau_positive _ (Nat.succ_pos _)).le)
      dsimp [M]
      linarith only [hAB (L.index j),hs,hB1,hB2]
    have hnonneg : ∀ᶠ j in atTop, 0 ≤ E j := Eventually.of_forall (fun j => by
      have hτ := (g.tau_positive _ (Nat.succ_pos (L.index j))).le
      exact mul_nonneg (mul_nonneg K.coe_nonneg hτ)
        (add_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg hτ (abs_nonneg _))
          (Finset.sum_nonneg fun i _ => mul_nonneg hτ (abs_nonneg _))))
    refine squeeze_zero' hnonneg hupper ?_
    simpa only [mul_zero,zero_mul,Function.comp_def] using hu
  · intro j
    let n := L.index j
    let s := S.trajectory n
    have he := s.full_entropy_initial_quadrature (diagonalPenalty_positive n).le β
      (by change _ ⊆ Iio (((n+1:ℕ):ℝ)*g.tau (n+1)); rwa [g.total_grid_time _ (Nat.succ_pos n)])
      (fun i => by
        change 0 ≤ β ((i.val:ℝ)*g.tau (n+1))
        have hτ := (g.tau_positive _ (Nat.succ_pos n)).le
        apply hβ _ ⟨mul_nonneg (Nat.cast_nonneg _) hτ,?_⟩
        rw [← g.total_grid_time _ (Nat.succ_pos n)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hτ)
      K hK
    change -(∫ t, deriv (β : ℝ → ℝ) t*S.entropy n t)-g.initial.conditionalEntropy*β 0+
        (∫ t, β t*finiteCellStep (g.tau (n+1)) (prod n) t) ≤
      (∫ t, β t*finiteCellStep (g.tau (n+1)) (source n) t)+E j at he
    rw [← (hsstep j).1 β, ← (hqstep n).1 β] at he
    have hp : (∫ w, (β : ℝ → ℝ) w.1*(S.finiteEntropyProduction n w/2) ∂μ) =
        (∫ w, (β : ℝ → ℝ) w.1*S.finiteEntropyProduction n w ∂μ)/2 := by
      rw [← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ (fun w => (mul_div_assoc _ _ _).symm)
    rw [hp] at he
    exact he

end LSV.ClassicalSelectedFiniteDensitySequence
