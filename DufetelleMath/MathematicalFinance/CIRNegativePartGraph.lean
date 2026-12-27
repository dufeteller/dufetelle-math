/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmoothNegativePartGraph

/-! The exact negative part belongs to the closed CIR energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "J" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ

private noncomputable def negativePartStep (r : ℝ) : ℝ := if r < 0 then -1 else 0

private theorem abs_negativePartStep_le (r : ℝ) : |negativePartStep r| ≤ 1 := by
  by_cases h : r < 0 <;> simp [negativePartStep,h]

private theorem measurable_negativePartStep : Measurable negativePartStep :=
  measurable_const.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const

private theorem tendsto_deriv_smoothNegativePart (x : ℝ) :
    Tendsto (fun n : ℕ => deriv (smoothNegativePart (1/((n:ℝ)+1))) x) atTop (𝓝 (negativePartStep x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x < 0
  · have hp : 0 < -x := neg_pos.mpr hx
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn
    have hε : 0 < 1/((n:ℝ)+1) := by positivity
    change negativePartStep x = deriv (smoothNegativePart (1/((n:ℝ)+1))) x
    rw [(hasDerivAt_smoothNegativePart _ x).deriv,negativePartStep,ite_eq_left hx,
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by simpa only [one_mul] using hn.le))]
  · exact Eventually.of_forall fun n => by
      have hp : -x ≤ 0 := neg_nonpos.mpr (le_of_not_gt hx)
      have hd : 0 ≤ 1/((n:ℝ)+1) := by positivity
      change negativePartStep x = deriv (smoothNegativePart (1/((n:ℝ)+1))) x
      rw [(hasDerivAt_smoothNegativePart _ x).deriv,negativePartStep,ite_eq_right hx,
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hp hd),neg_zero]

private theorem tendsto_smoothNegativePart (x : ℝ) :
    Tendsto (fun n : ℕ => smoothNegativePart (1/((n:ℝ)+1)) x) atTop (𝓝 (max (-x) 0)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have he := smoothNegativePart_error (show 0 < 1/((n:ℝ)+1) by positivity) x
  rw [max_comm] at he
  change dist (smoothNegativePart (1/((n:ℝ)+1)) x) (max (-x) 0) ≤ _
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he.2.1)]
  exact he.2.2

private theorem jetCoordinate_ae (i : Fin 3) (u : V) :
    S i u =ᵐ[μ] fun x => u.val x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).coeFn_compLpL u.val

/-- Weak negative-part derivatives are obtained by restricting the
original energy derivatives to the strictly negative part of the state. -/
theorem exists_cirClosedEnergyGraph_negativePart (u : V) :
    ∃ v : V, ‖v‖ ≤ ‖u‖ ∧ S 0 v = Lp.negPart (S 0 u) ∧
      ∀ (i : Fin 3), i ≠ 0 → S i v =ᵐ[μ] fun x =>
        (if S 0 u x < 0 then -1 else 0) * S i u x := by
  classical
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp only [e]; positivity
  have hApprox (n : ℕ) := exists_cirClosedEnergyGraph_smoothNegativePart (he n) u
  choose v hv using hApprox
  let X := S 0 u
  let β (n : ℕ) (x : ℝ × ℝ) := deriv (smoothNegativePart (e n)) (X x)
  let β₀ (x : ℝ × ℝ) := negativePartStep (X x)
  let hmem (n : ℕ) : MemLp (β n) ⊤ μ :=
    memLp_top_of_bound (((contDiff_infty_iff_deriv.mp (contDiff_smoothNegativePart (e n))).2.continuous).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable X)) 1 (ae_of_all _ fun x => abs_deriv_smoothNegativePart_le (e n) (X x))
  let hmem₀ : MemLp β₀ ⊤ μ :=
    memLp_top_of_bound (measurable_negativePartStep.comp_aemeasurable (Lp.aestronglyMeasurable X).aemeasurable).aestronglyMeasurable
      1 (ae_of_all _ fun x => abs_negativePartStep_le (X x))
  let b (n : ℕ) := (hmem n).toLp (β n)
  let b₀ := hmem₀.toLp β₀
  have hBound (c : Lp ℝ ⊤ μ) {r : (ℝ × ℝ) → ℝ} (hc : c =ᵐ[μ] r) (hr : ∀ x, |r x| ≤ 1) : ‖c‖ ≤ 1 := by
    rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _),← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    rw [← ENNReal.ofReal_one]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hc] with x hx
    rw [hx]
    exact hr x
  have hb₀ : ‖b₀‖ ≤ 1 := hBound b₀ hmem₀.coeFn_toLp (fun x => abs_negativePartStep_le (X x))
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := hBound (b n) (hmem n).coeFn_toLp
    (fun x => abs_deriv_smoothNegativePart_le (e n) (X x))
  have hB : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (b₀ x)) := by
    filter_upwards [ae_all_iff.2 (fun n => (hmem n).coeFn_toLp),hmem₀.coeFn_toLp] with x hx h₀
    have e₀ : b₀ x = β₀ x := h₀
    have en (n : ℕ) : b n x = β n x := hx n
    simpa only [e₀,en,β,β₀,e] using tendsto_deriv_smoothNegativePart (X x)
  let W (i : Fin 3) := if i = 0 then Lp.negPart X else bochnerScalarMul b₀ (S i u)
  have hCoord (i : Fin 3) : Tendsto (fun n => S i (v n)) atTop (𝓝 (W i)) := by
    by_cases hi : i = 0
    · subst i
      simp only [W,ite_true]
      let F (n : ℕ) (x : ℝ × ℝ) := smoothNegativePart (e n) (X x)
      have hI : Integrable (fun x => 4*‖X x‖^2) μ := by
        have hN := (Lp.memLp X).norm
        have hSq : Integrable (fun x => ‖X x‖^2) μ := by
          exact (hN.integrable_mul hN).congr (ae_of_all _ fun x => by change ‖X x‖*‖X x‖ = ‖X x‖^2; ring)
        exact hSq.const_mul _
      apply tendsto_Lp_two_of_dominated_convergence _ _ F (fun x => 4*‖X x‖^2)
        (fun n => (hv n).2.1.symm) hI
      · exact Eventually.of_forall fun n => (Lp.coeFn_negPart_eq_max X).mono fun x hx => by
          have hh := smoothNegativePart_error (he n) (X x)
          have hA : ‖F n x‖ ≤ ‖X x‖ := by
            rw [Real.norm_of_nonneg hh.1,Real.norm_eq_abs]
            exact hh.2.1.trans (max_le (abs_nonneg _) (neg_le_abs _))
          have hV : ‖(Lp.negPart X) x‖ ≤ ‖X x‖ := by
            rw [hx,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
            exact max_le (neg_le_abs _) (abs_nonneg _)
          have hN := (norm_sub_le (F n x) (Lp.negPart X x)).trans (add_le_add hA hV)
          exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (by ring)
      · exact (Lp.coeFn_negPart_eq_max X).mono fun x hx => by
          rw [hx]
          exact tendsto_smoothNegativePart (X x)
    · simp only [W,ite_eq_right hi]
      have hlim := tendsto_bochnerScalarMul_two_of_ae b b₀ (fun _ : ℕ => S i u) (S i u)
        (Eventually.of_forall hb) hb₀ hB tendsto_const_nhds
      refine hlim.congr fun n => Lp.ext ?_
      filter_upwards [bochnerScalarMul_ae (b n) (S i u),(hmem n).coeFn_toLp,(hv n).2.2 i hi] with x hx hb' hv'
      rw [hx,hb',hv']
      rfl
  let w := assembleBochnerCoordinates W
  have hw (n : ℕ) : assembleBochnerCoordinates (fun i => S i (v n)) = (v n).val := by
    apply Lp.ext
    filter_upwards [assembleBochnerCoordinates_ae (fun i => S i (v n)),ae_all_iff.2 (jetCoordinate_ae · (v n))]
      with x hx hi
    rw [hx]
    ext i
    exact hi i
  have hLim : Tendsto (fun n => (v n).val) atTop (𝓝 w) :=
    (tendsto_assembleBochnerCoordinates hCoord).congr hw
  have hwV : w ∈ cirClosedEnergyGraph ν rate μ :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure.mem_of_tendsto hLim
      (Eventually.of_forall fun n => (v n).property)
  let q : V := ⟨w,hwV⟩
  have hq : ‖q‖ ≤ ‖u‖ := le_of_tendsto' hLim.norm (fun n => (hv n).1)
  have hObs (i : Fin 3) : S i q =ᵐ[μ] W i := by
    filter_upwards [jetCoordinate_ae i q,assembleBochnerCoordinates_ae W] with x hx hw'
    rw [hx,show q.val x = _ from hw']
  refine ⟨q,hq,Lp.ext (by simpa only [W,ite_true,X] using hObs 0),fun i hi => (hObs i).trans ?_⟩
  simp only [W,ite_eq_right hi]
  filter_upwards [bochnerScalarMul_ae b₀ (S i u),hmem₀.coeFn_toLp] with x hx hi'
  rw [hx,hi']
  rfl

end DufetelleMath.MathematicalFinance
