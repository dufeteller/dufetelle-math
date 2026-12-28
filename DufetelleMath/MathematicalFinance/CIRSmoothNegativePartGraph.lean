/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmoothNegativePartCore
import Foundations.Analysis.BoundedScalarProductLimit
import Foundations.Analysis.FiniteBochnerCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-! Extend smooth negative-part testing to the closed CIR energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "J" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)

private noncomputable def spatialJetCoordinate (i : Fin 3) : J →L[ℝ] H :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).compLpL 2 μ

omit [IsLocallyFiniteMeasure μ] in
private theorem spatialJetCoordinate_ae (i : Fin 3) (u : J) :
    spatialJetCoordinate i u =ᵐ[μ] fun x => u x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).coeFn_compLpL u

private theorem lipschitz_smoothNegativePart (ε : ℝ) : LipschitzWith 1 (smoothNegativePart ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_smoothNegativePart ε x).differentiableAt)
  intro x
  exact_mod_cast abs_deriv_smoothNegativePart_le ε x

private theorem smoothNegativePart_deriv_jet (ε : ℝ) (f : (ℝ × ℝ) → ℝ) (hf : Differentiable ℝ f)
    (x : ℝ × ℝ) (i : Fin 3) (hi : i ≠ 0) :
    cirEnergyJet ν rate (smoothNegativePart ε ∘ f) x i =
      deriv (smoothNegativePart ε) (f x) * cirEnergyJet ν rate f x i := by
  have he := (hasDerivAt_smoothNegativePart ε (f x)).comp_hasFDerivAt x (hf x).hasFDerivAt
  have hD (p : ℝ × ℝ) :
      fderiv ℝ (smoothNegativePart ε ∘ f) x p =
        deriv (smoothNegativePart ε) (f x) * fderiv ℝ f x p := by
    rw [he.fderiv,(hasDerivAt_smoothNegativePart ε (f x)).deriv]
    rfl
  fin_cases i
  · exact (hi rfl).elim
  · change Real.sqrt (rate*x.2/ν)*fderiv ℝ (smoothNegativePart ε ∘ f) x (1,0) =
      _ * (Real.sqrt (rate*x.2/ν)*fderiv ℝ f x (1,0))
    rw [hD]
    ring
  · change Real.sqrt x.2*fderiv ℝ (smoothNegativePart ε ∘ f) x (0,1) =
      _ * (Real.sqrt x.2*fderiv ℝ f x (0,1))
    rw [hD]
    ring

/-- Smooth negative-part truncation acts on the entire weighted graph.
The weighted gradient coordinates follow the ordinary weak chain rule. -/
theorem exists_cirClosedEnergyGraph_smoothNegativePart {ε : ℝ} (hε : 0 < ε) (u : V) :
    ∃ v : V, ‖v‖ ≤ ‖u‖ ∧
      cirClosedEnergyGraph_component ν rate μ 0 v =ᵐ[μ]
        (fun x => smoothNegativePart ε (cirClosedEnergyGraph_component ν rate μ 0 u x)) ∧
      ∀ i : Fin 3, i ≠ 0 →
        cirClosedEnergyGraph_component ν rate μ i v =ᵐ[μ] fun x =>
          deriv (smoothNegativePart ε) (cirClosedEnergyGraph_component ν rate μ 0 u x) *
            cirClosedEnergyGraph_component ν rate μ i u x := by
  classical
  let T := cirInteriorTestJetLinearMap ν rate μ
  have hU : u.val ∈ closure (Set.range T) := u.property
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp hU
  have hP (i : Fin 3) : Tendsto (fun n => spatialJetCoordinate i (f n)) atTop
      (𝓝 (spatialJetCoordinate i u.val)) :=
    (spatialJetCoordinate i).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨m,hm,hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hP 0)).exists_seq_tendsto_ae
  choose v hv using hf
  let Q := fun n => T (v (m n))
  have hQ : Tendsto Q atTop (𝓝 u.val) := by
    simpa only [Q,hv,Function.comp_def] using hlim.comp hm.tendsto_atTop
  have hq₀ : ∀ᵐ x ∂μ, Tendsto (fun n => spatialJetCoordinate 0 (Q n) x) atTop
      (𝓝 (spatialJetCoordinate 0 u.val x)) := by
    simpa only [Q,hv] using hae
  have hF : Continuous (deriv (smoothNegativePart ε)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_smoothNegativePart ε)).2).continuous
  let d (q : J) (x : ℝ × ℝ) := deriv (smoothNegativePart ε) (spatialJetCoordinate 0 q x)
  let bMem (q : J) : MemLp (d q) ⊤ μ :=
    memLp_top_of_bound (hF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) 1
      (ae_of_all _ fun x => abs_deriv_smoothNegativePart_le ε (spatialJetCoordinate 0 q x))
  let b (q : J) := (bMem q).toLp (d q)
  have hb (q : J) : ‖b q‖ ≤ 1 := by
    rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _),← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    rw [← ENNReal.ofReal_one]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [(bMem q).coeFn_toLp] with x hx
    rw [hx]
    exact abs_deriv_smoothNegativePart_le ε _
  let a₀ (q : J) := (lipschitz_smoothNegativePart ε).compLp (smoothNegativePart_zero_of_nonneg hε le_rfl)
    (spatialJetCoordinate 0 q)
  let a (q : J) (i : Fin 3) := if i = 0 then a₀ q else bochnerScalarMul (b q) (spatialJetCoordinate i q)
  let W (q : J) := assembleBochnerCoordinates (a q)
  have hbAE : ∀ᵐ x ∂μ, Tendsto (fun n => b (Q n) x) atTop (𝓝 (b u.val x)) := by
    filter_upwards [hq₀,(bMem u.val).coeFn_toLp,ae_all_iff.2 (fun n => (bMem (Q n)).coeFn_toLp)] with x hx h₀ hn
    have H₀ : b u.val x = d u.val x := h₀
    have Hn (n : ℕ) : b (Q n) x = d (Q n) x := hn n
    simp only [H₀,Hn,d]
    exact hF.continuousAt.tendsto.comp hx
  have hCoord (i : Fin 3) : Tendsto (fun n => a (Q n) i) atTop (𝓝 (a u.val i)) := by
    by_cases hi : i = 0
    · simp only [a,hi,ite_true]
      exact ((lipschitz_smoothNegativePart ε).continuous_compLp _).continuousAt.tendsto.comp
        ((spatialJetCoordinate 0).continuous.continuousAt.tendsto.comp hQ)
    · simp only [a,ite_eq_right hi]
      exact tendsto_bochnerScalarMul_two_of_ae (fun n => b (Q n)) (b u.val)
        (fun n => spatialJetCoordinate i (Q n)) (spatialJetCoordinate i u.val)
        (Eventually.of_forall fun n => hb (Q n)) (hb u.val) hbAE
        ((spatialJetCoordinate i).continuous.continuousAt.tendsto.comp hQ)
  have hW : Tendsto (fun n => W (Q n)) atTop (𝓝 (W u.val)) := tendsto_assembleBochnerCoordinates hCoord
  have haTest (w : cirInteriorTests) (i : Fin 3) :
      a (T w) i =ᵐ[μ] fun x => cirEnergyJet ν rate (cirInteriorTest_smoothNegativePart hε w).val x i := by
    have hc (k : Fin 3) := (spatialJetCoordinate_ae k (T w)).trans
      ((memLp_cirEnergyJet ν rate μ w).coeFn_toLp.mono fun x hx => congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r k) hx)
    by_cases hi : i = 0
    · subst i
      simp only [a,ite_true]
      filter_upwards [(lipschitz_smoothNegativePart ε).coeFn_compLp (smoothNegativePart_zero_of_nonneg hε le_rfl)
        (spatialJetCoordinate 0 (T w)),hc 0] with x hx hy
      rw [hx,Function.comp_apply,hy]
      rfl
    · simp only [a,ite_eq_right hi]
      filter_upwards [bochnerScalarMul_ae (b (T w)) (spatialJetCoordinate i (T w)),
        (bMem (T w)).coeFn_toLp,hc 0,hc i] with x hx hb' hval hj
      rw [hx,hj,hb']
      change deriv (smoothNegativePart ε) (spatialJetCoordinate 0 (T w) x)*_ = _
      rw [hval]
      exact (smoothNegativePart_deriv_jet ε w.val ((show ContDiff ℝ ∞ w.val from w.property.1).differentiable (by simp)) x i hi).symm
  have hTest (w : cirInteriorTests) : W (T w) = T (cirInteriorTest_smoothNegativePart hε w) := by
    apply Lp.ext
    filter_upwards [assembleBochnerCoordinates_ae (a (T w)),ae_all_iff.2 (haTest w),
      (memLp_cirEnergyJet ν rate μ (cirInteriorTest_smoothNegativePart hε w)).coeFn_toLp] with x hx hi hz
    rw [show W (T w) x = _ from hx,show T (cirInteriorTest_smoothNegativePart hε w) x = _ from hz]
    ext i
    exact hi i
  have hMem : W u.val ∈ cirClosedEnergyGraph ν rate μ := by
    apply (T.range.isClosed_topologicalClosure).mem_of_tendsto hW
    exact Eventually.of_forall fun n => by
      change W (T (v (m n))) ∈ _
      rw [hTest]
      exact Submodule.le_topologicalClosure _ ⟨_,rfl⟩
  let g : V := ⟨W u.val,hMem⟩
  have hn : ‖g‖ ≤ ‖u‖ := by
    have hh := hW.norm
    have hB (n : ℕ) : ‖W (Q n)‖ ≤ ‖Q n‖ := by
      change ‖W (T (v (m n)))‖ ≤ ‖T (v (m n))‖
      rw [hTest]
      exact cirInteriorTestJet_smoothNegativePart_norm_le μ hε _
    exact le_of_tendsto_of_tendsto' hh hQ.norm hB
  have hobs (i : Fin 3) : cirClosedEnergyGraph_component ν rate μ i g =ᵐ[μ] a u.val i := by
    filter_upwards [spatialJetCoordinate_ae i (W u.val),assembleBochnerCoordinates_ae (a u.val)] with x hx hy
    change spatialJetCoordinate i (W u.val) x = _
    rw [hx,show W u.val x = _ from hy]
  refine ⟨g,hn,(hobs 0).trans ?_,fun i hi => (hobs i).trans ?_⟩
  · simp only [a,ite_true,a₀]
    exact (lipschitz_smoothNegativePart ε).coeFn_compLp _ _
  · simp only [a,ite_eq_right hi]
    filter_upwards [bochnerScalarMul_ae (b u.val) (spatialJetCoordinate i u.val),
      (bMem u.val).coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl

end DufetelleMath.MathematicalFinance
