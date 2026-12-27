/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.DoobL2Finite
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Doob square inequality for continuous paths

Continuity and Fatou transfer the finite-grid estimates to the path norm.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite grid maxima converge to the supremum norm of the same
continuous path. The grids need not be nested. -/
theorem continuousPath_grid_max_tendsto {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] [Nonempty ι]
    (f : C(ι,ℝ)) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) ())
      atTop (𝓝 ‖f‖) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty)
    f.continuous.norm.continuousOn
  have he : ‖f t‖=‖f‖ := le_antisymm (f.norm_coe_le_norm t)
    ((f.norm_le (norm_nonneg _)).mpr (fun s => ht (Set.mem_univ s)))
  obtain ⟨k,hk,hlim⟩ := ha t
  have hlo (n) : ‖f (τ n (k n))‖≤
      nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) () :=
    le_nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖)
      (N n+1) (k n) (by have := hk n; omega) ()
  have hhi (n) : nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) ()≤‖f‖ :=
    nonnegativeRunningMax_le _ _ _ _ (norm_nonneg _) (fun k _ => f.norm_coe_le_norm _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds hlo hhi
  simpa only [he,Function.comp_def] using (f.continuous.norm.tendsto t).comp hlim

/-- Fatou transfers a nonnegative integral bound through pointwise a.e.
convergence. Integrability of the limit is a conclusion. -/
theorem nonnegative_integral_budget_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hi : ∀ n,Integrable (f n) μ) (hn : ∀ n ω,0≤f n ω)
    (hb : ∀ n,(∫ ω,f n ω ∂μ)≤C)
    (hgm : AEStronglyMeasurable g μ) (hg0 : ∀ ω,0≤g ω)
    (hl : ∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ (∫ ω,g ω ∂μ)≤C := by
  have he : (∫⁻ ω,ENNReal.ofReal (g ω) ∂μ)≤ENNReal.ofReal C := by
    have ht := hl.mono (fun ω h => ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
    calc
      _ = ∫⁻ ω,liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂μ :=
        lintegral_congr_ae (ht.mono (fun _ h => h.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ ω,ENNReal.ofReal (f n ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
  have hgi : Integrable g μ := by
    refine ⟨hgm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hg0 _)] using he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

private theorem continuousPath_square_maximal_of_grid {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (C : ℝ) (hC : 0 ≤ C)
    (hGi : ∀ n,MemLp (nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) (N n+1)) 2 μ)
    (hGb : ∀ n,(∫ ω,(nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) (N n+1) ω)^2 ∂μ)≤C) :
    Integrable (fun ω => ‖X ω‖^2) μ ∧ (∫ ω,‖X ω‖^2 ∂μ)≤C := by
  let G := fun n => nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) (N n+1)
  apply nonnegative_integral_budget_of_ae_tendsto μ (fun n ω => (G n ω)^2)
    (fun ω => ‖X ω‖^2) C hC
    (fun n => (hGi n).integrable_sq) (fun _ _ => sq_nonneg _) hGb
    (hXm.norm.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _)
  apply ae_of_all
  intro ω
  have he (n k) : nonnegativeRunningMax (fun k (_ : Unit) => ‖X ω (τ n k)‖) k ()=
      nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) k ω := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [nonnegativeRunningMax,ih]
  simpa only [he] using (continuousPath_grid_max_tendsto (X ω) τ N ha).pow 2

/-- Doob's L2 inequality for a measurable continuous-path martingale.
The supremum is its actual path norm, and its square integrability is proved
from coordinate L2 moments, rather than assumed. -/
theorem continuous_martingale_square_maximal {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ) (hX2 : ∀ t,MemLp (fun ω => X ω t) 2 μ)
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n,Monotone (τ n)) (hend : ∀ n,τ n (N n)=tend)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Integrable (fun ω => ‖X ω‖^2) μ ∧
      (∫ ω,‖X ω‖^2 ∂μ)≤4*(∫ ω,(X ω tend)^2 ∂μ) := by
  let G := fun n => nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) (N n+1)
  have hGi (n) : MemLp (G n) 2 μ := by
    let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      ⟨fun k => ℱ (τ n k),fun i j hij => ℱ.mono (hτ n hij),fun k => ℱ.le (τ n k)⟩
    exact nonnegativeRunningMax_memLp_two μ 𝒢 _ (fun k => (hX.stronglyMeasurable _).norm)
      (fun k => (hX2 _).norm) (N n+1)
  have hGb (n) : (∫ ω,(G n ω)^2 ∂μ)≤4*(∫ ω,(X ω tend)^2 ∂μ) := by
    simpa only [hend] using martingale_grid_square_maximal μ ℱ _ hX hX2 (τ n) (hτ n) (N n)
  exact continuousPath_square_maximal_of_grid μ X hXm τ N ha _
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))) hGi hGb

/-- Doob's continuous-path L² inequality also applies to a nonnegative
submartingale. This formulation can be applied to the square of a
martingale when proving a fourth-moment budget. -/
theorem continuous_nonnegative_submartingale_square_maximal {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Submartingale (fun t ω => X ω t) ℱ μ) (hX2 : ∀ t,MemLp (fun ω => X ω t) 2 μ)
    (hX₀ : ∀ ω t,0 ≤ X ω t)
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n,Monotone (τ n)) (hend : ∀ n,τ n (N n)=tend)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Integrable (fun ω => ‖X ω‖^2) μ ∧
      (∫ ω,‖X ω‖^2 ∂μ)≤4*(∫ ω,(X ω tend)^2 ∂μ) := by
  let 𝒢 (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => ℱ (τ n k),fun i j hij => ℱ.mono (hτ n hij),fun k => ℱ.le (τ n k)⟩
  have hNorm (n : ℕ) : (fun k ω => ‖X ω (τ n k)‖) = fun k ω => X ω (τ n k) :=
    funext (fun k => funext (fun ω => Real.norm_of_nonneg (hX₀ _ _)))
  apply continuousPath_square_maximal_of_grid μ X hXm τ N ha _
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
  · intro n
    rw [hNorm n]
    exact nonnegativeRunningMax_memLp_two μ (𝒢 n) _ (fun k => hX.stronglyAdapted (τ n k))
      (fun k => hX2 (τ n k)) (N n+1)
  · intro n
    have hSub : Submartingale (fun k ω => X ω (τ n k)) (𝒢 n) μ :=
      ⟨fun k => hX.stronglyAdapted (τ n k),fun i j hij => hX.ae_le_condExp (hτ n hij),
        fun k => hX.integrable (τ n k)⟩
    rw [hNorm n]
    simpa only [hend] using submartingale_runningMax_square_bound μ (𝒢 n) _ hSub
      (fun k => hX2 (τ n k)) (N n)

/-- A small terminal square budget controls the entire continuous path in
probability. This is the residual estimate needed after truncating the
characteristics; no moment of the initial spatial coordinate occurs. -/
theorem continuous_martingale_maximal_probability
    {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ)
    (hX2 : ∀ t, MemLp (fun ω => X ω t) 2 μ)
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n)=tend)
    (ha : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n≤N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (ε : ℝ) (hε : 0 < ε) :
    ε^2 * μ.real {ω | ε ≤ ‖X ω‖} ≤
      4 * (∫ ω, (X ω tend)^2 ∂μ) := by
  obtain ⟨hi, hb⟩ := continuous_martingale_square_maximal μ ℱ X hXm
    hX hX2 tend τ N hτ hend ha
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => sq_nonneg ‖X ω‖)) hi (ε^2)
  have he : {ω | ε^2 ≤ ‖X ω‖^2} = {ω | ε ≤ ‖X ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg (X ω)]
    · intro h
      exact pow_le_pow_left₀ hε.le h 2
  rw [he] at hm
  exact hm.trans hb

/-- Doob's continuous-path square bound requires only the terminal `L²` moment
when the terminal time is greatest. Earlier moments follow from conditional
expectation of the terminal variable. -/
theorem continuous_martingale_square_maximal_of_terminal_memLp {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι, ℝ)] [BorelSpace C(ι, ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι, ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ)
    (tend : ι) (htend : ∀ t, t ≤ tend) (hXT : MemLp (fun ω => X ω tend) 2 μ)
    (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n) = tend)
    (ha : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n ≤ N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Integrable (fun ω => ‖X ω‖ ^ 2) μ ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ 4 * (∫ ω, (X ω tend) ^ 2 ∂μ) := by
  have hX2 (t : ι) : MemLp (fun ω => X ω t) 2 μ :=
    (hXT.condExp (m := ℱ t) (by norm_num)).ae_eq (hX.condExp_ae_eq (htend t))
  exact continuous_martingale_square_maximal μ ℱ X hXm hX hX2 tend τ N hτ hend ha

/-- A continuous martingale with an integrable fourth power at the
terminal date has an integrable fourth power of its path supremum.
Apply the nonnegative submartingale estimate to its square. -/
theorem continuous_martingale_fourth_maximal_of_terminal_memLp {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ)
    (tend : ι) (htend : ∀ t, t ≤ tend) (hXT : MemLp (fun ω => X ω tend) 4 μ)
    (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n,Monotone (τ n)) (hend : ∀ n,τ n (N n)=tend)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Integrable (fun ω => ‖X ω‖^4) μ ∧
      (∫ ω,‖X ω‖^4 ∂μ) ≤ 4*(∫ ω,(X ω tend)^4 ∂μ) := by
  let Y := fun ω => (X ω)^2
  have hYm : Measurable Y := (continuous_id.pow 2).measurable.comp hXm
  have hY₀ (ω : Ω) (t : ι) : 0 ≤ Y ω t := sq_nonneg _
  have hX₄ (t : ι) : MemLp (fun ω => X ω t) 4 μ :=
    (hXT.condExp (m := ℱ t) (by norm_num)).ae_eq (hX.condExp_ae_eq (htend t))
  have hX₂ (t : ι) : MemLp (fun ω => X ω t) 2 μ := (hX₄ t).mono_exponent (by norm_num)
  have hY₂ (t : ι) : MemLp (fun ω => Y ω t) 2 μ := by
    have hMeas : AEStronglyMeasurable (fun ω => Y ω t) μ :=
      (((hX.stronglyAdapted t).mono (ℱ.le t)).pow 2).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hMeas).mpr
    have hi := (hX₄ t).integrable_norm_rpow (by norm_num) (by norm_num)
    have hPow (x : ℝ) : |x|^4 = (x^2)^2 := by
      calc
        _ = (|x|^2)^2 := by rw [← pow_mul]
        _ = _ := by rw [sq_abs]
    have hEq : (fun ω => ‖X ω t‖^((4 : ℝ≥0∞).toReal)) = fun ω => (Y ω t)^2 := by
      funext ω
      change ‖X ω t‖^((4 : ℝ≥0∞).toReal) = ((X ω t)^2)^2
      rw [ENNReal.toReal_ofNat,Real.norm_eq_abs,show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast]
      exact hPow _
    rw [← hEq]
    exact hi
  have hY : Submartingale (fun t ω => Y ω t) ℱ μ := by
    refine ⟨fun t => (hX.stronglyAdapted t).pow 2,?_,fun t => (hX₂ t).integrable_sq⟩
    intro s t hst
    have hInt : Integrable (fun ω => ‖X ω t‖^(2:ℝ)) μ := by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using (hX₂ t).integrable_sq
    have h := Integrable.norm_condExp_rpow_le (m := ℱ s) (p := 2) (by norm_num) hInt
    filter_upwards [h,hX.condExp_ae_eq hst] with ω hJensen hM
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,Pi.pow_apply,hM,Y,ContinuousMap.pow_apply] using hJensen
  have hNorm (ω : Ω) : ‖Y ω‖ = ‖X ω‖^2 := by
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty)
      (X ω).continuous.norm.continuousOn
    have he : ‖X ω t‖ = ‖X ω‖ := le_antisymm ((X ω).norm_coe_le_norm t)
      (((X ω).norm_le (norm_nonneg _)).mpr (fun u => ht (Set.mem_univ u)))
    refine le_antisymm (((Y ω).norm_le (sq_nonneg _)).mpr (fun u => ?_)) ?_
    · change ‖(X ω u)^2‖ ≤ _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((X ω).norm_coe_le_norm _) _
    · rw [← he,← norm_pow]
      exact (Y ω).norm_coe_le_norm t
  obtain ⟨hi,hBound⟩ := continuous_nonnegative_submartingale_square_maximal μ ℱ Y hYm hY hY₂
    hY₀ tend τ N hτ hend ha
  have hPath (ω : Ω) : ‖Y ω‖^2 = ‖X ω‖^4 := by rw [hNorm,← pow_mul]
  have hEnd (ω : Ω) : (Y ω tend)^2 = (X ω tend)^4 := by
    change ((X ω tend)^2)^2 = _
    rw [← pow_mul]
  exact ⟨by simpa only [hPath] using hi, by simpa only [hPath,hEnd] using hBound⟩

end
end LSV
