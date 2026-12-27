/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceBandScoreSmooth
import Foundations.Analysis.BoundedBochnerPair
import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Smooth horizontal test-score translation in bounded time norm. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)

private theorem memLp_cirPriceBandScore_iterated (n : ℕ) :
    MemLp (fun z : ℝ × ℝ => iteratedDeriv n (cirPriceBandScore j) z.1) ⊤ μe := by
  obtain ⟨C,_,hC⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le n
  have hCont := (contDiff_cirPriceBandScore j).continuous_iteratedDeriv n le_top
  exact memLp_top_of_bound (hCont.comp continuous_fst).aestronglyMeasurable C
    (ae_of_all _ fun z => hC n le_rfl j z.1)

private noncomputable def cirBoundedPriceBandDerivative (n : ℕ) : B :=
  (memLp_cirPriceBandScore_iterated (ν := ν) (rate := rate) j heavy n).toLp _

private theorem cirBoundedPriceBandDerivative_ae (n : ℕ) :
    cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy n =ᵐ[μe] fun z =>
      iteratedDeriv n (cirPriceBandScore j) z.1 :=
  (memLp_cirPriceBandScore_iterated (ν := ν) (rate := rate) j heavy n).coeFn_toLp

/-- The horizontal test-score correction in the bounded time space. -/
noncomputable def cirBochnerPriceScoreCorrection (d : ℝ) : W :=
  let b := boundedBochnerConstant τ (cirBoundedPriceBandDerivative j heavy 0)
  b-cirBochnerPriceShiftCoefficient hν hr j heavy τ d b

private noncomputable def cirBochnerPriceBandJet (k : ℕ) : W :=
  boundedBochnerConstant τ (cirBoundedPriceBandDerivative j heavy k)

private theorem hasDerivAt_cirBochnerPriceBandJet (k : ℕ) :
    HasDerivAt (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d
      (cirBochnerPriceBandJet j heavy k)) (cirBochnerPriceBandJet j heavy (k+1)) 0 := by
  let u := cirBochnerPriceBandJet (ν := ν) (rate := rate) (T := T) j heavy
  obtain ⟨C,hC,hb⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le (k+2)
  let f := iteratedDeriv k (cirPriceBandScore j)
  have hf : Differentiable ℝ f := (contDiff_cirPriceBandScore j).differentiable_iteratedDeriv k (by simp)
  have he : deriv f = iteratedDeriv (k+1) (cirPriceBandScore j) := by rw [iteratedDeriv_succ]
  have hd : Differentiable ℝ (deriv f) := by
    rw [he]
    exact (contDiff_cirPriceBandScore j).differentiable_iteratedDeriv (k+1) (by simp)
  let C₀ : ℝ≥0 := ⟨C,hC⟩
  have hLip : LipschitzWith C₀ (deriv f) := by
    apply lipschitzWith_of_nnnorm_deriv_le hd
    intro x
    change ‖deriv (deriv f) x‖ ≤ C
    rw [he,← iteratedDeriv_succ]
    exact hb (k+2) le_rfl j x
  refine hasDerivAt_cirBochnerPriceShiftCoefficient_zero hν hr j heavy τ (u k) (u (k+1))
    (fun _ z => f z.1) hC ?_
  filter_upwards [boundedBochnerConstant_ae τ (cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy k),
    boundedBochnerConstant_ae τ (cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy (k+1))] with t hu hv
  change u k t = _ at hu
  change u (k+1) t = _ at hv
  refine ⟨?_,?_,fun _ => hf,?_⟩
  · rw [hu]
    exact cirBoundedPriceBandDerivative_ae j heavy k
  · rw [hv]
    simpa only [he] using cirBoundedPriceBandDerivative_ae (ν := ν) (rate := rate) j heavy (k+1)
  · intro x y z
    have h := hLip.dist_le_mul x y
    change ‖deriv f x-deriv f y‖ ≤ (C₀ : ℝ)*|x-y|
    simpa only [Real.dist_eq,Real.norm_eq_abs] using h

/-- The correction is smooth to every finite order in the essential time
norm, by the uniform derivative bounds for the localization score. -/
theorem contDiff_cirBochnerPriceScoreCorrection (n : ℕ) :
    ContDiff ℝ n (cirBochnerPriceScoreCorrection (T := T) hν hr j heavy) := by
  let u := cirBochnerPriceBandJet (ν := ν) (rate := rate) (T := T) j heavy
  have hs := (contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain hν hr j heavy τ u n (fun k _ => hasDerivAt_cirBochnerPriceBandJet (T := T) hν hr j heavy k)).1
  exact contDiff_const.sub hs

/-- The bounded time correction is represented by the same shifted
localization score as in the spatial transposition theorem. -/
theorem cirBochnerPriceScoreCorrection_ae (d : ℝ) :
    cirBochnerPriceScoreCorrection (T := T) hν hr j heavy d =ᵐ[τ]
      fun _ => cirPriceShiftScoreCorrection ν rate j d heavy := by
  let s := cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy 0
  let b := boundedBochnerConstant τ s
  let P := cirPriceShiftCoefficientMap hν hr j d heavy
  have hSpatial : s-P s = cirPriceShiftScoreCorrection ν rate j d heavy := by
    have hs := cirBoundedPriceBandDerivative_ae (ν := ν) (rate := rate) j heavy 0
    apply Lp.ext
    filter_upwards [hs,(quasiMeasurePreserving_cirPriceShift hν hr j d heavy).ae_eq_comp hs,
      cirPriceShiftCoefficient_ae hν hr j d heavy s,Lp.coeFn_sub s (P s),
      cirPriceShiftScoreCorrection_ae (ν := ν) (rate := rate) j d heavy] with z h₀ h₁ h₂ h₃ h₄
    change P s z = _ at h₂
    change s (z.1+d,z.2) = iteratedDeriv 0 (cirPriceBandScore j) (z.1+d) at h₁
    rw [h₃,Pi.sub_apply,h₂,h₀,h₁,h₄,iteratedDeriv_zero]
  change ⇑(b-P.compLpL ⊤ τ b : W) =ᵐ[τ] _
  filter_upwards [Lp.coeFn_sub b (P.compLpL ⊤ τ b),boundedBochnerConstant_ae τ s,
    P.coeFn_compLpL b] with t h₀ h₁ h₂
  change b t = _ at h₁
  rw [h₀,Pi.sub_apply,h₂,h₁,hSpatial]

private theorem norm_top_le_of_ae_bound {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    {μ : Measure α} (b : Lp X ⊤ μ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᵐ t ∂μ, ‖b t‖ ≤ K) : ‖b‖ ≤ K := by
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable b),← ENNReal.toReal_ofReal hK]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)

/-- The derivatives of the localization correction in bounded time norm
are uniformly bounded in the center and duration at both stationary weights. -/
theorem exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le_all_intervals (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j heavy (T' : ℝ),
      ‖iteratedDeriv k (cirBochnerPriceScoreCorrection (T := T') hν hr j heavy) 0‖ ≤ K := by
  obtain ⟨K,hK,hJet⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le n
  refine ⟨K,hK,?_⟩
  intro k hk j heavy T'
  let μt := volume.restrict (Ioc 0 T')
  let u := cirBochnerPriceBandJet (ν := ν) (rate := rate) (T := T') j heavy
  let P (d : ℝ) := cirBochnerPriceShiftCoefficient hν hr j heavy μt d
  let f (d : ℝ) := P d (u 0)
  have hP : P 0 = ContinuousLinearMap.id ℝ (Lp (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) ⊤ μt) := cirBochnerPriceShiftCoefficient_zero hν hr j heavy μt
  cases k with
  | zero =>
    change ‖u 0-P 0 (u 0)‖ ≤ K
    simpa only [hP,ContinuousLinearMap.id_apply,sub_self,norm_zero] using hK
  | succ k =>
    have h := contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain hν hr j heavy μt u (k+1)
      (fun i _ => hasDerivAt_cirBochnerPriceBandJet (T := T') hν hr j heavy i)
    have he : iteratedDeriv (k+1) f 0 = u (k+1) := by
      have he := congrFun (h.2 (k+1) le_rfl) 0
      exact he.trans (DFunLike.congr_fun hP (u (k+1)))
    change ‖iteratedDeriv (k+1) (fun d => u 0-f d) 0‖ ≤ K
    rw [iteratedDeriv_const_sub (f := f) (x := 0) (Nat.zero_lt_succ k) (u 0),iteratedDeriv_neg (k+1) f,norm_neg,he]
    apply norm_top_le_of_ae_bound _ hK
    have hb : ‖cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy (k+1)‖ ≤ K := by
      apply norm_top_le_of_ae_bound _ hK
      filter_upwards [cirBoundedPriceBandDerivative_ae (ν := ν) (rate := rate) j heavy (k+1)] with z hz
      rw [hz]
      exact hJet (k+1) hk j z.1
    filter_upwards [boundedBochnerConstant_ae μt (cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy (k+1))]
      with t ht
    have hbt : u (k+1) t = _ := ht
    rwa [hbt]

/-- The derivatives of the localization correction in bounded time norm
are uniformly bounded in the center and at both stationary weights. -/
theorem exists_norm_iteratedDeriv_cirBochnerPriceScoreCorrection_zero_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ n, ∀ j heavy,
      ‖iteratedDeriv k (cirBochnerPriceScoreCorrection (T := T) hν hr j heavy) 0‖ ≤ K := by
  obtain ⟨K,hK,hJet⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le n
  refine ⟨K,hK,?_⟩
  intro k hk j heavy
  let u := cirBochnerPriceBandJet (ν := ν) (rate := rate) (T := T) j heavy
  let P (d : ℝ) := cirBochnerPriceShiftCoefficient hν hr j heavy τ d
  let f (d : ℝ) := P d (u 0)
  have hP : P 0 = ContinuousLinearMap.id ℝ (Lp (Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)) ⊤ τ) := cirBochnerPriceShiftCoefficient_zero hν hr j heavy τ
  cases k with
  | zero =>
    change ‖u 0-P 0 (u 0)‖ ≤ K
    simpa only [hP,ContinuousLinearMap.id_apply,sub_self,norm_zero] using hK
  | succ k =>
    have h := contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain hν hr j heavy τ u (k+1)
      (fun i _ => hasDerivAt_cirBochnerPriceBandJet (T := T) hν hr j heavy i)
    have he : iteratedDeriv (k+1) f 0 = u (k+1) := by
      have he := congrFun (h.2 (k+1) le_rfl) 0
      exact he.trans (DFunLike.congr_fun hP (u (k+1)))
    change ‖iteratedDeriv (k+1) (fun d => u 0-f d) 0‖ ≤ K
    rw [iteratedDeriv_const_sub (f := f) (x := 0) (Nat.zero_lt_succ k) (u 0),iteratedDeriv_neg (k+1) f,norm_neg,he]
    apply norm_top_le_of_ae_bound _ hK
    have hb : ‖cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy (k+1)‖ ≤ K := by
      apply norm_top_le_of_ae_bound _ hK
      filter_upwards [cirBoundedPriceBandDerivative_ae (ν := ν) (rate := rate) j heavy (k+1)] with z hz
      rw [hz]
      exact hJet (k+1) hk j z.1
    filter_upwards [boundedBochnerConstant_ae τ (cirBoundedPriceBandDerivative (ν := ν) (rate := rate) j heavy (k+1))]
      with t ht
    have hbt : u (k+1) t = _ := ht
    rwa [hbt]

end DufetelleMath.MathematicalFinance
