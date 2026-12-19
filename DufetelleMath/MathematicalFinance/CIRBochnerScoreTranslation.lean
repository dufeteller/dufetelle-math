import DufetelleMath.MathematicalFinance.CIRPriceBandScoreSmooth
import Foundations.Analysis.BoundedBochnerPair
import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientDerivative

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

/-- The correction is smooth to every finite order in the essential time
norm, by the uniform derivative bounds for the localization score. -/
theorem contDiff_cirBochnerPriceScoreCorrection (n : ℕ) :
    ContDiff ℝ n (cirBochnerPriceScoreCorrection (T := T) hν hr j heavy) := by
  let u (k : ℕ) : W := boundedBochnerConstant τ (cirBoundedPriceBandDerivative j heavy k)
  have hOrbit (k : ℕ) : HasDerivAt (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u k))
      (u (k+1)) 0 := by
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
  have hs := (contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain hν hr j heavy τ u n (fun k _ => hOrbit k)).1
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

end DufetelleMath.MathematicalFinance
