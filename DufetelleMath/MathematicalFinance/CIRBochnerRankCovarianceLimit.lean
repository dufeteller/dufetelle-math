/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankCovarianceFactor
import Foundations.Analysis.ZeroTraceStrongMultiplierLimit
import DufetelleMath.MathematicalFinance.CIRProjectedBochnerLoadBudget
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Factorization and strong convergence of the projected heavy load in time and space. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirRankContinuousGraphGroup cirRankContinuousGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "V[" w "]" => (cirClosedEnergyGraph ν rate μ[w] : Type)
local notation "H" => (Lp ℝ 2 μ[true] : Type)
local notation "B" => (Lp ℝ ⊤ μ[true] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V[false] 2 τ : Type)
local notation "Z" => (Lp (V[true] →L[ℝ] ℝ) 2 τ : Type)
local notation "F" => (Lp H 2 τ : Type)
local notation "P" => cirHeavyRankCovarianceFlux hν hr j
local notation "Q[" L "]" => cirCovarianceTest hν hr j true L
local notation "R" => cirFullHeavyProjectedBochnerLoadMap hν hr j
local notation "M" => lpTopMultiplier μ[true] 2
local notation "A[" c "]" => bochnerBilinearMixed (μ := τ) (p := 2) M c

/-- Dual pairing of a horizontal flux at fixed time-dependent scores. -/
noncomputable def cirHeavyRankBochnerTest (L σ : W) : F →L[ℝ] Z :=
  (cirBochnerTranslatedFluxLoadMap hν hr j true L σ 0).comp
    ((ContinuousLinearMap.inl ℝ H H).compLpL 2 τ)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
/-- The vertical test component vanishes because the nonlocal current is horizontal. -/
theorem cirHeavyRankBochnerTest_ae (L σ : W) (f : F) :
    cirHeavyRankBochnerTest hν hr j L σ f =ᵐ[τ] fun t => Q[L t] (f t) := by
  let I := ContinuousLinearMap.inl ℝ H H
  let g := I.compLpL 2 τ f
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j true L σ g 0,I.coeFn_compLpL f] with t he hf
  have ht : cirHeavyRankBochnerTest hν hr j L σ f t =
      cirPhysicalFluxPairSource hν hr j true (L t) (σ t) (g t) := by
    change cirBochnerTranslatedFluxLoad hν hr j true L σ g 0 t = _
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using he
  rw [ht,show g t = (f t,0) from hf]
  ext v : 1
  let Y := cirEnergyFluxTestCoordinate hν hr j true true (Lp.aestronglyMeasurable (σ t)) (ae_norm_le_Lp_top (σ t))
  change Q[L t] (f t) v + ⟪(0 : H),Y v⟫_ℝ = Q[L t] (f t) v
  rw [inner_zero_left,add_zero]

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)] in
/-- At the stationary price score, the output factor is the fixed spatial map on Bochner space. -/
theorem cirHeavyRankBochnerTest_eq_compLpL (L σ : W) (ℓ : B) (hL : L =ᵐ[τ] fun _ => ℓ) :
    cirHeavyRankBochnerTest hν hr j L σ = Q[ℓ].compLpL 2 τ := by
  ext f : 1
  apply Lp.ext
  refine (cirHeavyRankBochnerTest_ae hν hr j L σ f).trans ?_
  refine EventuallyEq.trans ?_ ((Q[ℓ]).coeFn_compLpL f).symm
  exact hL.mono fun t ht => congrArg (fun b => Q[b] (f t)) ht

local notation "center" => ContinuousLinearMap.id ℝ V[false] - cirClosedConstantMeanLift hν hr j false
local notation "G" => cirBochnerHeavyRankFlux hν hr j

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] in
/-- The factorization on space-time currents holds before applying the output test. -/
theorem cirBochnerHeavyRankFlux_sub_zero_covariance_centered (a b c : W) (u : U) :
    G a b c ((center).compLpL 2 τ u) - G a b 0 ((center).compLpL 2 τ u) =
      A[c] ((P).compLpL 2 τ u) := by
  let g := (center).compLpL 2 τ u
  let v := (P).compLpL 2 τ u
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (G a b c g) (G a b 0 g),
    cirBochnerHeavyRankFlux_ae hν hr j a b c g,cirBochnerHeavyRankFlux_ae hν hr j a b 0 g,
    Lp.coeFn_zero B ⊤ τ,bochnerBilinearMixed_ae M c v,(P).coeFn_compLpL u,
    (center).coeFn_compLpL u] with t hs hx hy hz hf hv hg
  change (G a b c g - G a b 0 g) t = A[c] v t
  change (0 : W) t = 0 at hz
  change v t = P (u t) at hv
  change g t = center (u t) at hg
  let r := cirLightToHeavyPhysicalRankFlux hν hr j (a t) (b t)
  have he := cirLightToHeavyPhysicalRankFlux_sub_covariance_apply hν hr j (a t) (b t) (c t) 0 (center (u t))
  rw [sub_zero] at he
  have hx' : G a b c g t = r (c t) (center (u t)) :=
    hx.trans (congrArg (r (c t)) hg)
  have hy' : G a b 0 g t = r 0 (center (u t)) :=
    hy.trans (congrArg₂ (fun d y => r d y) hz hg)
  have hf' : A[c] v t = M (c t) (P (u t)) := hf.trans (congrArg (M (c t)) hv)
  exact hs.trans ((congrArg₂ (· - ·) hx' hy').trans (he.trans hf'.symm))

/-- Insert an operator on time-space L² between the two fixed physical rank factors. -/
noncomputable def cirFullHeavyProjectedBochnerLoadWithMultiplier (a b L σ : W) (D : F →L[ℝ] F) :
    U →L[ℝ] Z :=
  R a b 0 L σ + (cirHeavyRankBochnerTest hν hr j L σ).comp (D.comp ((P).compLpL 2 τ))

/-- The varying physical covariance affects the heavy load only through its time-space multiplier. -/
theorem cirFullHeavyProjectedBochnerLoadMap_eq_withMultiplier (a b c L σ : W) :
    R a b c L σ = cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j a b L σ A[c] := by
  let q := cirHeavyRankBochnerTest hν hr j L σ
  refine sub_eq_iff_eq_add'.mp ?_
  ext u : 1
  let g := (center).compLpL 2 τ u
  exact (map_sub q (G a b c g) (G a b 0 g)).symm.trans
    (congrArg q (cirBochnerHeavyRankFlux_sub_zero_covariance_centered hν hr j a b c u))

/-- Strong and transpose convergence of covariance multipliers passes to the full heavy load. -/
theorem hasStrongTransposeLimit_cirFullHeavyProjectedBochnerLoadMap
    (a b L σ : W) (c : ℕ → W) (D : F →L[ℝ] F)
    (h : HasStrongTransposeLimit (fun i => A[c i]) D) :
    HasStrongTransposeLimit (fun i => R a b (c i) L σ)
      (cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j a b L σ D) := by
  rw [funext fun i => cirFullHeavyProjectedBochnerLoadMap_eq_withMultiplier hν hr j a b (c i) L σ]
  exact (HasStrongTransposeLimit.const (R a b 0 L σ)).add
    ((h.precomp ((P).compLpL 2 τ)).postcomp (cirHeavyRankBochnerTest hν hr j L σ))

/-- For a fixed spatial price score the two outer maps are ordinary Bochner lifts. -/
theorem cirFullHeavyProjectedBochnerLoadWithMultiplier_eq_compLpL
    (a b L σ : W) (D : F →L[ℝ] F) (ℓ : B) (hL : L =ᵐ[τ] fun _ => ℓ) :
    cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j a b L σ D =
      R a b 0 L σ + ((Q[ℓ]).compLpL 2 τ).comp (D.comp ((P).compLpL 2 τ)) :=
  congrArg (fun q : F →L[ℝ] Z => R a b 0 L σ + q.comp (D.comp ((P).compLpL 2 τ)))
    (cirHeavyRankBochnerTest_eq_compLpL hν hr j L σ ℓ hL)

private theorem limitNormOfStrong {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J : ℕ → E →L[ℝ] Y} {D : E →L[ℝ] Y}
    (h : HasStrongTransposeLimit J D) {K : ℝ} (hK : ∀ i, ‖J i‖ ≤ K) : ‖D‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hK 0)) fun x => ?_
  exact le_of_tendsto (h.1 x).norm (Eventually.of_forall fun i => (J i).le_of_opNorm_le (hK i) x)

private theorem uniformNormOfStrong {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ → E →L[ℝ] Y} {D : E →L[ℝ] Y} (h : HasStrongTransposeLimit J D) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ i, ‖J i‖ ≤ K) ∧ ‖D‖ ≤ K := by
  have hB := banach_steinhaus (g := J) fun x => by
    obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (fun i => J i x) (h.1 x)).exists_norm_le
    exact ⟨K,fun i => hK _ ⟨i,rfl⟩⟩
  exact hB.elim fun K hK => ⟨K,(norm_nonneg _).trans (hK 0),hK,limitNormOfStrong h hK⟩

/-- At fixed center and duration, the heavy loads and their limit have a common bound. -/
theorem exists_uniform_norm_cirFullHeavyProjectedBochnerLoadMap_of_strong
    (a b L σ : W) (c : ℕ → W) (D : F →L[ℝ] F)
    (h : HasStrongTransposeLimit (fun i => A[c i]) D) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ i, ‖R a b (c i) L σ‖ ≤ K) ∧
      ‖cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j a b L σ D‖ ≤ K := by
  let _ : CompleteSpace V[false] := cirClosedEnergyGraph_completeSpace ν rate μ[false]
  exact uniformNormOfStrong
    (hasStrongTransposeLimit_cirFullHeavyProjectedBochnerLoadMap hν hr j a b L σ c D h)

/-- The coefficient budget for the physical rank load passes unchanged to its limit. -/
theorem norm_cirFullHeavyProjectedBochnerLoadWithMultiplier_le
    (a b L σ : W) (c : ℕ → W) (D : F →L[ℝ] F)
    (h : HasStrongTransposeLimit (fun i => A[c i]) D)
    (N : ℝ≥0) {K : ℝ} (hL : ‖L‖ ≤ N) (hσ : ‖σ‖ ≤ N)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hc : ∀ i, ‖c i‖ ≤ K) :
    ‖cirFullHeavyProjectedBochnerLoadWithMultiplier hν hr j a b L σ D‖ ≤
      (2 + (Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*N)*
        cirRankOneFluxCoefficientBudget ν rate*K*
          ‖ContinuousLinearMap.id ℝ V[false]-cirClosedConstantMeanLift hν hr j false‖ :=
  limitNormOfStrong
    (hasStrongTransposeLimit_cirFullHeavyProjectedBochnerLoadMap hν hr j a b L σ c D h)
    (fun i => norm_cirFullHeavyProjectedBochnerLoadMap_le hν hr j a b (c i) L σ N hL hσ ha hb (hc i))

end DufetelleMath.MathematicalFinance
