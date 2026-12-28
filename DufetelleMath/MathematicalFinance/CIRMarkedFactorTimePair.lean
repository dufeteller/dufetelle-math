/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarkedFactorLeibniz
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMomentProfiles
import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace
import Foundations.MeasureTheory.ContinuousL2Multiplier
import Foundations.Analysis.ContinuousFamilyL2

/-! Estimates for a gamma moment with a joint time, price and factor multiplier. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirSqrtFibrePriceGraphGroup cirSqrtFibrePriceGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℤ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "State" => (ℝ × ℝ)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "cl" => clampTimeInterval hT
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))) : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "M" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1
local notation "N" => cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).2
local notation "K" => Real.sqrt (1+1/ν)
local notation "Mul[" hm "," hb "," t "]" =>
  (boundedRealLpMultiplier (Measurable.aestronglyMeasurable (hm t)) (ae_of_all _ (hb t)) : H →L[ℝ] H)

/-- The order zero moment has a continuous trace. Its horizontal companion
is square integrable even for the last coordinate of the state jet. -/
theorem exists_cirMarkedFactorTimePair (b : Θ → State → ℝ)
    (hm : ∀ t, Measurable (b t)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t z, ‖b t z‖ ≤ C)
    (hc : ∀ z, Continuous (fun t => b t z)) (u : timeContinuousImageGraph hT S[0]) :
    ∃ (c : C(Θ,W)) (f g : Lp W 2 τ),
      ‖c‖ ≤ K*C*‖u‖ ∧ ‖f‖ ≤ K*C*‖u‖ ∧ ‖g‖ ≤ K*C*‖u‖ ∧
      (∀ t, c t = M (Mul[hm,hb,t] (u.val.1 t))) ∧
      (fun t => c (cl t)) =ᵐ[τ] f ∧
      ∀ᵐ t ∂τ, f t = M (Mul[hm,hb,cl t] (S[0] (u.val.2 t))) ∧
        g t = N (Mul[hm,hb,cl t] (S[1] (u.val.2 t))) := by
  have hn := (cirRelativeFactorScalarMomentProfiles hν hr).2.2.2
  have hM : ‖M‖ ≤ K := (norm_cirPivotFactorPairing_le hν hr (j : ℝ) heavy
    (cirGammaFactorMoment_memLp hν hr).1).trans_eq (congrArg Real.sqrt hn.1)
  have hN : ‖N‖ ≤ K := by
    refine (norm_cirPivotFactorPairing_le hν hr (j : ℝ) heavy
      (cirGammaFactorMoment_memLp hν hr).2).trans (Real.sqrt_le_sqrt ?_)
    exact hn.2.le.trans (le_add_of_nonneg_right (one_div_nonneg.mpr (zero_le_one.trans hν.le)))
  have hK := mul_nonneg (Real.sqrt_nonneg (1+1/ν)) hC
  have hb₀ (P : H →L[ℝ] W) (hp : ‖P‖ ≤ K) (t : Θ) (x : H) :
      ‖P (Mul[hm,hb,t] x)‖ ≤ K*C*‖x‖ := by
    have ha : ‖Mul[hm,hb,t]‖ ≤ C := norm_boundedRealLpMultiplier_le
      (hm t).aestronglyMeasurable hC (ae_of_all _ (hb t))
    exact ((P.comp (Mul[hm,hb,t])).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((P.opNorm_comp_le _).trans
        (mul_le_mul hp ha (norm_nonneg _) (Real.sqrt_nonneg _))) (norm_nonneg _))
  let c : C(Θ,W) := ⟨fun t => M (Mul[hm,hb,t] (u.val.1 t)), (M).continuous.comp
    (continuous_boundedRealLpMultiplier_apply (b := b) hm hb hc u.val.1.continuous)⟩
  have hval : ‖c‖ ≤ K*C*‖u‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg _))).mpr fun t => ?_
    exact (hb₀ M hM t (u.val.1 t)).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_coe_le_norm u.val.1 t).trans (le_max_left _ _)) hK)
  have hpair (P : H →L[ℝ] W) (hp : ‖P‖ ≤ K) (i : Fin 3) :
      ∃ z : Lp W 2 τ, ‖z‖ ≤ K*C*‖u‖ ∧
        ∀ᵐ t ∂τ, z t = P (Mul[hm,hb,cl t] (S[i] (u.val.2 t))) := by
    let A (t : Θ) (x : V) := P (Mul[hm,hb,t] (S[i] x))
    have ha : Continuous (Function.uncurry A) := P.continuous.comp
      (continuous_boundedRealLpMultiplier_apply (b := fun z : Θ × V => b z.1)
        (fun z => hm z.1) (fun z => hb z.1) (fun x => (hc x).comp continuous_fst)
        ((S[i]).continuous.comp continuous_snd))
    have hbound (t : Θ) (x : V) : ‖A t x‖ ≤ K*C*‖x‖ := by
      refine (hb₀ P hp t (S[i] x)).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact ((S[i]).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
        (norm_cirClosedEnergyGraph_component_op_le i) (norm_nonneg _)).trans_eq (one_mul _))
    have h := exists_continuousFamily_L2_apply (cl).continuous.stronglyMeasurable A ha hbound u.val.2
    exact h.elim fun z hz => ⟨z,hz.1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK),hz.2⟩
  refine (hpair M hM 0).elim fun f hf => (hpair N hN 1).elim fun g hg =>
    ⟨c,f,g,hval,hf.1,hg.1,fun _ => rfl,?_,hf.2.and hg.2⟩
  have ht := (mem_timeContinuousImageGraph_iff hT S[0] u.val.1 u.val.2).mp u.prop
  refine (ht.and hf.2).mono fun t he => ?_
  exact (congrArg (fun x : H => M (Mul[hm,hb,cl t] x)) he.1).trans he.2.symm

end DufetelleMath.MathematicalFinance
