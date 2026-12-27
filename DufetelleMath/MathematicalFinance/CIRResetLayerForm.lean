/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.IntegratedBilinearEvaluation
import Foundations.MeasureTheory.ParametricL2Multiplier
import DufetelleMath.MathematicalFinance.CIRResetTerminalTail
import DufetelleMath.MathematicalFinance.ThresholdResetPutMarkSensitivity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The reset and terminal marks define a bounded bilinear form on the light pivot. -/

open scoped ENNReal
open Filter MeasureTheory Set TopologicalSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Analysis

local notation "State" => (ℝ × ℝ)

/-- The layer variable is common to the reset mark and the terminal digital. -/
noncomputable def resetLayerMark (B u : ℝ) : Fin 2 → State → ℝ :=
  ![fun z => thresholdResetPutFirstMark B u z.1,
    fun z => (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) z.1]

theorem measurable_resetLayerMark (B : ℝ) (i : Fin 2) :
    Measurable (fun z : ℝ × State => resetLayerMark B z.1 i z.2) := by
  fin_cases i
  · have hs : MeasurableSet {z : ℝ × State | z.2.1 ∈ Icc z.1 B} :=
      (measurableSet_le measurable_fst measurable_snd.fst).inter
        (measurableSet_le measurable_snd.fst measurable_const)
    exact ((measurable_fst.sub measurable_snd.fst).exp).indicator hs
  · exact (measurable_const (a := (1 : ℝ))).indicator
      (measurableSet_le measurable_snd.fst measurable_fst)

theorem measurable_resetLayerMark_at (B u : ℝ) (i : Fin 2) :
    Measurable (resetLayerMark B u i) :=
  (measurable_resetLayerMark B i).comp measurable_prodMk_left

theorem norm_resetLayerMark_le (B u : ℝ) (i : Fin 2) (z : State) :
    ‖resetLayerMark B u i z‖ ≤ 1 := by
  fin_cases i
  · change ‖thresholdResetPutFirstMark B u z.1‖ ≤ 1
    unfold thresholdResetPutFirstMark
    by_cases hz : z.1 ∈ Icc u B
    · rw [indicator_of_mem hz,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr hz.1)
    · rw [indicator_of_notMem hz,norm_zero]
      exact zero_le_one
  · change ‖(Iic u).indicator (fun _ : ℝ => (1 : ℝ)) z.1‖ ≤ 1
    by_cases hz : z.1 ∈ Iic u <;> simp [hz]

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "μ₀" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T

/-- Operators on the pivot, contractive at every layer. -/
noncomputable def cirResetLayer (ν rate B u : ℝ) (i : Fin 2) :
    Lp ℝ 2 (cirEnergyMeasure ν rate 0 false) →L[ℝ] Lp ℝ 2 (cirEnergyMeasure ν rate 0 false) :=
  boundedRealLpMultiplier (measurable_resetLayerMark_at B u i).aestronglyMeasurable
    (ae_of_all _ (norm_resetLayerMark_le B u i))

local notation "M[" B "," u "," i "]" => cirResetLayer ν rate B u i

theorem cirResetLayer_ae (B u : ℝ) (i : Fin 2) (v : H) :
    M[B,u,i] v =ᵐ[μ₀] fun z => resetLayerMark B u i z * v z :=
  boundedRealLpMultiplier_ae (measurable_resetLayerMark_at B u i).aestronglyMeasurable
    (ae_of_all _ (norm_resetLayerMark_le B u i)) v

include hν hr in
theorem stronglyMeasurable_cirResetLayer (B : ℝ) (i : Fin 2) {f : ℝ → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun u => M[B,u,i] (f u)) := by
  let _ : IsFiniteMeasure μ₀ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact stronglyMeasurable_multiplier_apply (b := fun u => resetLayerMark B u i)
    (measurable_resetLayerMark B i) (fun u => M[B,u,i]) (fun u => cirResetLayer_ae B u i) hf

include hν hr in
/-- The exponentially small terminal functional controls the entire negative tail.
Both inputs may be signed. The form works for all markets at a fixed pair of dates. -/
theorem exists_cirResetLayerForm {Q : ℝ → ℝ → ℝ} (hq : IsCIRRegularReference ν rate T Q)
    (B : ℝ) (t : Θ) (L : H →L[ℝ] ℝ)
    (hL : ∀ v : H, Integrable (fun z => v z) (cirPriceGammaLaw ν rate (Q t.val)) ∧
      L v = ∫ z, v z ∂cirPriceGammaLaw ν rate (Q t.val)) :
    ∃ F : H →L[ℝ] Op →L[ℝ] ℝ, ∀ x (Z : Op),
      IntegrableOn (fun u => L (M[B,u,1] (Z (M[B,u,0] x)))) (Iic B) ∧
      F x Z = ∫ u in Iic B, L (M[B,u,1] (Z (M[B,u,0] x))) := by
  obtain ⟨c,K,hc,hK,hb⟩ := IsCIRRegularReference.resetTerminalTail hν hr hq
  have hm (u : ℝ) : ‖M[B,u,0]‖ ≤ 1 :=
    norm_boundedRealLpMultiplier_le (measurable_resetLayerMark_at B u 0).aestronglyMeasurable
      zero_le_one (ae_of_all _ (norm_resetLayerMark_le B u 0))
  have hl (u : ℝ) (v : H) : ‖L (M[B,u,1] v)‖ ≤ K * Real.exp (c*u) * ‖v‖ :=
    hb t L hL u v _ (cirResetLayer_ae B u 1 v)
  have he (x : H) (Z : Op) :
      StronglyMeasurable (fun u => L (M[B,u,1] (Z (M[B,u,0] x)))) :=
    L.continuous.comp_stronglyMeasurable (stronglyMeasurable_cirResetLayer hν hr B 1
      (Z.continuous.comp_stronglyMeasurable (stronglyMeasurable_cirResetLayer hν hr B 0
        (stronglyMeasurable_const (b := x)))))
  have hf := exists_integratedBilinearEvaluation (μ := volume.restrict (Iic B))
    (fun u => M[B,u,0]) (fun u => L.comp M[B,u,1]) (fun u => K * Real.exp (c*u))
    ((integrableOn_exp_mul_Iic hc B).const_mul K) (fun u => mul_nonneg hK (Real.exp_pos _).le)
    hm hl (fun x Z => (he x Z).aestronglyMeasurable)
  exact hf.elim fun F hF => ⟨F,fun x Z => (hF x Z).2⟩

end DufetelleMath.MathematicalFinance
