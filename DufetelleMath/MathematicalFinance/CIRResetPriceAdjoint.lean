/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRResetLayerForm
import DufetelleMath.MathematicalFinance.CIRResetPairOperators
import DufetelleMath.MathematicalFinance.CIRRealizedPath
import Foundations.Analysis.BilinearPriceAdjoint

/-! The threshold reset put under the same continuous law as all finite products. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

/-- Layer decomposition for a physical trajectory. No density of the pair is needed. -/
theorem integral_thresholdResetPut_path (R : Measure Traj) [IsFiniteMeasure R]
    (B : ℝ) (d : Fin 3 → Θ) :
    (∫ w, thresholdResetPut B (w (d 1)).1 (w (d 2)).1 ∂R) =
      ∫ u in Iic B, ∫ w, ∏ i : Fin 2, resetLayerMark B u i (w (d i.succ)) ∂R := by
  let ev := fun w : Traj => ((w (d 1)).1,(w (d 2)).1)
  have he : Measurable ev := (ContinuousMap.measurable_eval _).fst.prodMk
    (ContinuousMap.measurable_eval _).fst
  have hp : Measurable (fun z : State => thresholdResetPut B z.1 z.2) :=
    ((measurable_const.sub (measurable_snd.sub measurable_fst).exp).max
      measurable_const).indicator (measurableSet_le measurable_fst measurable_const)
  refine (integral_map_of_stronglyMeasurable he hp.stronglyMeasurable).symm.trans ?_
  refine (integral_thresholdResetPut_eq_integral_markPrices_Iic B (R.map ev)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hm : Measurable (fun z : State => thresholdResetPutFirstMark B u z.1 *
      (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) z.2) :=
    ((measurable_resetLayerMark_at B u 0).mul
      ((measurable_resetLayerMark_at B u 1).comp (measurable_snd.prodMk measurable_fst)))
  refine (integral_map_of_stronglyMeasurable he hm.stronglyMeasurable).trans ?_
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact (Fin.prod_univ_two (fun i => resetLayerMark B u i (w (d i.succ)))).symm

local notation "M[" B "," u "," i "]" => cirResetLayer ν rate B u i
local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

/-- The derivative and quadratic bound concern the physical expectation.
The two analytic propagators are common to every layer. -/
def HasCIRResetPriceAdjoint (a : ℝ) (Q : ℝ → ℝ → ℝ) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : D → Θ × ℝ → ℝ) (R : D → Measure Traj) (y₀ : D) : Prop :=
  ∀ (d : Fin 3 → Θ) (_hd : Monotone d), d 0 = start →
    ∃ (e : H) (L : H →L[ℝ] ℝ) (Z : Fin 2 → D → Op),
      (∀ᵐ z ∂μ, e z = 1) ∧ (∀ v : H, L v = ∫ z, v z ∂law[Q,d 2]) ∧
      (∀ i, AnalyticAt ℝ (Z i) y₀) ∧
      (∀ᶠ y in 𝓝 y₀, ∀ i : Fin 2,
        IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
          (fun t x => w y (cl t,x)) (fun t => deriv (fun x => w y (cl t,x)))
          (fun t x => p y (cl t,x)) (d i.castSucc).val (d i.succ).val (Z i y)) ∧
      ∀ B : ℝ, ∃ F : H →L[ℝ] Op →L[ℝ] ℝ,
        (∀ x (A : Op), IntegrableOn (fun u => L (M[B,u,1] (A (M[B,u,0] x)))) (Iic B) ∧
          F x A = ∫ u in Iic B, L (M[B,u,1] (A (M[B,u,0] x)))) ∧
        IsBilinearPriceAt y₀ F (fun y => Z 0 y e) (Z 1)
          (fun y => ∫ w, thresholdResetPut B (w (d 1)).1 (w (d 2)).1 ∂R y)

theorem hasCIRResetPriceAdjoint_of_realized
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a U C N κ β ε : ℝ} {q c r : I₀ → ℝ → ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (h : HasCIRFrozenBand hν hr ξ 0 a q c r U C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ 0 a U C κ ε)
    {ι : Θ → I₀} (hι : Measurable ι) (f : E → Θ × ℝ → ℝ)
    (hf : ∀ θ : ℝ → Θ, Measurable θ → HasCIRScalarFrozenData μ f
      (fun z v => deriv (fun x => f z (v.1,x)) v.2) K θ)
    (g : D → E × E) {y₀ : D} (hg : AnalyticAt ℝ g y₀)
    (he : ‖g y₀‖ ≤ cirIncrementJetTolerance ε)
    {Q : ℝ → ℝ → ℝ} (hq : IsCIRRegularReference ν rate T Q)
    {R : D → Measure Traj}
    (hrp : ∀ᶠ y in 𝓝 y₀, IsCIRRealizedPath hν hr hT ξ a Q q c r ι
      (fun t x => f (g y).1 (t,x)) (fun t x => f (g y).2 (t,x)) (R y)) :
    HasCIRResetPriceAdjoint hν hr hT ξ a Q q c r ι
      (fun y => f (g y).1) (fun y => f (g y).2) R y₀ := by
  intro d hd hd₀
  have init := (IsCIRRegularReference.pivotData hν hr hq).2
  refine init.elim fun e h₀ => (h₀.2 (d 2)).elim fun L hl => ?_
  have hz := exists_cirResetPairOperators hν hr hT ξ hκ hβ h hs hι f hf g hg he d hd
  refine hz.elim fun Z hZ => ⟨e,L,Z,h₀.1,fun v => (hl v).2,hZ.1,hZ.2,fun B => ?_⟩
  have hb := exists_cirResetLayerForm hν hr hq B (d 2) L hl
  have ha : AnalyticAt ℝ (fun y => Z 0 y e) y₀ :=
    ((ContinuousLinearMap.apply ℝ H e).analyticAt _).comp (hZ.1 0)
  refine hb.elim fun F hF => ⟨F,hF,isBilinearPriceAt_of_eventuallyEq ha (hZ.1 1) ?_⟩
  refine (hrp.and hZ.2).mono fun y hy => ?_
  let _ : IsProbabilityMeasure (R y) := hy.1.choose_spec.2.2.choose_spec.2.1
  refine (integral_thresholdResetPut_path (R y) B d).trans (Eq.trans ?_ (hF _ _).2.symm)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hm := IsCIRRealizedPath.marked_expectation hν hr hT ξ hy.1 hq e h₀.1 y d hd hd₀ Z
    (resetLayerMark B u) (measurable_resetLayerMark_at B u) (N := fun _ => 1)
    (fun i => ae_of_all _ (norm_resetLayerMark_le B u i)) hy.2
  exact hm.symm.trans (hl (M[B,u,1] (Z 1 y (M[B,u,0] (Z 0 y e))))).2.symm

end DufetelleMath.MathematicalFinance
