/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarkedPivot
import Foundations.MeasureTheory.RealizedMarkedExpectation
import DufetelleMath.MathematicalFinance.CIRMovingOrbitLaw
import DufetelleMath.MathematicalFinance.CIRRealizedPath

/-! All finite signed prices for the calibrated moving path law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 < T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "cl" => clampTimeInterval hT.le
local notation "Form" => (fun t : ℝ => A[cl t])
local notation "Op" => (H →L[ℝ] H)
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "Q[" b "," t "]" => cirMovingWeightedLaw ν rate b (α[t])
local notation "At[" t "]" => (fun x => (s t).a x * (1+(m t).p x))
local notation "Ct[" t "]" => (fun x => (d t).c x * (1+(m t).q x))
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
open ProbabilityTheory DufetelleMath.MeasureTheory
local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Θ → State))
local notation "start" => (⟨0,le_rfl,hT.le⟩ : Θ)
local notation "At₀" => (fun t => At[cl t])
local notation "Ct₀" => (fun t => Ct[cl t])
local notation "QT[" b "]" => (fun t : Θ => Q[b,t])

/-- Simultaneous pricing identity under a single law for every finite
sequence of bounded Borel marks, allowing signs and repeated dates. -/
def HasCIRMovingMarkedPrices (b : ℝ) (F : ℝ → ℝ → Op) (W : Measure Traj) (e : H) : Prop :=
  ∀ {D₀ : Type} (y : D₀) {n : ℕ} (u : Fin (n+1) → Θ), Monotone u → u 0 = start →
    ∀ (Z : Fin n → D₀ → Op) (g : Fin n → State → ℝ) (hg : ∀ i, Measurable (g i))
      {N : Fin n → ℝ} (hb : ∀ i, ∀ᵐ z ∂μe, ‖g i z‖ ≤ N i),
      (∀ i, Z i y = F (u i.castSucc) (u i.succ)) →
    let M := fun i => boundedRealLpMultiplier (hg i).aestronglyMeasurable (hb i)
    let steps := List.ofFn fun i => (Z i,M i)
    (∫ z, markedLinearPropagation steps y e z ∂Q[b,u (Fin.last n)]) =
      ∫ w, ∏ i : Fin n, g i (w (u i.succ)) ∂W

include hT' in
theorem IsCIRMovingRealizedFlow.prices {b : ℝ} (hj : (j:ℝ) = 0)
    (hb : 1 ≤ b) (hξ : 0 < ξ) (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    {a ρ : State → ℝ} {M : Θ → Measure State} {F : ℝ → ℝ → Op}
    (h₀ : M start = cirPriceGammaLaw ν rate (cirStationaryPriceDensity b))
    (h : IsCIRMovingRealizedFlow (ξ:=ξ) hν hr j s d hT m b a ρ M F)
    (e : H) (he : ∀ᵐ z ∂μe, e z = Real.exp (α[start]*z.2/2)) :
    ∃ W : Measure Traj, (∀ t, W.map (fun w => w t) = M t) ∧
      IsCIRInteriorLaw hT.le ξ ν rate At₀ Ct₀ W ∧
      IsCIRFrozenLaw hT ν rate ξ At₀ Ct₀ a ρ (M start) W ∧
      HasCIRMovingMarkedPrices (a₀:=a₀) (a₁:=a₁) (r:=r) (B:=B) (ξ:=ξ) hν hr j hT b F W e := by
  obtain ⟨K,W,hk,hl,hm,hi,hf⟩ := h.2
  let _ := hf.probability
  have hc : Measurable ev := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have ha₀ (t : Θ) : start ≤ t := t.2.1
  have hp (t : Θ) := cirMovingWeightedLaw_terminal hν hr (j:ℝ) hj hb ha[t]
  have hinit := h₀.trans (cirMovingWeightedLaw_initial hν hr (j:ℝ) hj hb ha[start] e he)
  have he₀ : ∀ᵐ z ∂μe, 0 ≤ e z := he.mono fun _ hz => (Real.exp_nonneg _).trans_eq hz.symm
  have hpos := cirMovingFrozenFlow_nonnegative hν hr j s d hT.le hT' m hξ ht h.1
  refine ⟨W,hm,hi,hf,?_⟩
  intro D₀ y n u hu hu₀ Z g hg N hg' hZ M' steps
  exact hk.realized_marked_expectation hc hl ha₀ (fun t => (hp t).1)
    (fun t v => ((hp t).2.choose_spec v).1) (fun i k hik => hpos i k hik)
    e he₀ hinit y u hu hu₀ Z M' hZ g hg hg' (fun i v =>
      boundedRealLpMultiplier_ae (hg i).aestronglyMeasurable (hg' i) v)

end DufetelleMath.MathematicalFinance
