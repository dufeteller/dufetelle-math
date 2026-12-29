/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPricingEvolution
import DufetelleMath.MathematicalFinance.CIRMovingHistoryLaw

/-! Canonical Brownian path law from a single prescribed trajectory of the linear evolution. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory DufetelleMath.MeasureTheory
variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))
local notation "start[" h "]" => (⟨0,le_rfl,h⟩ : Θ)
variable {μ : Measure (ℝ × ℝ)}
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Pos[" v "]" => (∀ᵐ z ∂μ, 0 ≤ (v) z)
local notation "D[" Q "," t "," v "]" => ((Q) (t)).withDensity (fun z => ENNReal.ofReal ((v) z))
local notation "π[" h "," t "]" => clampTimeInterval h t

/-- For a homogeneous conservative evolution, a single nonnegative initial
vector representing the prescribed curve suffices for the Brownian law.
The finite references do not have to be normalized at any date. -/
theorem IsCIRMovingPricingEvolution.realization [IsFiniteMeasure μ]
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hT : 0 < T)
    {a ρ : ℝ × ℝ → ℝ} (hf : IsCIRFrozenField ν rate ξ A C a ρ)
    (Q : Θ → Measure State) [∀ t, IsFiniteMeasure (Q t)]
    (hac : ∀ t, Q t ≪ μ)
    (hL : ∀ t, ∃ L : H →L[ℝ] ℝ, ∀ v : H, Integrable (fun z => v z) (Q t) ∧
      L v = ∫ z, v z ∂Q t)
    {F : Θ → Θ → Op} (h : IsCIRMovingPricingEvolution hT.le ν rate ξ A C Q F)
    {m : Θ → Measure State} (hm : HasCIRSpaceTimeLaw m) {q : ℝ → ℝ}
    (hd : ∀ t, m t ≪ cirPriceGammaLaw ν rate q)
    (u : H) (hu : Pos[u]) (he : ∀ t, m t = D[Q,t,F start[hT.le] t u]) :
    ∃ (K : Θ → Θ → Kernel State State) (R : Measure Traj),
      IsL2KernelFlow Q F K ∧ HasTransitionLaw m K (R.map ev) ∧
      (∀ t, R.map (fun w => w t) = m t) ∧ IsCIRInteriorLaw hT.le ξ ν rate A C R ∧
      IsCIRFrozenLaw hT ν rate ξ A C a ρ (m start[hT.le]) R := by
  obtain ⟨K,hK⟩ := exists_L2KernelFlow Q F hac hL h.positive h.diagonal h.compose h.mass
  let v (t : Θ) := F start[hT.le] t u
  have hh (t : Θ) : start[hT.le] ≤ t := t.2.1
  have hv (t : Θ) : Pos[v t] := h.positive _ _ (hh t) _ hu
  have he' (s t : Θ) (hst : s ≤ t) : F s t (v s) = v t :=
    DFunLike.congr_fun (h.compose _ _ _ (hh s) hst) u
  have hc := hK.prescribed v hv he he'
  have hp (t : Θ) : IsProbabilityMeasure (m t) := by
    obtain ⟨g,hg⟩ := hm.1
    rw [← hg t]
    infer_instance
  obtain ⟨P,hP,hp'⟩ := hc.exists_pathLaw
  have hg := h.history hac (fun t => ⟨_,hv t,he t⟩) hK hc hp'
  obtain ⟨R,hR,ht,hi,hf'⟩ := hf.of_movingHistory hν hr hξ hT hm hp'.marginal hd hg
  exact ⟨K,R,hK,hR.symm ▸ hp',ht,hi,hf'⟩

end DufetelleMath.MathematicalFinance
