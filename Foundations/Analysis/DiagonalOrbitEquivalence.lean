/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProjectedOrbitInverse

/-! Reconstruction of an evolution equivalence from a causal solver
for a local equation with linear feedback. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.Analysis

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} (hT : 0 ≤ T)
    (J : V →L[ℝ] Y) (A F : Icc (0:ℝ) T → V →L[ℝ] Y)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "U" => (Lp V 2 τ)
local notation "Z" => (Lp Y 2 τ)

theorem exists_orbitTimeAction {a : ℝ} (hc : ∀ u, Continuous (fun t => A t u))
    (ha : ∀ t, ‖A t‖ ≤ a) :
    ∃ B : U →L[ℝ] Z, ∀ u, B u =ᵐ[τ] fun t => A (π₀ t) (u t) := by
  let P := fun t => A (π₀ t)
  have hm : ∀ u, AEStronglyMeasurable (fun t => P t u) τ :=
    fun u => ((hc u).comp continuous_projIcc).aestronglyMeasurable
  have hn : ∀ᵐ t ∂τ, ‖P t‖ ≤ a := ae_of_all _ fun _ => ha _
  exact ⟨lpOrbitFamily P hm a hn,lpOrbitFamily_ae P hm a hn⟩

theorem hasUniformOrbitInverse_of_feedback {a b k : ℝ}
    (hc : ∀ u, Continuous (fun t => A t u)) (ha : ∀ t, ‖A t‖ ≤ a)
    (hd : ∀ u, Continuous (fun t => F t u)) (hb : ∀ t, ‖F t‖ ≤ b)
    (h : HasCausalGraphInverse J
      (fun f u => IsForcedOrbitSolution hT J A F f u.val.1 u) k) :
    HasUniformOrbitInverse hT J (fun t => A t - F t) k := by
  obtain ⟨R,hr,hk,_⟩ := h
  have hc' (u : V) : Continuous (fun t => (A t - F t) u) := (hc u).sub (hd u)
  have ha' (t) : ‖A t - F t‖ ≤ a+b := (norm_sub_le _ _).trans (add_le_add (ha t) (hb t))
  obtain ⟨B,hB⟩ := exists_orbitTimeAction hT (fun t => A t - F t) hc' ha'
  let D := ContinuousLinearMap.snd ℝ U Z + B.comp (ContinuousLinearMap.fst ℝ U Z)
  let L := D.comp (G).subtypeL
  have hl (g : G) : L g =ᵐ[τ] fun t => g.val.2 t + (A (π₀ t) - F (π₀ t)) (g.val.1 t) := by
    refine (Lp.coeFn_add g.val.2 (B g.val.1)).trans ?_
    exact (hB g.val.1).mono fun t ht => congrArg (g.val.2 t + ·) ht
  have he (f : Z) (g : G) : L g = f ↔ g = R f := by
    rw [← hr,Lp.ext_iff]
    apply Filter.eventually_congr
    filter_upwards [hl g] with t ht
    rw [ht,sub_apply,← add_sub_assoc,sub_eq_iff_eq_add,eq_comm]
  let E := ContinuousLinearEquiv.equivOfInverse L R
    (fun g => ((he _ g).mp rfl).symm) (fun f => (he f _).mpr rfl)
  exact ⟨E,hl,hk⟩

end DufetelleMath.Analysis
