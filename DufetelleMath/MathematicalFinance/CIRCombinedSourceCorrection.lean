/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticSourceCorrection
import Foundations.Analysis.AnalyticVerticalFamily

/-! Adding the vertical current to the normalized price and covariance correction. -/

open Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E D Z X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Str[" F "]" => (Σ G : NormedAddCommGroup F, @NormedSpace ℝ F _ G.toSeminormedAddCommGroup)
local notation "Corr" => (E → Z → Z → X → Y → Prop)
local notation "Vert" => (D → X → Y → Prop)

/-- Simultaneous physical realizations of the two sources. -/
def IsCombinedSourceCorrection (δ : Str[Y]) (R : Corr) (V : Vert) (φ : E →L[ℝ] D)
    (e : E) (z p : Z) (x : X) (y : Y) : Prop :=
  letI := δ.1
  ∃ u v, R e z p x u ∧ V (φ e) x v ∧ y = u + v

theorem hasAnalyticSourceCorrection_add_vertical (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y])
    (R : Corr) (V : Vert) (φ : E →L[ℝ] D) (Φ : D → D) (C R₀ : ℝ)
    (hR : HasAnalyticSourceCorrection σ ρ δ R) (hV : HasAnalyticVerticalFamily ρ δ Φ V C R₀)
    (hΦ : Φ 0 = 0) :
    HasAnalyticSourceCorrection σ ρ δ (IsCombinedSourceCorrection δ R V φ) := by
  let _ := σ.1
  let _ := σ.2
  let _ := ρ.1
  let _ := ρ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨S,ha,h₀,he⟩ := hR
  obtain ⟨L,F,_,_,hb,hv⟩ := hV
  let b (w : D × X) := L (Φ w.1) + F (Φ w.1) w.2
  let a := (φ.comp (ContinuousLinearMap.fst ℝ E ((Z × Z) × X))).prod
    ((ContinuousLinearMap.snd ℝ (Z × Z) X).comp (ContinuousLinearMap.snd ℝ E ((Z × Z) × X)))
  refine ⟨fun e z x => S e z x + b (φ e,x),?_,?_,?_⟩
  · intro z x
    exact (ha z x).add ((hb (a (0,z,x))).comp (f := a) (a.analyticAt _))
  · intro z x
    simp [b,h₀,hΦ]
  · filter_upwards [he] with e h z p x
    exact ⟨_,_,h z p x,hv (φ e) x,rfl⟩

end DufetelleMath.MathematicalFinance
