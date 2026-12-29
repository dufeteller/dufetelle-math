/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetFamily
import DufetelleMath.MathematicalFinance.CIRMovingJetData

/-! Common scalar jets and admissible tilts for the family indexed by initial dates and price bands. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "Idx" => (Θ × ℤ)
local notation "τ" => fun z : Idx => volume.restrict (Ioc 0 z.1.val)
local notation "p[" z "]" => projIcc 0 (z).1.val (z).1.2.1
local notation "j₀" => fun z : Idx => z.2
local notation "d₀" => fun z : Idx => d z.2
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "i[" z "]" => cirMovingInitialInclusion (z).1
local notation "s₀[" z "]" => s ∘ i[z]
local notation "d₁[" z "]" => d (z).2 ∘ i[z]
local notation "ht[" z "]" => (z).1.2.2.trans hT'

noncomputable def cirMovingJetClock (z : Idx) (x : ℝ) : Θ := i[z] (p[z] x)

theorem continuous_cirMovingJetClock (z : Idx) : Continuous (cirMovingJetClock z) :=
  (continuous_subtype_val.comp continuous_projIcc).subtype_mk
    (fun x => ⟨(p[z] x).2.1,(p[z] x).2.2.trans z.1.2.2⟩)

noncomputable def cirMovingJetTilt (a₀ a₁ r B ξ : ℝ) (z : Idx) (x : ℝ) : ℝ :=
  cirMovingPrincipalRadius hν hr a₀ a₁ r -
    cirMovingCommonSpeed hν hr a₀ a₁ r B ξ * (cirMovingJetClock z x).val

local notation "a" => cirMovingJetTilt (T := T) hν hr a₀ a₁ r B ξ

theorem continuous_cirMovingJetTilt (z : Idx) : Continuous (a z) :=
  continuous_const.sub (continuous_const.mul
    (continuous_subtype_val.comp (continuous_cirMovingJetClock z)))

include s hT' in
theorem cirMovingJetTilt_range (z : Idx) (x : ℝ) :
    0 ≤ a z x ∧ a z x ≤ rate/4 := by
  let t := cirMovingJetClock z x
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact ⟨ht.1.le,ht.2.2.2⟩

theorem HasCIRPriceDerivatives.reindex {ι κ E : Type*} [MetricSpace E] {n : ℕ}
    {f : ι → E → ℝ → ℝ} (h : HasCIRPriceDerivatives n f) (p : κ → ι) :
    HasCIRPriceDerivatives n (fun u => f (p u)) := by
  obtain ⟨M,hm,hf⟩ := h
  exact ⟨M,hm,fun u => hf (p u)⟩

theorem cirMovingJetCoefficients_reindex {n : ℕ}
    (h : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ n) :
    HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d₀ ξ n :=
  ⟨h.half.reindex j₀,h.cross.reindex j₀,h.constant.reindex j₀,h.linear.reindex j₀,
    h.inverse.reindex j₀,h.direct.reindex j₀,h.score.reindex j₀⟩

end DufetelleMath.MathematicalFinance
