/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedOrbitEquation

/-! Continuous solution map with a bound on each initial interval for
the equation with a known linear forcing. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T : ℝ} (hT : 0 ≤ T) (J : V →L[ℝ] Y)
  (A : Icc (0:ℝ) T → V →L[ℝ] Y) (F : Icc (0:ℝ) T → X →L[ℝ] Y)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "π₀" => projIcc 0 T hT
local notation "U" => (Lp X 2 τ)
local notation "Z" => (Lp Y 2 τ)

def HasForcedOrbitInverse (K C : ℝ) : Prop :=
  ∃ R : Z × U →L[ℝ] G,
    (∀ f u g, IsForcedOrbitSolution hT J A F f u g ↔ g = R (f,u)) ∧
    (∀ {r : ℝ} (_hr : 0 ≤ r) (hrT : r ≤ T) (f : Z) (u : U),
      ‖zeroTraceInitialIntervalRestriction hrT J (R (f,u))‖ ≤
        |K| * (‖initialIntervalLpRestriction Y hrT f‖ +
          C * ‖initialIntervalLpRestriction X hrT u‖)) ∧
    (∀ {r : ℝ} (_hr : 0 ≤ r) (hrT : r ≤ T) (f g : Z) (u v : U),
      initialIntervalLpRestriction Y hrT f = initialIntervalLpRestriction Y hrT g →
      initialIntervalLpRestriction X hrT u = initialIntervalLpRestriction X hrT v →
      zeroTraceInitialIntervalRestriction hrT J (R (f,u)) =
        zeroTraceInitialIntervalRestriction hrT J (R (g,v)))

theorem exists_forcedOrbitInverse {K C : ℝ} (E : G ≃L[ℝ] Z) (he : IsOrbitEvolution hT J A E)
    (hE : ∀ {r : ℝ} (_hr : 0 ≤ r) (hrT : r ≤ T) (f : Z),
      ‖zeroTraceInitialIntervalRestriction hrT J (E.symm f)‖ ≤
        K * ‖initialIntervalLpRestriction Y hrT f‖)
    (hf : ∀ u, Continuous (fun t => F t u)) (hc : ∀ t, ‖F t‖ ≤ C) :
    HasForcedOrbitInverse hT J A F K C := by
  let a := fun t => F (π₀ t)
  have hm : ∀ u, AEStronglyMeasurable (fun t => a t u) τ :=
    fun u => ((hf u).comp continuous_projIcc).aestronglyMeasurable
  have hn : ∀ᵐ t ∂τ, ‖a t‖ ≤ C := ae_of_all _ fun _ => hc _
  let L : U →L[ℝ] Z := lpOrbitFamily a hm C hn
  have hl (u : U) : L u =ᵐ[τ] fun t => a t (u t) := lpOrbitFamily_ae a hm C hn u
  let B := ContinuousLinearMap.fst ℝ Z U + L.comp (ContinuousLinearMap.snd ℝ Z U)
  let R := E.symm.toContinuousLinearMap.comp B
  have hb {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) (f : Z) (u : U) :
      ‖zeroTraceInitialIntervalRestriction hrT J (R (f,u))‖ ≤
        |K| * (‖initialIntervalLpRestriction Y hrT f‖ +
          C * ‖initialIntervalLpRestriction X hrT u‖) := by
    refine (hE hr hrT (f+L u)).trans ?_
    apply mul_le_mul (le_abs_self K) _ (norm_nonneg _) (abs_nonneg _)
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (norm_restricted_orbit_le hT F L hl hc hrT u))
  refine ⟨R,forcedOrbitSolution_iff hT J A F E he L hl,@hb,?_⟩
  intro r hr hrT f g u v hfg huv
  have h := hb hr hrT (f-g) (u-v)
  rw [map_sub,map_sub,hfg,huv,sub_self,sub_self,norm_zero,norm_zero,mul_zero,
    add_zero,mul_zero] at h
  have ez := norm_le_zero_iff.mp h
  change zeroTraceInitialIntervalRestriction hrT J (R ((f,u)-(g,v))) = 0 at ez
  rwa [map_sub,map_sub,sub_eq_zero] at ez

end DufetelleMath.Analysis
