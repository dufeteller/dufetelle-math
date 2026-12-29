/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.OrbitEvolutionRestriction
import Foundations.Analysis.MovingObservationGraph
import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Compact form paths and uniform inverse estimates on initial intervals. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} (hT : 0 ≤ T)

local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "π₀" => projIcc 0 T hT
local notation "V'" => (V →L[ℝ] ℝ)

theorem isOrbitEvolution_of_compactPath (J : V →L[ℝ] V') (A : C(Θ,V →L[ℝ] V'))
    (E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp V' 2 τ)
    (he : E.toContinuousLinearMap = zeroTraceEvolutionOfClass J (boundedBochnerTimePath hT A)) :
    IsOrbitEvolution hT J A E := by
  intro u
  change E.toContinuousLinearMap u =ᵐ[τ] _
  rw [he]
  let a := compactTimeAction hT A A.continuous
  change (u.val.2 + a u.val.1 : Lp V' 2 τ) =ᵐ[τ] _
  filter_upwards [Lp.coeFn_add u.val.2 (a u.val.1),
    compactTimeAction_ae hT A A.continuous u.val.1] with t h₁ h₂
  change a u.val.1 t = _ at h₂
  rw [h₁,Pi.add_apply,h₂]

variable (J : V →L[ℝ] Y) (A : Icc (0:ℝ) T → V →L[ℝ] Y)
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "Z" => Lp Y 2 τ

/-- A single equivalence on the full interval together with inverse
bounds on the restriction of both graph coordinates. -/
def HasUniformOrbitInverse (K : ℝ) : Prop :=
  ∃ E : G ≃L[ℝ] Z, IsOrbitEvolution hT J A E ∧
    ∀ {r : ℝ} (_hr : 0 ≤ r) (hrT : r ≤ T) (f : Z),
      ‖zeroTraceInitialIntervalRestriction hrT J (E.symm f)‖ ≤
        K * ‖initialIntervalLpRestriction Y hrT f‖

def HasBoundedOrbitInverse (K : ℝ) : Prop :=
  ∃ E : G ≃L[ℝ] Z, IsOrbitEvolution hT J A E ∧ ‖E.symm.toContinuousLinearMap‖ ≤ K

theorem hasUniformOrbitInverse_of_restrictions {K : ℝ}
    (h : ∀ {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T), HasBoundedOrbitInverse hr J
      (fun x => A ⟨x.1,x.2.1,x.2.2.trans hrT⟩) K) :
    HasUniformOrbitInverse hT J A K := by
  have he : HasBoundedOrbitInverse hT J A K := h hT le_rfl
  obtain ⟨E,hE,_⟩ := he
  refine ⟨E,hE,?_⟩
  intro r hr hrT f
  obtain ⟨D,hD,hn⟩ := h hr hrT
  rw [orbitEvolution_inverse_restriction hT hr hrT J A _ E D hE hD (fun _ => rfl)]
  exact D.symm.toContinuousLinearMap.le_of_opNorm_le hn _

end DufetelleMath.Analysis
