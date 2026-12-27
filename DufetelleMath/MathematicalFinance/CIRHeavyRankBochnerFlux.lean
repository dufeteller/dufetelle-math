/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankSourceContinuity
import Foundations.Analysis.BoundedBochnerPair
import Foundations.Analysis.BochnerBilinearMixed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A bounded Bochner family for the heavy rank current from light states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirRankBochnerGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankBochnerGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp H 2 τ : Type)

/-- The heavy coefficient jet acts continuously and linearly on the
three normalized contributions of the light rank-one current. -/
noncomputable def cirHeavyRankFluxCoefficientMap : (B × B × B) →L[ℝ] V →L[ℝ] H :=
  let M := lpTopMultiplier μ₁ 2
  let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1
  let Wm := cirRankOneFactorLift hν hr j true false
  let Rm := cirRankOneFactorLift hν hr j true true
  let a := ContinuousLinearMap.fst ℝ B (B × B)
  let D := (ContinuousLinearMap.fst ℝ B B).comp (ContinuousLinearMap.snd ℝ B (B × B))
  let c := (ContinuousLinearMap.snd ℝ B B).comp (ContinuousLinearMap.snd ℝ B (B × B))
  let lift (q : V →L[ℝ] H) := ((ContinuousLinearMap.compL ℝ V H H).flip q).comp M
  (lift (Wm.comp kx)).comp ((1/2 : ℝ) • a) +(lift (Rm.comp k)).comp ((ν/2) • c) +
    (lift (Wm.comp k)).comp (D-(ν/2) • c)

theorem cirHeavyRankFluxCoefficientMap_apply (a D c : B) :
    cirHeavyRankFluxCoefficientMap hν hr j (a,(D,c)) = cirLightToHeavyPhysicalRankFlux hν hr j a D c := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- The rank load of the heavy local equation is assembled with bounded
coefficients and an integrable light state in the actual time spaces. -/
noncomputable def cirBochnerHeavyRankFlux (a D c : W) (u : U) : F :=
  bochnerBilinearMixed (cirHeavyRankFluxCoefficientMap hν hr j) (bochnerPair a (bochnerPair D c)) u

/-- The Bochner current is precisely the physical heavy normalized flux. -/
theorem cirBochnerHeavyRankFlux_ae (a D c : W) (u : U) :
    cirBochnerHeavyRankFlux hν hr j a D c u =ᵐ[τ] fun t => cirLightToHeavyPhysicalRankFlux hν hr j (a t) (D t) (c t) (u t) := by
  let b := bochnerPair a (bochnerPair D c)
  filter_upwards [bochnerBilinearMixed_ae (cirHeavyRankFluxCoefficientMap hν hr j) b u,
    bochnerPair_ae a (bochnerPair D c),bochnerPair_ae D c] with t hf hb hb'
  change b t = _ at hb
  change cirBochnerHeavyRankFlux hν hr j a D c u t = _ at hf
  rw [hf,hb,hb',cirHeavyRankFluxCoefficientMap_apply]

/-- A smooth light state and smooth heavy coefficient paths give a smooth
normalized rank flux in the heavy pivot. -/
theorem contDiff_cirBochnerHeavyRankFlux {a D c : ℝ → W} {u : ℝ → U} {n : ℕ∞ω}
    (ha : ContDiff ℝ n a) (hD : ContDiff ℝ n D) (hc : ContDiff ℝ n c) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun t => cirBochnerHeavyRankFlux hν hr j (a t) (D t) (c t) (u t)) := by
  let M := bochnerBilinearMixed (μ := τ) (p := 2) (cirHeavyRankFluxCoefficientMap hν hr j)
  have hb : ContDiff ℝ n (fun t => bochnerPair (a t) (bochnerPair (D t) (c t))) := by
    rw [contDiff_iff_contDiffAt]
    exact fun _ => contDiffAt_bochnerPair ha.contDiffAt (contDiffAt_bochnerPair hD.contDiffAt hc.contDiffAt)
  exact (M.contDiff.comp hb).clm_apply hu

end DufetelleMath.MathematicalFinance
