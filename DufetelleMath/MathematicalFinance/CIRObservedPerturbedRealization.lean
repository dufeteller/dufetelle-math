/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRObservedPerturbedState
import DufetelleMath.MathematicalFinance.CIRObservedPerturbedBranch
import Foundations.Analysis.AnalyticRealization

/-! Simultaneous analytic realization on a market space and the coefficient domain. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {X Z Y E J Ω κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (ν rate T : ℝ)
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)

local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Θ" => Icc (0 : ℝ) T

variable (k₀ : κ) (p : ∀ j : ℤ, Icc (0 : ℝ) T → κ → Z → W[j])
    (a b : ∀ j : ℤ, Icc (0 : ℝ) T → κ → X → W[j]) (K L : ℝ)
    (v : ∀ j : ℤ, Icc (0 : ℝ) T → X → Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false))
    (e : J → Icc (0 : ℝ) T → ℝ × ℝ → ℝ) (φ : E →L[ℝ] J) (C R₀ : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)
    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r : ℝ)
    (W₀ : E → Z → Z → X → Y → Prop)

local notation "A" => PointwiseBanachAlgebra D

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (value : F → Ω → ℝ)

/-- The marked time trace uses the variance direction of the same input. -/
def IsObservedMarkedTrace (u : E) (x : X) (l : Z) : Prop :=
  ∀ i t, ∀ᵐ y : ℝ ∂volume, p i t k₀ l y =
    ∫ w, (rate*w/ν)*e (φ u) t (y,w)*(1 + v i t x (y,w)) ∂gammaMeasure ν rate

/-- All signed observations, including the scalar and state increments, are
valid for a single analytic map with a joint Taylor estimate. -/
def HasObservedPerturbedRealization : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  letI := η.1
  letI := η.2
  ∃ u : F × E → X × Z × Z, IsAnalyticRealization (fun w z =>
    ‖z.1‖ < r ∧ IsObservedPerturbedState D p a b R V U stationary r (W₀ w.2)
      (IsObservedMarkedTrace ν rate T k₀ p v e φ w.2) (value w.1) z.1 z.2.1 z.2.2) u

theorem HasObservedPerturbedBranch.realize [hc : letI := δ.1; CompleteSpace Z]
    [hx : CompleteNormedState σ] (c : ℝ)
    (sol : HasObservedPerturbedBranch ν rate T σ δ η D k₀ p a b K L v e φ C R₀ R V M N U H stationary r W₀)
    (market : @HasCIRMarketEmbedding Z Ω F δ.1 δ.2 _ _ D value c) :
    HasObservedPerturbedRealization ν rate T σ δ η D k₀ p a b v e φ R V U stationary r W₀ value := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ := η.1
  let _ := η.2
  let _ : CompleteSpace X := hx
  obtain ⟨P,Q,S,B,I,m,G,_,_,_,_,_,ep,eq,es,eb,ei,_,em,eg,x,z,ha,hz,hs,_⟩ := sol
  obtain ⟨L,_,el⟩ := market
  let j := L.prodMap (ContinuousLinearMap.id ℝ E)
  let d := PointwiseBanachAlgebra.toBaseCLM D
  let R' := d.prodMap d
  let u (w : F × E) := (x (j w),R' (z (j w)))
  refine ⟨u,isAnalyticRealization_iff.mpr ⟨?_,?_⟩⟩
  · have hj := j.analyticAt (0 : F × E)
    have h₁ : AnalyticAt ℝ x (j 0) := (map_zero j).symm ▸ ha
    have h₂ : AnalyticAt ℝ z (j 0) := (map_zero j).symm ▸ hz
    exact (h₁.comp hj).prod ((R'.analyticAt _).comp (h₂.comp hj))
  · have hj : Tendsto j (𝓝 0) (𝓝 0) := (map_zero j) ▸ j.continuous.continuousAt
    have he : Tendsto (fun w : F × E => w.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
    filter_upwards [hj.eventually hs,he.eventually eg] with w hw hg
    refine ⟨(norm_fst_le (x (j w),z (j w))).trans_lt hw.1,?_⟩
    exact isObservedPerturbedState_of_marked D p a b R V U stationary r (W₀ w.2)
      (IsObservedMarkedTrace ν rate T k₀ p v e φ w.2) P Q S B I ep eq es eb ei
      (ContinuousLinearMap.fst ℝ A E) (fun u => G (u.1.2,u.2)) (fun w => m (φ w.1.2,w.2))
      (j w) (value w.1) (x (j w)) (z (j w)) hg (em _ _) (el w.1)
      ((norm_snd_le (x (j w),z (j w))).trans hw.1.le) hw.2.1 hw.2.2

end DufetelleMath.MathematicalFinance
