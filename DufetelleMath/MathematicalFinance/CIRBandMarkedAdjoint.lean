/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenMarkedAdjoint
import DufetelleMath.MathematicalFinance.CIRFrozenBand

/-! The variational marked price on a fixed light band at arbitrary fixing intervals. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirBandMarkGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBandMarkGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "J" => hilbertPivotMass S
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "F" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (F × F × F)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false

/-- All five physical fields of the light equation, including the
derivative term in the horizontal current and the moving potential. -/
def RepresentsCIRBandMarketAction {T : ℝ} (a : ℝ) (q c r : Θ → ℝ → ℝ) (θ : ℝ → Θ)
    (w d p : ℝ × Z₀ → ℝ) (X : B[T]) : Prop :=
  ∃ (u : ℝ → W) (L R : ℝ → F),
    RepresentsPivotAction X (fun t => Loc (u t).1 (u t).2.1 (u t).2.2 (L t) 0 (R t)) ∧
      ∀ t, ∀ᵐ z ∂μe,
        (u t).1 z = a*(1+w (t,z)) ∧
        (u t).2.1 z = a/2*(1+q (θ t) z.1)*(1+w (t,z))+a/2*d (t,z) ∧
        (u t).2.2 z = c (θ t) z.1*(1+p (t,z)) ∧
        L t z = cirPriceBandScore j z.1-q (θ t) z.1 ∧ R t z = r (θ t) z.1

/-- Input data are the band profiles, a selection of dates for each
interval and the relative jet fields. No interval operators are assumed. -/
theorem exists_cirBandMarkedAdjoint
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y₀ : D} {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    {a Q C N κ β ε : ℝ} {q c r : Θ → ℝ → ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (h : HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ j a Q C κ ε)
    (θ : Fin n → ℝ → Θ) (hθ : ∀ i, Measurable (θ i))
    (w d p : Fin n → E → ℝ × Z₀ → ℝ) {A : ℝ}
    (hf : ∀ i, IsCIRFrozenJetData μe (w i) (d i) (p i) A)
    (g : D → E) (hg : AnalyticAt ℝ g y₀) (he : A*‖g y₀‖ ≤ ε)
    (m : Fin n → Z₀ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H} (hi : AnalyticAt ℝ initial y₀) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ (X : ∀ i, D → B[T i]) (Z : Fin n → D → H →L[ℝ] H),
      (∀ i y, RepresentsCIRBandMarketAction hν hr ξ j a q c r (θ i)
        (w i (g y)) (d i (g y)) (p i (g y)) (X i y)) ∧
      (∀ i, IsCIRLocalPivotAction j false (X i y₀) (κ/2) (2*β)) ∧
      (∀ᶠ y in 𝓝 y₀, ∀ i, IsPivotActionTerminal (hT i) S (X i y) (Z i y)) ∧
      HasMarkedAdjointAt y₀ (List.ofFn fun i => (Z i,mark i)) initial payoff := by
  intro mark
  choose b L R href using fun i => h (T i) (θ i) (hθ i)
  have hz := exists_cirFrozenMarkedAdjoint hν hr ξ j false T hT b L (fun _ => 0) R
    hκ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ) (fun i => (href i).1) w d p hf g hg he hs
    m hm hb payoff hi
  refine hz.elim fun X hX => hX.elim fun Z hZ => ⟨X,Z,?_,hZ.2⟩
  intro i y
  refine (hZ.1 i y).elim fun u hu => ⟨u,L i,R i,hu.1,fun t => ?_⟩
  filter_upwards [(href i).2 t,hu.2 t] with z h₀ h₁
  refine ⟨?_,?_,?_,h₀.2.2.2⟩
  · rw [h₁.1,h₀.1]
  · rw [h₁.2.1,h₀.2.1,h₀.1]
  · rw [h₁.2.2,h₀.2.2.1]

end DufetelleMath.MathematicalFinance
