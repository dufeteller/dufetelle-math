/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandMarkedAdjoint
import DufetelleMath.MathematicalFinance.CIRScalarFrozenData
import DufetelleMath.MathematicalFinance.CIRSharedLightTolerance

/-! Marked adjoint for relative scalar increments under a measurable selection of dates. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirPriceAdjointGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceAdjointGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

variable {D E I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace I]

/-- Variational realization of a finite signed marked price at a market.
One propagation works on a neighborhood. At the given market every
nonnegative schedule preserves the cone of nonnegative initial data. -/
def HasCIRBandPriceAdjoint (a : ℝ) (q c r : Θ → ℝ → ℝ) (ι : I → Θ)
    (w d p : D → I × ℝ → ℝ) (y₀ : D) : Prop :=
  ∀ {n : ℕ} (T : Fin n → ℝ) (hT : ∀ i, 0 ≤ T i)
    (θ : Fin n → ℝ → I), (∀ i, Measurable (θ i)) →
    ∀ (m : Fin n → Z₀ → ℝ) {M : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ M i)
    (payoff : H →L[ℝ] ℝ) {initial : D → H}, AnalyticAt ℝ initial y₀ →
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    ∃ (X : ∀ i, D → B[T i]) (Z : Fin n → D → H →L[ℝ] H),
      let steps := List.ofFn fun i => (Z i,mark i)
      (∀ i y, RepresentsCIRBandMarketAction hν hr ξ j a q c r (ι ∘ θ i)
        (fun v => w y (θ i v.1,v.2.1)) (fun v => d y (θ i v.1,v.2.1))
        (fun v => p y (θ i v.1,v.2.1)) (X i y)) ∧
      (∀ᶠ y in 𝓝 y₀, ∀ i, IsPivotActionTerminal (hT i) S (X i y) (Z i y)) ∧
      HasMarkedAdjointAt y₀ steps initial payoff ∧
      ((∀ i, 0 ≤ M i) → (∀ i, ∀ᵐ z ∂μe, 0 ≤ m i z) →
        ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ markedLinearPropagation steps y₀ v z)

local notation "K" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

theorem hasCIRBandPriceAdjoint_of_scalar
    {a Q C N κ β ε : ℝ} {q c r : Θ → ℝ → ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (h : HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β)
    (hs : IsCIRLightTolerance hν hr ξ j a Q C κ ε)
    {ι : I → Θ} (hι : Measurable ι) (f d : E → I × ℝ → ℝ)
    (hf : ∀ θ : ℝ → I, Measurable θ → HasCIRScalarFrozenData μe f d K θ)
    (g : D → E × E) {y₀ : D} (hg : AnalyticAt ℝ g y₀)
    (he : ‖g y₀‖ ≤ cirIncrementJetTolerance ε) :
    HasCIRBandPriceAdjoint hν hr ξ j a q c r ι
      (fun y => f (g y).1) (fun y => d (g y).1) (fun y => f (g y).2) y₀ := by
  intro n T hT θ hθ m M hm hb payoff initial hi mark
  have hk : K*‖g y₀‖ ≤ ε := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K)).trans_eq
    (mul_div_cancel₀ ε (by positivity : K ≠ 0))
  let U := fun (i : Fin n) (x : E × E) (v : ℝ × Z₀) => f x.1 (θ i v.1,v.2.1)
  let V₀ := fun (i : Fin n) (x : E × E) (v : ℝ × Z₀) => d x.1 (θ i v.1,v.2.1)
  let W₀ := fun (i : Fin n) (x : E × E) (v : ℝ × Z₀) => f x.2 (θ i v.1,v.2.1)
  have hz := exists_cirBandMarkedAdjoint hν hr ξ j T hT hκ hβ h hs
    (fun i => ι ∘ θ i) (fun i => hι.comp (hθ i)) U V₀ W₀
    (A := K) (fun i => hf _ (hθ i)) g hg hk m hm hb payoff hi
  refine hz.elim fun X hX => hX.elim fun Z hZ =>
    ⟨X,Z,hZ.1,hZ.2.2.1,hZ.2.2.2,fun hM hm₀ v hv => ?_⟩
  exact ae_nonneg_cirMarkedActions hν hr j false y₀ T hT (fun i => X i y₀)
    (half_pos hκ).le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ) hZ.2.1 Z
    hZ.2.2.1.self_of_nhds m hm hM hb hm₀ v hv

end DufetelleMath.MathematicalFinance
