import DufetelleMath.MathematicalFinance.CIRBandPriceAdjoint
import DufetelleMath.MathematicalFinance.CIRLightTerminal
import Foundations.Analysis.FixedMarkedPrice

/-! The marked variational price between physical observation dates. -/
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirPriceAdjointGraphGroup cirPriceAdjointGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "Θ" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {T : ℝ} (hT : 0 ≤ T)

local notation "I" => Icc (0 : ℝ) T
local notation "M" => (ℝ × ℝ)
local notation "Δ[" s "," t "]" => ((t : I).val - (s : I).val)
local notation "shift[" s "]" => fun u : ℝ => clampTimeInterval hT ((s : I).val + u)

/-- Start from the unit relative density and integrate the propagated
signed density against the product reference at the observation date.
Zero-length steps are allowed, in particular for a mark at time zero. -/
theorem HasCIRBandPriceAdjoint.physicalPrice {a : ℝ} {q c r : Θ → ℝ → ℝ} {ι : I → Θ}
    {w d p : D → I × ℝ → ℝ} {y₀ : D}
    (h : HasCIRBandPriceAdjoint hν hr ξ j₀ a q c r ι w d p y₀)
    {Q : ℝ → ℝ → ℝ} (hp : IsCIRRegularReference ν rate T Q)
    {n : ℕ} (s t : Fin n → I) (hst : ∀ i, s i ≤ t i)
    (m : Fin n → M → ℝ) {N : Fin n → ℝ}
    (hm : ∀ i, Measurable (m i)) (hb : ∀ i, ∀ᵐ z ∂μe, ‖m i z‖ ≤ N i) (u : I) :
    let mark := fun i => boundedRealLpMultiplier (hm i).aestronglyMeasurable (hb i)
    let θ := fun i => shift[s i]
    ∃ (e : H) (ℓ : H →L[ℝ] ℝ) (X : ∀ i, D → B[Δ[s i,t i]]) (Z : Fin n → D → H →L[ℝ] H),
      let steps := List.ofFn fun i => (Z i,mark i)
      let f := fun y => ∫ z, markedLinearPropagation steps y e z ∂cirPriceGammaLaw ν rate (Q u.val)
      (∀ᵐ z ∂μe, e z = 1) ∧ RepresentsCIRLightTerminal (Q u.val) ℓ ∧
      (∀ i y, RepresentsCIRBandMarketAction hν hr ξ j₀ a q c r (ι ∘ θ i)
        (fun v => w y (θ i v.1,v.2.1)) (fun v => d y (θ i v.1,v.2.1))
        (fun v => p y (θ i v.1,v.2.1)) (X i y)) ∧
      (∀ᶠ y in 𝓝 y₀, ∀ i, IsPivotActionTerminal (sub_nonneg.mpr (show (s i).val ≤ (t i).val from hst i))
        S (X i y) (Z i y)) ∧ IsFixedMarkedPriceAt y₀ steps e ℓ f ∧
      ((∀ i, 0 ≤ N i) → (∀ i, ∀ᵐ z ∂μe, 0 ≤ m i z) →
        ∀ᵐ z ∂μe, 0 ≤ markedLinearPropagation steps y₀ e z) := by
  intro mark θ
  have hut := IsCIRRegularReference.lightTerminal hν hr hp
  refine hut.elim fun e he₀ => he₀.elim fun B₀ he' => (he'.2.2 u).elim fun ℓ hℓ => ?_
  have he := he'.1
  have hl := hℓ.2
  let duration (i : Fin n) := Δ[s i,t i]
  have hΔ (i) : 0 ≤ duration i := sub_nonneg.mpr (hst i)
  have hθ (i) : Measurable (θ i) :=
    (clampTimeInterval hT).measurable.comp (measurable_const.add measurable_id)
  have hi : AnalyticAt ℝ (fun _ : D => e) y₀ := analyticAt_const
  have hv := h duration hΔ θ hθ m hm hb ℓ hi
  refine hv.elim fun X hX => hX.elim fun Z hZ =>
    ⟨e,ℓ,X,Z,he,hl,hZ.1,hZ.2.1,?_,fun hN hm₀ => hZ.2.2.2 hN hm₀ e ?_⟩
  · exact HasMarkedAdjointAt.fixed hZ.2.2.1 (fun y => (hl _).2.symm)
  · exact he.mono fun z hz => zero_le_one.trans_eq hz.symm

end DufetelleMath.MathematicalFinance
