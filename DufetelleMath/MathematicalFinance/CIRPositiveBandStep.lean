/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStep

/-! Positive transition operators recovered from a single unit mark. -/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open TopologicalSpace DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "B[" t "]" =>
  ((Lp V 2 τ[t] : Type) →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))

local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z₀" => (ℝ × ℝ)
local notation "Op" => (H →L[ℝ] H)

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I]
    {a : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ} {ι : I → Icc (0 : ℝ) T₀}
    {w d p : D → I × ℝ → ℝ} {y₀ : D}

local notation "read[" w "," θ "]" => fun t x => w y₀ (θ t,x)
local notation "Step[" θ "]" => IsCIRBandStep hν hr ξ j a (q ∘ ι ∘ θ) (c ∘ ι ∘ θ) (r ∘ ι ∘ θ)
  (read[w,θ]) (read[d,θ]) (read[p,θ])

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace I] in
/-- A terminal action represented along the shifted clock is a step
for the physical fields in the global time coordinate. -/
theorem isCIRBandStep_of_shift (θ : ℝ → I) {s t : ℝ} (hst : s ≤ t)
    {X : B[t-s]} {Z : Op}
    (hx : RepresentsCIRBandMarketAction hν hr ξ j a q c r (fun x => ι (θ (s+x)))
      (fun v => w y₀ (θ (s+v.1),v.2.1)) (fun v => d y₀ (θ (s+v.1),v.2.1))
      (fun v => p y₀ (θ (s+v.1),v.2.1)) X)
    (hz : IsPivotActionTerminal (sub_nonneg.mpr hst) S X Z) :
    Step[θ] s t Z := by
  have hh := RepresentsCIRBandMarketAction.timeForm hν hr ξ j
    (fun u x => w y₀ (θ (s+u),x)) (fun u x => d y₀ (θ (s+u),x))
    (fun u x => p y₀ (θ (s+u),x)) hx
  exact hh.elim fun A hA => ⟨hst,X,A,hz,hA.1,hA.2⟩

/-- The single mark equal to one gives positivity on arbitrary input
densities for the transition over any interval. -/
theorem HasCIRBandPriceAdjoint.positiveStep
    (h : HasCIRBandPriceAdjoint hν hr ξ j a q c r ι w d p y₀)
    {θ : ℝ → I} (hθ : Measurable θ) {s t : ℝ} (hst : s ≤ t) :
    ∃ Z : Op, Step[θ] s t Z ∧
      ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ᵐ z ∂μe, 0 ≤ Z v z := by
  let m := fun (_ : Fin 1) (_ : Z₀) => (1 : ℝ)
  have hm (i) : Measurable (m i) := measurable_const
  have hb (i) : ∀ᵐ z ∂μe, ‖m i z‖ ≤ 1 := ae_of_all _ fun _ => norm_one.le
  let θ' := fun (_ : Fin 1) (u : ℝ) => θ (s+u)
  have hmθ (i) : Measurable (θ' i) := hθ.comp (measurable_const.add measurable_id)
  have hi : AnalyticAt ℝ (fun _ : D => (0 : H)) y₀ := analyticAt_const
  have hh := h (fun _ : Fin 1 => t-s) (fun _ => sub_nonneg.mpr hst) θ' hmθ m
    (M := fun _ => 1) hm hb 0 hi
  refine hh.elim fun X hX => hX.elim fun Z hZ => ⟨Z 0 y₀,?_,?_⟩
  · exact isCIRBandStep_of_shift hν hr ξ j (w := w) (d := d) (p := p) (ι := ι) (y₀ := y₀)
      θ hst (hZ.1 0 y₀) (hZ.2.1.self_of_nhds 0)
  intro v hv
  have he := hZ.2.2.2 (fun _ => zero_le_one) (fun _ => ae_of_all _ fun _ => zero_le_one) v hv
  simp only [List.ofFn_succ,List.ofFn_zero,markedLinearPropagation,List.foldl_cons,List.foldl_nil] at he
  have h₁ := boundedRealLpMultiplier_ae (hm 0).aestronglyMeasurable (hb 0) (Z 0 y₀ v)
  exact (he.and h₁).mono fun z hz => hz.1.trans_eq (hz.2.trans (one_mul _))

end DufetelleMath.MathematicalFinance
