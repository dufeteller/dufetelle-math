/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassEquation
import DufetelleMath.MathematicalFinance.CIRMassPriceProfiles

/-! Conservation of mass for light equations with bounded reference paths. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

section

variable {ν rate T : ℝ} (hT : 0 < T) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- The perturbation has zero physical mass at every date for any
order-zero solution driven by a normalized flux pair. -/
def HasCIRMassBalance (p : ℝ → ℝ → ℝ) (P : CIRPhysicalJetEquation ν rate j T) : Prop :=
  ∀ (g : cirPhysicalJetTimeGraph ν rate j T false) (y : cirPhysicalJetSource ν rate j T false),
    P.light g = P.raw y → ∀ t : Icc (0 : ℝ) T,
      ∃ v : Lp ℝ 2 μ, (∀ᵐ z ∂μ, v z = p t.val z.1 / cirPriceBandWeight j z.1) ∧
        ⟪zeroTracePivotTrace hT.le S g t, v⟫_ℝ = 0

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "F" => cirPhysicalJetSource ν rate 0 T false
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 true)]
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "W" => C(Θ,BC)
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr 0 false (cirBoundedPriceCoefficient 0 g)
local notation "z[" t "]" => projIcc 0 T hT.le t

/-- A common proof for both references. Only the price ratio, test score
and logarithmic time derivative of the reference enter the mass test. -/
theorem hasCIRMassBalance_of_paths (ξ : ℝ) (p f : ℝ → ℝ → ℝ)
    (L q : W) (R : CIRPhysicalJetEquation ν rate 0 T) {M : ℝ}
    (heq : ∀ t ∈ Θ, ∀ x, f t x = p t x / cirPriceBandWeight 0 x)
    (hs : ∀ t ∈ Θ, ContDiff ℝ ∞ (f t))
    (hb : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ M ∧ ‖deriv (f t) x‖ ≤ M)
    (hc : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hx : ∀ t : Θ, ∀ x, deriv (f t.val) x = -L t x * f t.val x)
    (hd : ∀ t : Θ, 0 < t.val → ∀ x,
      HasDerivAt (fun s => f s x) (q t x * f t.val x) t.val)
    (he : ∀ (g : G) (y : F), R.light g = R.raw y → ∀ᵐ t ∂τ, ∃ a b c : B,
      g.val.2 t + cirFullLinearizedSpatialForm hν hr 0 ξ a b c P[L z[t]] P[q z[t]] (g.val.1 t) =
        cirPhysicalFluxPairSource hν hr 0 false P[L z[t]] 0 (y t)) :
    HasCIRMassBalance hT 0 p R := by
  let d := fun t x => q z[t] x * f t x
  have hder (x : ℝ) : ContinuousOn (fun t => deriv (f t) x) Θ := by
    have hL : Continuous (fun t => L z[t] x) := by
      let ev : BC →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
      exact ev.continuous.comp (L.continuous.comp continuous_projIcc)
    refine (hL.neg.continuousOn.mul (hc x)).congr ?_
    intro t ht
    change deriv (f t) x = - L z[t] x * f t x
    rw [projIcc_of_mem hT.le ht]
    exact hx ⟨t,ht⟩ x
  have ht' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) :
      HasDerivAt (fun s => f s x) (d t x) t := by
    unfold d
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
    exact hd ⟨t,Ioo_subset_Icc_self ht⟩ ht.1 x
  have hN (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) : ‖d t x‖ ≤ ‖q‖*M := by
    unfold d
    rw [norm_mul]
    exact mul_le_mul (((q z[t]).norm_coe_le_norm x).trans (q.norm_coe_le_norm _))
      (hb t (Ioo_subset_Icc_self ht) x).1 (norm_nonneg _) (norm_nonneg q)
  intro g y hg t
  have h : ∀ᵐ s ∂τ, IsCIRMassEquationAt hν hr ξ (f s) (d s) (g.val.1 s) (g.val.2 s) (y s) := by
    let lift := cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae 0 hν hr false
    refine ((he g y hg).and (ae_restrict_mem measurableSet_Ioc)).mono fun s hh => ?_
    refine hh.1.elim fun a ha => ha.elim fun b hb' => hb'.elim fun c he' =>
      ⟨a,b,c,P[L z[s]],P[q z[s]],?_,?_,he'⟩
    · refine (lift (L z[s])).mono fun z hz => ?_
      rw [hz,projIcc_of_mem hT.le (Ioc_subset_Icc_self hh.2)]
      exact hx ⟨s,Ioc_subset_Icc_self hh.2⟩ z.1
    · exact (lift (q z[s])).mono fun z hz => congrArg (fun v => v * f s z.1) hz.symm
  have hv := cirMassEquation_conserved hν hr hT ξ f d hs hb hc hder ht' hN g y h t
  exact ⟨hv.choose,hv.choose_spec.1.mono fun z hz => hz.trans (heq t.val t.prop z.1),hv.choose_spec.2⟩

end DufetelleMath.MathematicalFinance
