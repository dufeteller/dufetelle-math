/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAffinePivotAction
import DufetelleMath.MathematicalFinance.CIRFrozenJetFamily
import DufetelleMath.MathematicalFinance.CIRPositivePivotAction

/-! Frozen CIR actions from relative jets and a measurable reference form. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFrozenActionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFrozenActionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "U" => (Lp V 2 τ : Type)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "D" => (U →L[ℝ] F)

local notation "Loc" => cirLocalSpatialForm hν hr ξ j heavy
local notation "Form[" a "," b "," c "," L "," σ "," q "]" =>
  fun t : ℝ => Loc (a t) (b t) (c t) (L t) (σ t) (q t)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j heavy

local notation "W" => (B × B × B)
local notation "Flux" => cirLocalHorizontalFluxCoefficientMap hν hr j heavy
local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy Flux
local notation "A[" b "," L "," σ "," q "]" =>
  (fun t : ℝ => Loc (b t).1 (b t).2.1 (b t).2.2 (L t) (σ t) (q t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Z" => (ℝ × ℝ)
local notation "At[" f "," x "," t "]" => (fun z : Z => f x (t,z))

/-- The vertical score and the potential have a separate bound.
Only the horizontal and price-score budget enters the perturbation test. -/
def HasCIRFrozenReference (b : ℝ → W) (L σ q : ℝ → B) (M N κ k : ℝ) : Prop :=
  HasCIRMeasurableTriple j heavy b ∧ Field L ∧ Field σ ∧ Field q ∧
  0 ≤ M ∧ 0 < κ ∧ 0 ≤ k ∧
  ∀ᵐ t ∂τ, ‖b t‖ ≤ M ∧ ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ N ∧ ‖q t‖ ≤ N ∧
    ∀ v : V, κ*‖v‖^2 ≤ A[b,L,σ,q] t v v + k/2*‖S v‖^2

/-- The action is represented by the exact frozen current at each time. -/
def RepresentsCIRFrozenAction (b : ℝ → W) (L σ q : ℝ → B)
    (w d p : ℝ × Z → ℝ) (X : D) : Prop :=
  ∃ u : ℝ → W, RepresentsPivotAction X A[u,L,σ,q] ∧
    ∀ t, IsCIRFrozenTriple (b t) (u t)
      (fun z => w (t,z)) (fun z => d (t,z)) (fun z => p (t,z))

local notation "Ref" => HasCIRFrozenReference (T := T) hν hr ξ j heavy
local notation "Rep" => RepresentsCIRFrozenAction (T := T) hν hr ξ j heavy

variable {M N κ k : ℝ} {w d p : E → ℝ × Z → ℝ} {C : ℝ}

theorem exists_cirFrozenJetAction
    {b : ℝ → W} {L σ q : ℝ → B} (h : Ref b L σ q M N κ k) (hf : IsCIRFrozenJetData μe w d p C) :
    ∃ X : E → D, (∀ x, Rep b L σ q (w x) (d x) (p x) (X x)) ∧
      (∀ x, ‖X x-X 0‖ ≤ K (max M N)*(M*(5*C+7*C/2))*‖x‖) ∧ ∀ x, AnalyticAt ℝ X x := by
  have h₀ := h.2.2.2.2
  have hM := h₀.1
  have hb := h₀.2.2.2
  have hC := hf.1
  have hj := exists_cirFrozenTripleFamily j heavy b h.1 hf
  refine hj.elim fun J hJ => ?_
  let u := fun (x : E) (t : ℝ) => b t + J t x
  have hz (t : ℝ) : u 0 t = b t := (congrArg (b t + ·) (map_zero (J t))).trans (add_zero _)
  have hu : ∀ᵐ t ∂τ, ‖u 0 t‖ ≤ max M N ∧ ‖L t‖ ≤ max M N ∧
      ‖σ t‖ ≤ max M N ∧ ‖q t‖ ≤ max M N := by
    refine hb.mono fun t ht => ?_
    rw [hz]
    exact ⟨le_max_of_le_left ht.1,le_max_of_le_left ht.2.1,
      le_max_of_le_right ht.2.2.1,le_max_of_le_right ht.2.2.2.1⟩
  have hd (x : E) : ∀ᵐ t ∂τ, u x t-u 0 t = J t x ∧ ‖J t x‖ ≤ M*(5*C+7*C/2)*‖x‖ := by
    refine hb.mono fun t ht => ⟨?_,hJ.2.2 x t hM ht.1⟩
    rw [hz]
    exact add_sub_cancel_left _ _
  have hc : 0 ≤ M*(5*C+7*C/2) := by positivity
  have ha := exists_cirAffinePivotAction hν hr ξ j heavy u L σ q J hJ.1 h.2.1 h.2.2.1 h.2.2.2.1
    (le_max_of_le_left hM) hc hu hd
  exact ha.elim fun X hX => ⟨X,fun x => ⟨u x,hX.1 x,hJ.2.1 x⟩,hX.2⟩

theorem RepresentsCIRFrozenAction.local_of_small
    {b : ℝ → W} {L σ q : ℝ → B} (h : Ref b L σ q M N κ k)
    (hf : IsCIRFrozenJetData μe w d p C) {X : D} {x : E}
    (hx : Rep b L σ q (w x) (d x) (p x) X)
    {ε : ℝ} (he : C*‖x‖ ≤ ε) (hsmall : K M*(M*(5*ε+7*ε/2)) ≤ κ/2) :
    IsCIRLocalPivotAction j heavy X (κ/2) k := by
  have h₀ := h.2.2.2.2
  have hn := (mul_nonneg hf.1 (norm_nonneg x)).trans he
  refine hx.elim fun u hu => ?_
  refine isCIRLocalPivotAction_of_representation hν hr ξ j heavy (fun t => (u t).1)
    (fun t => (u t).2.1) (fun t => (u t).2.2) L σ q hu.1 ?_
  refine h₀.2.2.2.mono fun t ht => ?_
  exact cirLocalSpatialForm_garding_of_relative_coefficients hν hr ξ j heavy
    (b t) (u t) (L t) (σ t) (q t) h₀.1 hn hn ht.1 ht.2.1
    (fun z => 1+w x (t,z)) At[d,x,t] (fun z => 1+p x (t,z))
    (IsCIRFrozenJetData.envelope j heavy hf x t he) (hu.2 t) hsmall ht.2.2.2.2

end DufetelleMath.MathematicalFinance
