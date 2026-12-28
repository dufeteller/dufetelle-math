/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallJointSchedule
import DufetelleMath.MathematicalFinance.CIRJointIncrementPair
import DufetelleMath.MathematicalFinance.CIRBoundedMultiplier

/-! Realization of the physical Leibniz contributions on arbitrary time selections. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T₀ : ℝ} (j : ℝ)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "J" => cirJointCurrentForm hν hr j

local notation "Cost" => cirJointCurrentBudget ν rate

local notation "R" => (Θ → ℝ → ℝ)
local notation "S" => (D → Θ → ℝ → ℝ)
local notation "H" => (D → Θ → Z → ℝ)
local notation "U[" u "]" => (fun x (r : Ω) => u x r.1 r.2.1)
local notation "M[" u "]" => (fun x (r : Ω) => u x r.1 r.2)
local notation "Fix[" u "]" => (fun r : Ω => u r.1 r.2.1)

private theorem analytic_fixed (x : D) (q : R) (hq : IsCIRBoundedMultiplier Fix[q]) :
    IsAnalyticBoundedField x (fun _ => Fix[q]) := by
  obtain ⟨hm,K,hK,hb⟩ := hq
  exact IsAnalyticBoundedField.fixed x _ hm hK hb

/-- All four representatives of the joint current, with the two
derivative terms in each product, come from one analytic action.
The cost is uniform even under repeated selections of a date. -/
def HasCIRJointIncrementAction (a : ℝ) (q c d : R) (w w' p p' : S) (b e k l : H)
    (x : D) (K δ : ℝ) : Prop :=
  ∀ (T : ℝ) (θ : ℝ → Θ), Measurable θ → ∀ L : ℝ → B, Field L →
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖L t‖ ≤ K) →
    ∃ A B₀ C G : ℝ → D → B,
      (∀ t y, IsCIRJointIncrement (ν := ν) (rate := rate) j a (q (θ t)) (c (θ t)) (d (θ t))
        (w y (θ t)) (w' y (θ t)) (p y (θ t)) (p' y (θ t)) (b y (θ t)) (e y (θ t))
        (k y (θ t)) (l y (θ t)) (A t y) (B₀ t y) (C t y) (G t y)) ∧
      HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j
        (fun t y => J (A t y) (B₀ t y) (C t y) (G t y) (L t)) x δ

theorem eventually_cirJointIncrementAction (a : ℝ) {q c d : R} {w w' p p' : S} {b e k l : H}
    {x : D} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hq : IsCIRBoundedMultiplier Fix[q]) (hc : IsCIRBoundedMultiplier Fix[c])
    (hd : IsCIRBoundedMultiplier Fix[d])
    (hw : IsAnalyticBoundedField x U[w]) (hw' : IsAnalyticBoundedField x U[w'])
    (hp : IsAnalyticBoundedField x U[p]) (hp' : IsAnalyticBoundedField x U[p'])
    (hb : IsAnalyticBoundedField x M[b]) (he : IsAnalyticBoundedField x M[e])
    (hk : IsAnalyticBoundedField x M[k]) (hl : IsAnalyticBoundedField x M[l])
    (hz : ∀ t z, b x t z = 0 ∧ e x t z = 0 ∧ k x t z = 0 ∧ l x t z = 0) :
    ∀ᶠ y in 𝓝 x, ∃ δ, δ ≤ Cost K*ε ∧
      HasCIRJointIncrementAction j hν hr a q c d w w' p p' b e k l y K δ := by
  have ha := IsAnalyticBoundedField.const («Ω» := Ω) x a
  have ha' := IsAnalyticBoundedField.const («Ω» := Ω) x (a/2)
  have ho := IsAnalyticBoundedField.const («Ω» := Ω) x 1
  have hd' := analytic_fixed x d hd
  have hc' := analytic_fixed x c hc
  have hq' := ho.add (analytic_fixed x q hq)
  have u := hb.mul hw
  have v := hk.mul hp
  refine eventually_cirSmallJointAction j hν hr hK hε (ha.mul u)
    (((ha'.mul hq').mul u).add (ha'.mul ((hb.mul hw').add (he.mul hw))))
    (hc'.mul v) ((hc'.mul ((hk.mul hp').add (hl.mul hp))).add (hd'.mul v)) ?_
  intro z
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz z.1 z.2
  simp only [h₁,h₂,h₃,h₄,zero_mul,mul_zero,add_zero,and_self]

end DufetelleMath.MathematicalFinance
