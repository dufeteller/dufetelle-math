/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarFieldLift
import DufetelleMath.MathematicalFinance.CIRJointFieldLift
import DufetelleMath.MathematicalFinance.CIRJointIncrementAction

/-! Extra physical currents from the scalar and joint jets on every price schedule. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)
local notation "F" => (boundedMeasurableFields Ω : Type)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

variable (hT : 0 ≤ T) (hs : 2 ≤ s)
local notation "Space" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "Eval" => scalarPriceRepresentative hT hs

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "R" => (Θ → ℝ → ℝ)
local notation "Fix[" u "]" => (fun r : Ω => u r.1 r.2.1)
local notation "Val[" w "]" => (fun y t z => 1 + Eval (w y) t z)
local notation "Der[" w "]" => (fun y t => deriv (Eval (w y) t))
local notation "Jet[" w "]" => (fun y => V (w y))
local notation "Dx[" w "]" =>
  (fun y t (z : Z) => deriv (fun x => V (w y) t (x,z.2)) z.1)

/-- The only quantities required to vanish at the reference are the
joint directions. The full scalar profiles may be noncentered. -/
def HasCIRPhysicalJointAction : Prop :=
  ∀ (a : ℝ) {q c d : R}
    {x : D} {K ε : ℝ} (_hK : 0 ≤ K) (_hε : 0 < ε)
    (_hq : IsCIRBoundedMultiplier Fix[q]) (_hc : IsCIRBoundedMultiplier Fix[c])
    (_hd : IsCIRBoundedMultiplier Fix[d])
    (w p : D → Space) (b k : D → Dir)
    (_hw : IsCIRScalarFieldInput hT w x)
    (_hp : IsCIRScalarFieldInput hT p x)
    (_hb : AnalyticAt ℝ b x) (_hk : AnalyticAt ℝ k x) (_hb₀ : b x = 0) (_hk₀ : k x = 0),
    ∀ᶠ y in 𝓝 x, ∃ δ, δ ≤ cirJointCurrentBudget ν rate K*ε ∧
      HasCIRJointIncrementAction j hν hr a q c d Val[w] Der[w] Val[p] Der[p]
        Jet[b] Dx[b] Jet[k] Dx[k] y K δ

include T D iG iS s hT hs ν rate hν hr j iF in
theorem eventually_cirPhysicalJointAction :
    HasCIRPhysicalJointAction (D := D) hT hs hν hr j := by
  intro a q c d x K ε hK hε hq hc hd w p b k hw hp hb hk hb₀ hk₀
  have hw' := cirAnalyticScalarFields (D := D) hT hs x w hw
  have hp' := cirAnalyticScalarFields (D := D) hT hs x p hp
  have hb' := cirAnalyticJointFields (D := D) (s := s) (T := T) x b hb
  have hk' := cirAnalyticJointFields (D := D) (s := s) (T := T) x k hk
  have h₁ := IsAnalyticBoundedField.const («Ω» := Ω) x 1
  refine eventually_cirJointIncrementAction j hν hr a hK hε hq hc hd
    (w := Val[w]) (w' := Der[w]) (p := Val[p]) (p' := Der[p])
    (b := Jet[b]) (e := Dx[b]) (k := Jet[k]) (l := Dx[k])
    (h₁.add hw'.1) hw'.2 (h₁.add hp'.1) hp'.2 hb'.1 hb'.2 hk'.1 hk'.2 ?_
  intro t z
  rw [hb₀,hk₀]
  have hV := (cirJointVarianceValue_linear (s := s) t z).map_zero
  have hD := (cirJointVarianceDx_linear (s := s) t z).map_zero
  exact ⟨hV,hD,hV,hD⟩

end DufetelleMath.MathematicalFinance
