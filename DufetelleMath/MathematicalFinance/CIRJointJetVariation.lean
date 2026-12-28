/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSmallTimeForms
import DufetelleMath.MathematicalFinance.CIRPhysicalJointAction

/-! Physical jet evaluations select a unique joint current at each time. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "U" => (Θ × ℝ)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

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

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "Graph" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (Graph →L[ℝ] Graph →L[ℝ] ℝ)
local notation "Small" => HasCIRSmallBandCorrection (ν := ν) (rate := rate) j
local notation "Pair" => (Dir × Dir)

/-- The first coordinate perturbs the price term and the second one
perturbs the mixed term, with the respective spatial derivatives. -/
def IsCIRJointJetForm (a : ℝ) (q c d : R) (w p : D → Space) (u : D → Pair)
    (y : D) (i : Θ) (A : Y) : Prop :=
  IsCIRJointTimeForm hν hr j a (q i) (c i) (d i)
    (Val[w] y i) (Der[w] y i) (Val[p] y i) (Der[p] y i)
    (V (u y).1 i) (Dx[fun z => (u z).1] y i)
    (V (u y).2 i) (Dx[fun z => (u z).2] y i) A

local notation "Form" => IsCIRJointJetForm hT hs hν hr j

def HasCIRJointJetFormUniqueness : Prop :=
  ∀ {a : ℝ} {q c d : R} {w p : D → Space} {u : D → Pair}
    {y : D} {i : Θ} {A A' : Y},
    Form a q c d w p u y i A → Form a q c d w p u y i A' → A = A'

include T D s hT hs ν rate hν hr j iF in
omit iG iS in
theorem cirJointJetFormUniqueness :
    HasCIRJointJetFormUniqueness (D := D) hT hs hν hr j := by
  intro a q c d w p u y i A A' h h'
  exact @IsCIRJointTimeForm.unique ν rate hν hr j iF a (q i) (c i) (d i)
    (Val[w] y i) (Der[w] y i) (Val[p] y i) (Der[p] y i)
    (V (u y).1 i) (Dx[fun z => (u z).1] y i)
    (V (u y).2 i) (Dx[fun z => (u z).2] y i) A A' h h'

/-- Smallness of the joint perturbation at the reference is sufficient,
including for a nonzero scalar profile. -/
def HasCIRJointJetVariation : Prop :=
  ∀ (a : ℝ) {q c d : R} {x : D} {K : ℝ}, 0 ≤ K →
    HasCIRBandScore (ν := ν) (rate := rate) j q K →
    IsCIRBoundedMultiplier Fix[q] → IsCIRBoundedMultiplier Fix[c] → IsCIRBoundedMultiplier Fix[d] →
    ∀ (w p : D → Space) (u : D → Pair), IsCIRScalarFieldInput hT w x →
      IsCIRScalarFieldInput hT p x → AnalyticAt ℝ u x → u x = 0 →
      Small (Form a q c d w p u) x

include T D iG iS s hT hs ν rate hν hr j iF in
theorem cirJointJetVariation :
    HasCIRJointJetVariation (D := D) hT hs hν hr j := by
  intro a q c d x K hK hl hq hc hd w p u hw hp hu hz
  let b := fun y => (u y).1
  let k := fun y => (u y).2
  have hb : AnalyticAt ℝ b x := (ContinuousLinearMap.fst ℝ Dir Dir).analyticAt (u x) |>.comp hu
  have hk : AnalyticAt ℝ k x := (ContinuousLinearMap.snd ℝ Dir Dir).analyticAt (u x) |>.comp hu
  have hz₁ : b x = 0 := congrArg Prod.fst hz
  have hz₂ : k x = 0 := congrArg Prod.snd hz
  refine hasCIRSmallBandCorrection_joint hν hr j (a := a) (c := c) (d := d)
    (w := Val[w]) (w' := Der[w]) (p := Val[p]) (p' := Der[p])
    (b := Jet[b]) (e := Dx[b]) (k := Jet[k]) (l := Dx[k]) hK hl ?_
  exact fun _ hε => eventually_cirPhysicalJointAction hT hs hν hr j a hK hε hq hc hd
    w p b k hw hp hb hk hz₁ hz₂

end DufetelleMath.MathematicalFinance
