/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem
import DufetelleMath.MathematicalFinance.CIRPhysicalJetPast

/-! A uniformly bounded causal two-weight solution operator on all initial intervals. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (T₀ : ℝ)
  [lo : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [hi : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀

variable (n : ℕ) (P : ∀ t : Icc (0 : ℝ) T₀, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
  {X : Icc (0 : ℝ) T₀ → Type} [xg : ∀ t, NormedAddCommGroup (X t)] [xs : ∀ t, NormedSpace ℝ (X t)]

local notation "Op[" t "," h "]" => cirJetLinearOperator hν hr h n (X t)
local notation "V[" t "," h "," S "," x "]" => cirJetLinearOperatorApply (X := X t) hν hr h n ((S) t h) x
local notation "L[" t "," R "," f "]" => cirJetSolvedLight (X := X t) hν hr (P := P t) ((R) t) ((f) t)
local notation "H[" t "," R "," f "]" => cirJetSolvedHeavy (X := X t) hν hr (P := P t) ((R) t) ((f) t)

variable (f₀ : ∀ t : Icc (0 : ℝ) T₀, X t → cirJetFluxFamily (T := t.val) hν hr false)
  (f₁ : ∀ t : Icc (0 : ℝ) T₀, X t → cirJetFluxFamily (T := t.val) hν hr true)

/-- Causal action on every initial interval of the horizon. -/
def CIRJetOperatorCausal (S : ∀ (t : I) (h : 0 ≤ t.val), Op[t,h]) : Prop :=
  ∀ (t T : I) (ht : 0 ≤ t.val) (hT : 0 ≤ T.val) (htT : t.val ≤ T.val) (x : X T) (y : X t),
    CIRJetFluxPast hν hr (f₀ T x) (f₀ t y) (f₁ T x) (f₁ t y) →
    CIRJetEnergyPast hν hr ht htT hT n V[T,hT,S,x] V[t,ht,S,y]

/-- A single family of continuous linear maps solves the physical equations for all inputs.
The same graph bounds, price estimates and operator norm bound hold at every duration.
Causality concerns all the weak derivatives, including the continuous traces. -/
def HasCIRPhysicalJetInverse : Prop :=
  ∃ B₀ B₁ B : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B ∧
    ∃ (R : ∀ (t : I) (j : ℤ), CIRPhysicalJetResolution hν hr (P t j) B₀ B₁) (S : ∀ (t : I) (h : 0 ≤ t.val), Op[t,h]),
      (∀ t : I, CIRPhysicalJetMapBound (X := X t) hν hr n (P := P t) (R t) (f₁ t) B) ∧
      (∀ (t : I) (h : 0 ≤ t.val), IsCIRJetLinearSolution (X := X t) hν hr h n L[t,R,f₁] H[t,R,f₁] B (S t h)) ∧
      CIRJetOperatorCausal hν hr T₀ n (X := X) f₀ f₁ S

private theorem past_of_resolutions
    (hs : CIRPhysicalJetSystem hν hr T₀ n P)
    (hf : ∀ t : I, CIRPhysicalJetSources (X := X t) hν hr n (f₀ t) (f₁ t))
    {B₀ B₁ B : ℝ} (R : ∀ (t : I) (j : ℤ), CIRPhysicalJetResolution hν hr (P t j) B₀ B₁)
    (S : ∀ (t : I) (h : 0 ≤ t.val), Op[t,h])
    (hb : ∀ t : I, CIRPhysicalJetMapBound (X := X t) hν hr n (P := P t) (R t) (f₁ t) B)
    (lin : ∀ (t : I) (h : 0 ≤ t.val), IsCIRJetLinearSolution (X := X t) hν hr h n L[t,R,f₁] H[t,R,f₁] B (S t h)) :
    CIRJetOperatorCausal hν hr T₀ n (X := X) f₀ f₁ S := by
  intro t T ht hT htT x y hp
  have eq := @cirJetLinearSolution_past ν rate T.val hν hr lo hi t.val ht htT hT
    (X T) (X t) (xg T) (xs T) (xg t) (xs t) n (P T) (P t) (hs.2.2.1 t T htT)
    B₀ B₁ B (R T) (R t) (f₀ T) (f₀ t) (f₁ T) (f₁ t) (hf T) (hf t) (hb T)
    (S T hT) (S t ht)
    (lin T hT) (lin t ht) x y hp
  exact eq

/-- Initial-interval uniqueness yields causality for the linear solutions selected at each time. -/
theorem hasCIRPhysicalJetInverse_of_assembly
    (hs : CIRPhysicalJetSystem hν hr T₀ n P)
    (hf : ∀ t : I, CIRPhysicalJetSources (X := X t) hν hr n (f₀ t) (f₁ t))
    (assemble : ∀ (t : I) (ht : 0 ≤ t.val) {B₀ B₁ B : ℝ}
      (R : ∀ j, CIRPhysicalJetResolution hν hr (P t j) B₀ B₁), 0 ≤ B →
      CIRPhysicalJetMapBound (X := X t) hν hr n (P := P t) R (f₁ t) B →
      ∃ S : Op[t,ht], IsCIRJetLinearSolution (X := X t) hν hr ht n
        (cirJetSolvedLight (X := X t) hν hr (P := P t) R (f₁ t))
        (cirJetSolvedHeavy (X := X t) hν hr (P := P t) R (f₁ t)) B S) :
    HasCIRPhysicalJetInverse hν hr T₀ n P f₀ f₁ := by
  refine hs.1.elim fun B₀ h => h.elim fun B₁ he => ?_
  let R (t : I) (j : ℤ) : CIRPhysicalJetResolution hν hr (P t j) B₀ B₁ := Classical.choice (he.2.2 t j)
  have H := @exists_cirPhysicalJetMapBound ν rate hν hr lo hi I (fun t => t.val) n P hs.2.2.2
    B₀ B₁ he.1 he.2.1 R X xg xs f₀ f₁ hf
  refine H.elim fun B hb => ?_
  have lin (t : I) (ht : 0 ≤ t.val) := assemble t ht (R t) hb.1 (hb.2 t)
  let S (t : I) (ht : 0 ≤ t.val) : Op[t,ht] := (lin t ht).choose
  refine ⟨B₀,B₁,B,he.1,he.2.1,hb.1,R,S,hb.2,fun t h => (lin t h).choose_spec,?_⟩
  exact past_of_resolutions hν hr T₀ n P (X := X) f₀ f₁ hs hf R S (hb.2)
    (fun t h => (lin t h).choose_spec)

end DufetelleMath.MathematicalFinance
