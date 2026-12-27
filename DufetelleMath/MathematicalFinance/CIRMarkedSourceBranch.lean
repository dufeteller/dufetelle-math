/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositivePerturbedBranch
import DufetelleMath.MathematicalFinance.CIRPreconditionedBranch

/-! Composition of the normalized perturbations with the reference source operators and inverse. -/

open Filter Metric
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

open private norm_moment_le norm_solvedPure_le norm_solvedProduct_le solvedProduct
  from DufetelleMath.MathematicalFinance.CIRPreconditionedBranch

variable {X Z Y E Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PointwiseBanachAlgebraData Z Ω) (p k : X →L[ℝ] Z)
    (S : (Z × Z) →L[ℝ] Y) (B : (Z × Z) →L[ℝ] X →L[ℝ] Y) (T : Y →L[ℝ] X)

local notation "A" => PointwiseBanachAlgebra D
local notation "P" => (PointwiseBanachAlgebra.ofBaseCLM D).comp p
local notation "Q" => (PointwiseBanachAlgebra.ofBaseCLM D).comp k
local notation "J" => (PointwiseBanachAlgebra.toBaseCLM D).prodMap (PointwiseBanachAlgebra.toBaseCLM D)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (F : Y) (h : E →L[ℝ] (PointwiseBanachAlgebra D)) (G : E × (Z × Z) × X → Y) (m : E × X → Z)

local notation "mark[" w "]" => PointwiseBanachAlgebra.ofBaseCLM D (m w)
local notation "src[" e "," x "," v "]" => G (e,J (1+(v).1,1+(v).2),x)

/-- The extra source acts on the full two scalar profiles. The pure and
product terms of the reference act on their increments. T is the signed
solution operator for the chosen convention of the divergence. -/
def IsCIRMarkedSourceState (e : E) (x : X) (v : A × A) : Prop :=
  IsCIRPositiveMarkedPair D P Q (h e) mark[(e,x)] x v ∧
  x = T (F + src[e,x,v] + S (J (v - cirPriceVariation (P x - Q x))) + B (J v) x)

/-- A state branch analytic in all perturbations with the scalar profiles
and uniqueness in a neighborhood of the reference state. -/
def HasCIRMarkedSourceBranch (r : ℝ) : Prop :=
  ∃ (x : E → X) (v : E → A × A), AnalyticAt ℝ x 0 ∧ AnalyticAt ℝ v 0 ∧
    (∀ᶠ e in 𝓝 (0 : E), ‖(x e,v e)‖ < r ∧
      (∀ t, 0 < 1 + ev t (Q (x e) + mark[(e,x e)])) ∧
      IsCIRMarkedSourceState D p k S B T F h G m e (x e) (v e)) ∧
    (∀ᶠ w in 𝓝 ((0 : E),x 0), ∀ v, IsCIRMarkedSourceState D p k S B T F h G m w.1 w.2 v →
      w.2 = x w.1)

private theorem analyticSourceInput (v : E × X × A × A) :
    AnalyticAt ℝ (fun w : E × X × A × A => (w.1,J (1+w.2.2.1,1+w.2.2.2),w.2.1)) v := by
  let R := (ContinuousLinearMap.snd ℝ X (A × A)).comp (ContinuousLinearMap.snd ℝ E (X × A × A))
  have hz : AnalyticAt ℝ (fun w => J ((1,1) + R w)) v :=
    ((J).analyticAt _).comp (f := fun w => ((1,1) + R w)) (analyticAt_const.add (R.analyticAt v))
  exact analyticAt_fst.prod (hz.prod (analyticAt_fst.comp analyticAt_snd))

variable [CompleteSpace Z] [CompleteSpace X]

theorem hasCIRMarkedSourceBranch {M K N H r d δ : ℝ}
    (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hS : ‖S‖ ≤ K) (hB : ‖B‖ ≤ N) (hT : ‖T‖ ≤ H)
    (hr : IsCIRQuadraticRadius ((D.bound : ℝ)*M) (H*K) (H*N) r d δ) (hf : H*‖F‖ ≤ δ)
    (hg : ∀ z x, AnalyticAt ℝ G (0,z,x)) (hm : ∀ x, AnalyticAt ℝ m (0,x))
    (hg₀ : ∀ z x, G (0,z,x) = 0) (hm₀ : ∀ x, m (0,x) = 0) :
    HasCIRMarkedSourceBranch D p k S B T F h G m r := by
  let a (v : E × X × A × A) := (v.1,J (1+v.2.2.1,1+v.2.2.2),v.2.1)
  let g (v : E × X × A × A) := T (G (a v))
  let b (w : E × X) := mark[w]
  have ha (u : X × A × A) : AnalyticAt ℝ g (0,u) :=
    (T.analyticAt _).comp (f := G ∘ a)
      ((hg (J (1+u.2.1,1+u.2.2)) u.1).comp (f := a) (analyticSourceInput D _))
  have hb (x : X) : AnalyticAt ℝ b (0,x) :=
    ((PointwiseBanachAlgebra.ofBaseCLM D).analyticAt _).comp (hm x)
  have he := hasCIRPositivePerturbedBranch D P Q (T.comp (S.comp J)) (solvedProduct D B T)
    (T F) h g b (norm_moment_le D p hp) (norm_moment_le D k hk)
    (norm_solvedPure_le D S T hS hT) (norm_solvedProduct_le D B T hB hT) hr
    ((T.le_of_opNorm_le hT F).trans hf) ha hb
    (fun u => by simp only [g,a,hg₀,map_zero]) (fun x => by simp only [b,hm₀,map_zero])
  obtain ⟨x,v,hx,hv,he,hu⟩ := he
  refine ⟨x,v,hx,hv,?_,?_⟩
  · filter_upwards [he] with e h'
    refine ⟨h'.1,h'.2.1,h'.2.2.1,?_⟩
    rw [map_add T,map_add T,map_add T]
    exact h'.2.2.2
  · filter_upwards [hu] with w hw v hv
    refine hw ⟨v,hv.1,?_⟩
    have hh := hv.2
    rw [map_add T,map_add T,map_add T] at hh
    exact hh

end DufetelleMath.MathematicalFinance.BanachLSV
