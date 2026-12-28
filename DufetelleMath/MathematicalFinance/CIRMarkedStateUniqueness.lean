/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PositivePairContinuation
import DufetelleMath.MathematicalFinance.CIRPositiveMarkedSelection

/-! Local uniqueness in the state for the perturbed normalized CIR system. -/

open Metric Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {Y Ω X E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PointwiseBanachAlgebraData Y Ω)

local notation "A" => PointwiseBanachAlgebra D
local notation "U" => (X × A × A)
local notation "P" => (E × U)
local notation "ev" => PointwiseBanachAlgebra.evalAlgHom (D := D)

variable (p k : X →L[ℝ] (PointwiseBanachAlgebra D)) (L : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X)
  (B : ((PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D)) →L[ℝ] X →L[ℝ] X)
  (f : X) (h : E →L[ℝ] (PointwiseBanachAlgebra D))
  (g : E × X × (PointwiseBanachAlgebra D) × (PointwiseBanachAlgebra D) → X)
  (m : E × X → (PointwiseBanachAlgebra D))

variable [CompleteSpace Y] {M K N r d δ : ℝ}

private theorem exists_pair_selector (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hr : IsCIRQuadraticRadius M K N r d δ)
    (hm : ∀ x, AnalyticAt ℝ m (0,x)) (hm₀ : ∀ x, m (0,x) = 0)
    (u : U) (hu : u ∈ ball (0 : U) r)
    (he : IsCIRPerturbedSystem p k L B (f+g (0,u)) (h 0) (m (0,u.1)) u) :
    ∃ a : E × X → A × A, Tendsto a (𝓝 (0,u.1)) (𝓝 u.2) ∧
      ∀ᶠ v in 𝓝 ((0 : E),u.1), IsCIRPositiveMarkedPair D p k (h v.1) (m v) v.2 (a v) := by
  have hn := (mem_ball_zero_iff.mp hu).le
  have hx := (norm_fst_le u).trans hn
  have hs := (norm_snd_le u).trans (hn.trans hr.half)
  have hc : ‖k u.1 + m (0,u.1)‖ ≤ 1/2 := by
    rw [hm₀,add_zero]
    exact cir_markedMoment_half D k hk hr hx
  have heq := he.2.1
  rw [add_assoc (1 : A)] at heq
  obtain ⟨a,ha,ha₀,hv⟩ := exists_positivePairContinuation D (h 0) (p u.1)
    (k u.1 + m (0,u.1)) u.2.1 u.2.2 (by simp) (cir_markedMoment_half D p hp hr hx)
    hc ((norm_fst_le u.2).trans hs) ((norm_snd_le u.2).trans hs) heq he.2.2
  let c (v : E × X) := (h v.1,p v.2,k v.2 + m v)
  have ht : ContinuousAt c (0,u.1) :=
    (h.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds
      ((p.continuous.continuousAt.comp continuousAt_snd).prodMk_nhds
        ((k.continuous.continuousAt.comp continuousAt_snd).add (hm u.1).continuousAt))
  refine ⟨a ∘ c,?_,ht.tendsto.eventually hv⟩
  have h₀ : a (c (0,u.1)) = u.2 := ha₀
  rw [← h₀]
  exact ha.continuousAt.tendsto.comp ht.tendsto

/-- Joint local uniqueness implies local uniqueness in the state without
a norm restriction on a competing positive scalar profile. -/
theorem cirMarkedFixedState_unique (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M)
    (hr : IsCIRQuadraticRadius M K N r d δ)
    (hm : ∀ x, AnalyticAt ℝ m (0,x)) (hm₀ : ∀ x, m (0,x) = 0)
    (u : E → U) (hu : u 0 ∈ ball (0 : U) r)
    (he : IsCIRPerturbedSystem p k L B (f+g (0,u 0)) (h 0) (m (0,(u 0).1)) (u 0))
    (hi : ∀ᶠ v in 𝓝 ((0 : E),u 0),
      IsCIRPerturbedSystem p k L B (f+g v) (h v.1) (m (v.1,v.2.1)) v.2 → v.2 = u v.1) :
    ∀ᶠ v in 𝓝 ((0 : E),(u 0).1), IsCIRMarkedFixedState D p k L B f h g m v.1 v.2 →
      v.2 = (u v.1).1 := by
  obtain ⟨a,ht,hv⟩ := exists_pair_selector D p k L B f h g m hp hk hr hm hm₀ (u 0) hu he
  have hb : Tendsto (fun v : E × X => (v.1,v.2,a v)) (𝓝 (0,(u 0).1)) (𝓝 (0,u 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds ht)
  filter_upwards [hv,hb.eventually hi] with v ha h'
  rintro ⟨w,hw,hx⟩
  have eq := IsCIRPositiveMarkedPair.unique D p k hw ha
  subst w
  exact congrArg Prod.fst (h' (IsCIRPositiveMarkedPair.system D p k L B ha hx))

end DufetelleMath.MathematicalFinance.BanachLSV
