/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveMarkedPair
import DufetelleMath.MathematicalFinance.CIRQuadraticPerturbationBranch

/-! Selection of the positive quotient on the analytic branch of the augmented system. -/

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

/-- The state equation with auxiliary positive profiles, with no restriction
on their norms in the definition of a solution. -/
def IsCIRMarkedFixedState (e : E) (x : X) : Prop :=
  ∃ v : A × A, IsCIRPositiveMarkedPair D p k (h e) (m (e,x)) x v ∧
    x = f + g (e,x,v) + L (v - cirPriceVariation (p x - k x)) + B v x

variable [CompleteSpace Y] {M K N r d δ : ℝ}

omit [CompleteSpace Y] in
theorem cir_markedMoment_half (hk : ‖k‖ ≤ M)
    (hr : IsCIRQuadraticRadius M K N r d δ) {x : X} (hx : ‖x‖ ≤ r) : ‖k x‖ ≤ 1/2 :=
  (k.le_opNorm x).trans ((mul_le_mul hk hx (norm_nonneg _) ((norm_nonneg k).trans hk)).trans hr.moments)

theorem cirPerturbedSystem_positive_near_zero (hk : ‖k‖ ≤ M)
    (hr : IsCIRQuadraticRadius M K N r d δ)
    (hm : ∀ x, AnalyticAt ℝ m (0,x)) (hm₀ : ∀ x, m (0,x) = 0)
    (u : E → U) (ha : AnalyticAt ℝ u 0)
    (he : ∀ᶠ e in 𝓝 (0 : E), u e ∈ ball (0 : U) r ∧
      IsCIRPerturbedSystem p k L B (f+g (e,u e)) (h e) (m (e,(u e).1)) (u e)) :
    ∀ᶠ e in 𝓝 (0 : E), u e ∈ ball (0 : U) r ∧
      (∀ t, 0 < 1 + ev t (k (u e).1 + m (e,(u e).1))) ∧
      IsCIRPositiveMarkedPair D p k (h e) (m (e,(u e).1)) (u e).1 (u e).2 ∧
      IsCIRMarkedFixedState D p k L B f h g m e (u e).1 := by
  have hx : ‖(u 0).1‖ ≤ r := (norm_fst_le _).trans (mem_ball_zero_iff.mp he.self_of_nhds.1).le
  have hc : ContinuousAt (fun e => k (u e).1 + m (e,(u e).1)) 0 :=
    (k.continuous.continuousAt.comp ha.continuousAt.fst).add
      ((hm (u 0).1).continuousAt.comp (f := fun e => (e,(u e).1))
        (continuousAt_id.prodMk_nhds ha.continuousAt.fst))
  have hs : ∀ᶠ e in 𝓝 (0 : E), ‖k (u e).1 + m (e,(u e).1)‖ < 1 :=
    hc.norm.eventually (gt_mem_nhds (by
      change ‖k (u 0).1 + m (0,(u 0).1)‖ < 1
      rw [hm₀,add_zero]
      exact (cir_markedMoment_half D k hk hr hx).trans_lt (by norm_num)))
  filter_upwards [he,hs] with e h' hv
  have hn := (mem_ball_zero_iff.mp h'.1).trans_le hr.half
  have hb : ‖(u e).2‖ < 1 := (norm_snd_le _).trans_lt (hn.trans (by norm_num))
  have hp := IsCIRPerturbedSystem.positiveMarkedPair D p k L B h'.2 hv
    ((norm_fst_le _).trans_lt hb) ((norm_snd_le _).trans_lt hb)
  have hd (t : Ω) : 0 < 1 + ev t (k (u e).1 + m (e,(u e).1)) := by
    have hh := (norm_algHom_apply_le (ev t) (k (u e).1 + m (e,(u e).1))).trans_lt hv
    linarith only [(abs_lt.mp hh).1]
  exact ⟨h'.1,hd,hp,(u e).2,hp,h'.2.1⟩

end DufetelleMath.MathematicalFinance.BanachLSV
