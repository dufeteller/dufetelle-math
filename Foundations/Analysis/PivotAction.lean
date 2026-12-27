/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DensePivotWeakEvolution
import Foundations.Analysis.ZeroTraceStrongMultiplierLimit

/-! Evolution with a bounded action on Bochner functions.

The spatial coefficients may fail to define a strongly measurable
operator-valued path. Only their action on each energy state is used.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "G[" S "]" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0 : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)

/-- The Gårding inequality is imposed on every energy state. Its
exceptional set in time may depend on the state. -/
def IsPivotActionGarding (S : V →L[ℝ] H) (L : B) (κ k : ℝ) : Prop :=
  ∀ u : U, ∀ᵐ t ∂τ, κ * ‖u t‖^2 ≤ L u t (u t) + k/2 * ‖S (u t)‖^2

/-- The sum of the dual derivative and a bounded spatial action. -/
noncomputable def pivotActionEvolution (S : V →L[ℝ] H) (L : B) : G[S] →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ U F).comp (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0).subtypeL +
    L.comp ((ContinuousLinearMap.fst ℝ U F).comp
      (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0).subtypeL)

theorem pivotActionEvolution_of_class (S : V →L[ℝ] H) (a : A) :
    pivotActionEvolution S (lpTopOperatorFamily τ 2 a) =
      zeroTraceEvolutionOfClass (hilbertPivotMass S) a := rfl

theorem isPivotActionGarding_of_class (S : V →L[ℝ] H) (a : A) {κ k : ℝ}
    (ha : ∀ᵐ t ∂τ, ∀ u : V, κ * ‖u‖^2 ≤ a t u u + k/2 * ‖S u‖^2) :
    IsPivotActionGarding S (lpTopOperatorFamily τ 2 a) κ k := by
  intro u
  filter_upwards [ha, lpTopOperatorFamily_ae a u] with t ht he
  rw [he]
  exact ht (u t)

/-- Uniform control of the full graph by the image, also for actions
defined by separately measurable space-time multipliers. -/
theorem norm_pivotActionEvolution_graph_le (S : V →L[ℝ] H) (L : B)
    {κ k M : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (hG : IsPivotActionGarding S L κ k)
    (hM : ‖L‖ ≤ M) (g : G[S]) :
    let c := Real.exp (k*T)/κ
    ‖g‖ ≤ max c (1 + M*c) * ‖pivotActionEvolution S L g‖ := by
  intro c
  let J := hilbertPivotMass S
  let f := pivotActionEvolution S L g
  have hs : ∀ x y, J x y = J y x := by
    intro x y
    rw [hilbertPivotMass_apply,hilbertPivotMass_apply,real_inner_comm]
  have hp : ∀ x, 0 ≤ J x x := by
    intro x
    rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hv : ‖g.val.1‖ ≤ c * ‖f‖ := by
    refine norm_zeroTraceTimeGraph_value_le_of_coercive_pairing J hk hκ hs hp g f ?_
    have h : f = g.val.2 + L g.val.1 := rfl
    filter_upwards [hG g.val.1,Lp.coeFn_add g.val.2 (L g.val.1)] with t ht he
    rw [h,he,Pi.add_apply,add_apply,add_sub_cancel_left,
      hilbertPivotMass_apply,real_inner_self_eq_norm_sq]
    exact ht
  have hd : ‖g.val.2‖ ≤ (1+M*c) * ‖f‖ := by
    have hw : g.val.2 = f - L g.val.1 := (add_sub_cancel_right g.val.2 _).symm
    have hu := (L.le_opNorm g.val.1).trans (mul_le_mul hM hv (norm_nonneg _) ((norm_nonneg L).trans hM))
    calc
      _ = ‖f - L g.val.1‖ := congrArg norm hw
      _ ≤ ‖f‖ + ‖L g.val.1‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + M * (c * ‖f‖) := add_le_add le_rfl hu
      _ = _ := by ring
  change max ‖g.val.1‖ ‖g.val.2‖ ≤ max c (1+M*c) * ‖f‖
  rw [max_mul_of_nonneg _ _ (norm_nonneg f)]
  exact max_le_max hv hd

end DufetelleMath.Analysis
