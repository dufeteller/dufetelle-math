/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionOperator
import Foundations.Analysis.OperatorContinuation

/-! Gårding estimates expressed on the Bochner space. The coefficients
need only act on square-integrable states. Operator-norm measurability
of a path of spatial forms is unnecessary. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "X" => (Lp V 2 τ)
local notation "Z" => (Lp Y 2 τ)

noncomputable def timeSpatialEvolution (J : V →L[ℝ] Y) (B : X →L[ℝ] Z) :
    zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] Z :=
  let D := ContinuousLinearMap.snd ℝ X Z
  let U := ContinuousLinearMap.fst ℝ X Z
  (D+B.comp U).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL

theorem timeSpatialEvolution_apply (J : V →L[ℝ] Y) (B : X →L[ℝ] Z)
    (u : zeroTraceTimeGraph (μ := τ) J 0) :
    timeSpatialEvolution J B u = u.val.2 + B u.val.1 := rfl

/-- The diagonal inequality is required almost everywhere for each
input. Its exceptional set may depend on that input. -/
structure HasTimeSpatialGarding (J : V →L[ℝ] Y) (B : X →L[ℝ] Z) (κ k C : ℝ) : Prop where
  bound : ∀ u : X, ‖B u‖ ≤ C*‖u‖
  diagonal : ∀ u : X, ∀ᵐ t ∂τ, κ*‖u t‖^2 ≤ B u t (u t) + k/2*J (u t) (u t)

variable {J : V →L[ℝ] V →L[ℝ] ℝ} {B B' : Lp V 2 (volume.restrict (Ioc 0 T)) →L[ℝ] Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T))} {κ k C : ℝ}

private theorem convex_diagonal {x a b c s : ℝ} (ha : x ≤ a+c) (hb : x ≤ b+c)
    (hs : 0 ≤ s) (ht : 0 ≤ 1-s) : x ≤ (1-s)*a+s*b+c := by
  linarith only [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hb hs]

theorem HasTimeSpatialGarding.convex
    (h : HasTimeSpatialGarding J B κ k C) (h' : HasTimeSpatialGarding J B' κ k C)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    HasTimeSpatialGarding J ((1-s) • B + s • B') κ k C := by
  have ha := sub_nonneg.mpr hs.2
  have hb := hs.1
  constructor
  · intro u
    change ‖(1-s) • B u + s • B' u‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h.bound u) ha)
      (mul_le_mul_of_nonneg_left (h'.bound u) hb)).trans_eq (by ring)
  · intro u
    filter_upwards [h.diagonal u,h'.diagonal u,Lp.coeFn_add ((1-s) • B u) (s • B' u),
      Lp.coeFn_smul (1-s) (B u),Lp.coeFn_smul s (B' u)] with t ht ht' hadd hu hv
    change _ ≤ ((1-s) • B u + s • B' u) t (u t) + _
    rw [hadd, Pi.add_apply, hu, hv, Pi.smul_apply, Pi.smul_apply,
      add_apply, smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul]
    exact convex_diagonal ht ht' hb ha

theorem HasTimeSpatialGarding.graph_bound
    (h : HasTimeSpatialGarding J B κ k C)
    (hSymm : ∀ x y, J x y = J y x) (hPos : ∀ x, 0 ≤ J x x)
    (hκ : 0 < κ) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (U : zeroTraceTimeGraph (μ := τ) J 0) :
    ‖U‖ ≤ max (Real.exp (k*T)/κ) (1+C*Real.exp (k*T)/κ)*‖timeSpatialEvolution J B U‖ := by
  let F := timeSpatialEvolution J B U
  let c := Real.exp (k*T)/κ
  have he : F = U.val.2+B U.val.1 := rfl
  have hsource : ∀ᵐ t ∂τ, κ*‖U.val.1 t‖^2 ≤ F t (U.val.1 t) -
      U.val.2 t (U.val.1 t) + k/2 * J (U.val.1 t) (U.val.1 t) := by
    filter_upwards [h.diagonal U.val.1,Lp.coeFn_add U.val.2 (B U.val.1)] with t ht ha
    rw [he,ha,Pi.add_apply,add_apply,add_sub_cancel_left]
    exact ht
  have hu : ‖U.val.1‖ ≤ c*‖F‖ :=
    norm_zeroTraceTimeGraph_value_le_of_coercive_pairing J hk hκ hSymm hPos U F hsource
  have hd : ‖U.val.2‖ ≤ (1+C*Real.exp (k*T)/κ)*‖F‖ := by
    calc
      _ = ‖F - B U.val.1‖ := by rw [he, add_sub_cancel_right]
      _ ≤ ‖F‖+‖B U.val.1‖ := norm_sub_le _ _
      _ ≤ ‖F‖+C*(c*‖F‖) :=
        add_le_add le_rfl ((h.bound U.val.1).trans (mul_le_mul_of_nonneg_left hu hC))
      _ = _ := by dsimp [c]; ring
  change max ‖U.val.1‖ ‖U.val.2‖ ≤ _ * ‖F‖
  exact max_le (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end DufetelleMath.Analysis
