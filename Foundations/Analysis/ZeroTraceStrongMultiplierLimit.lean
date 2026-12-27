/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.StrongTransposeLimit
import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Foundations.Analysis.BochnerBilinearMixed

/-! Factorization of a varying multiplier in the zero-trace evolution equation. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y H D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The factorization of a difference of two spatial forms lifts to Bochner space. -/
theorem lpTopOperatorFamily_sub_of_multiplier {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A B : Lp (X →L[ℝ] Y) ⊤ μ)
    (Q : H →L[ℝ] Y) (P : X →L[ℝ] H) (M : D →L[ℝ] H →L[ℝ] H) (a : Lp D ⊤ μ)
    (h : ∀ᵐ t ∂μ, ∀ x, A t x - B t x = Q (M (a t) (P x))) :
    lpTopOperatorFamily μ 2 A - lpTopOperatorFamily μ 2 B =
      (Q.compLpL 2 μ).comp ((bochnerBilinearMixed M a).comp (P.compLpL 2 μ)) := by
  ext u : 1
  let v : Lp H 2 μ := P.compLpL 2 μ u
  let w : Lp H 2 μ := bochnerBilinearMixed M a v
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_sub (lpTopOperatorFamily μ 2 A u) (lpTopOperatorFamily μ 2 B u),
    lpTopOperatorFamily_ae A u,lpTopOperatorFamily_ae B u,Q.coeFn_compLpL w,
    bochnerBilinearMixed_ae M a v,P.coeFn_compLpL u] with t ht hs ha hb hq hm hp
  change (lpTopOperatorFamily μ 2 A u - lpTopOperatorFamily μ 2 B u) t = Q.compLpL 2 μ w t
  change w t = M (a t) (v t) at hm
  change v t = P (u t) at hp
  rw [hs, Pi.sub_apply, ha, hb, hq, hm, hp, ht]

variable {T : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U" => Lp X 2 τ
local notation "W" => Lp (X →L[ℝ] ℝ) 2 τ
local notation "S" => Lp (X →L[ℝ] (X →L[ℝ] ℝ)) ⊤ τ

/-- Add a bounded multiplier directly to a fixed zero-trace evolution. Its action
on time-space functions is enough, even in the absence of an operator-valued path. -/
noncomputable def zeroTraceEvolutionWithMultiplier (J : X →L[ℝ] (X →L[ℝ] ℝ)) (B : S)
    (Q : H →L[ℝ] (X →L[ℝ] ℝ)) (P : X →L[ℝ] H) (M : Lp H 2 τ →L[ℝ] Lp H 2 τ) :
    zeroTraceTimeGraph (μ := τ) J 0 →L[ℝ] W :=
  let π := (ContinuousLinearMap.fst ℝ U W).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL
  zeroTraceEvolutionOfClass J B + (Q.compLpL 2 τ).comp (M.comp ((P.compLpL 2 τ).comp π))

/-- Strong convergence on the pivot and its transpose passes to both graph operators. -/
theorem hasStrongTransposeLimit_zeroTraceEvolutionOfClass
    (J : X →L[ℝ] (X →L[ℝ] ℝ)) (A : ℕ → S) (B : S)
    (Q : H →L[ℝ] (X →L[ℝ] ℝ)) (P : X →L[ℝ] H) (M : D →L[ℝ] H →L[ℝ] H)
    (a : ℕ → Lp D ⊤ τ) (L : Lp H 2 τ →L[ℝ] Lp H 2 τ)
    (h : ∀ i, ∀ᵐ t ∂τ, ∀ x, A i t x - B t x = Q (M (a i t) (P x)))
    (hl : HasStrongTransposeLimit (fun i => bochnerBilinearMixed M (a i)) L) :
    HasStrongTransposeLimit (fun i => zeroTraceEvolutionOfClass J (A i))
      (zeroTraceEvolutionWithMultiplier J B Q P L) := by
  let π := (ContinuousLinearMap.fst ℝ U W).comp (zeroTraceTimeGraph (μ := τ) J 0).subtypeL
  have he (i : ℕ) : zeroTraceEvolutionOfClass J (A i) =
      zeroTraceEvolutionWithMultiplier J B Q P (bochnerBilinearMixed M (a i)) := by
    have e := lpTopOperatorFamily_sub_of_multiplier (A i) B Q P M (a i) (h i)
    ext g : 1
    change g.val.2 + lpTopOperatorFamily τ 2 (A i) g.val.1 =
      g.val.2 + lpTopOperatorFamily τ 2 B g.val.1 +
        Q.compLpL 2 τ (bochnerBilinearMixed M (a i) (P.compLpL 2 τ g.val.1))
    rw [add_assoc]
    exact congrArg (g.val.2 + ·) (sub_eq_iff_eq_add'.mp (DFunLike.congr_fun e g.val.1))
  rw [funext he]
  exact (HasStrongTransposeLimit.const (zeroTraceEvolutionOfClass J B)).add
    ((hl.precomp ((P.compLpL 2 τ).comp π)).postcomp (Q.compLpL 2 τ))

end DufetelleMath.Analysis
