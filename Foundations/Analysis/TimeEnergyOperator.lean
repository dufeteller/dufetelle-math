/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp
import Foundations.Analysis.LpOperatorFamily
import Foundations.Analysis.LinearContinuation
import Mathlib.Topology.ContinuousMap.Compact

/-! Time-dependent linear forms acting on a common zero-trace Bochner graph. -/

open MeasureTheory Set
open scoped NNReal

namespace DufetelleMath.Analysis

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The fixed-form operator on the zero-trace graph is the sum of the time
derivative and the pointwise Bochner lift of the spatial form. -/
noncomputable def timeEnergyOperator (J : H →L[ℝ] V) (a : ℝ) (A : H →L[ℝ] V) :
    zeroTraceTimeGraph (μ := μ) J a →L[ℝ] Lp V 2 μ :=
  ((A.compLpL 2 μ).comp (ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp V 2 μ)) +
    ContinuousLinearMap.snd ℝ _ _).comp (zeroTraceTimeGraph (μ := μ) J a).subtypeL

/-- A bounded continuous path of spatial forms acts by pointwise evaluation
on the value field and adds the derivative coordinate. -/
noncomputable def timeEnergyOperatorPath (J : H →L[ℝ] V) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V)) :
    zeroTraceTimeGraph (μ := μ) J a →L[ℝ] Lp V 2 μ :=
  let M : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  (M.comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.snd ℝ _ _).comp
    (zeroTraceTimeGraph (μ := μ) J a).subtypeL

/-- The derivative coordinate has norm at most one on the zero-trace
graph. The spatial form contributes at most its uniform operator norm. -/
theorem norm_timeEnergyOperatorPath_le (J : H →L[ℝ] V) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V)) :
    ‖timeEnergyOperatorPath (μ := μ) J a A‖ ≤ 1 + ‖A‖ := by
  let M : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  have hM : ‖M‖ ≤ ‖A‖ := by
    dsimp only [M, lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  refine (timeEnergyOperatorPath J a A).opNorm_le_bound (by positivity) fun u => ?_
  have h₁ : ‖u.val.1‖ ≤ ‖u‖ := le_max_left ‖u.val.1‖ ‖u.val.2‖
  have h₂ : ‖u.val.2‖ ≤ ‖u‖ := le_max_right ‖u.val.1‖ ‖u.val.2‖
  change ‖M u.val.1 + u.val.2‖ ≤ (1 + ‖A‖) * ‖u‖
  calc
    _ ≤ ‖M u.val.1‖ + ‖u.val.2‖ := norm_add_le _ _
    _ ≤ ‖M‖ * ‖u.val.1‖ + ‖u‖ := add_le_add (M.le_opNorm _) h₂
    _ ≤ ‖A‖ * ‖u‖ + ‖u‖ := add_le_add (mul_le_mul hM h₁ (norm_nonneg _) (norm_nonneg A)) le_rfl
    _ = _ := by ring

/-- The uniform norm of a difference of spatial form paths bounds the
operator norm difference of the corresponding time-energy operators. -/
theorem norm_timeEnergyOperatorPath_sub_le (J : H →L[ℝ] V) (a : ℝ)
    (A B : BoundedContinuousFunction ℝ (H →L[ℝ] V)) :
    ‖timeEnergyOperatorPath (μ := μ) J a A - timeEnergyOperatorPath (μ := μ) J a B‖ ≤ ‖A - B‖ := by
  let I := (zeroTraceTimeGraph (μ := μ) J a).subtypeL
  let P := ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp V 2 μ)
  let MA : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  let MB : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily B B.continuous.aestronglyMeasurable ‖B‖₊
    (ae_of_all _ B.norm_coe_le_norm)
  have normP : ‖P.comp I‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    change ‖g.val.1‖ ≤ 1 * ‖g‖
    rw [one_mul]
    exact le_max_left ‖g.val.1‖ ‖g.val.2‖
  have normDiff : ‖MA - MB‖ ≤ ‖A - B‖ :=
    norm_lpOperatorFamily_sub_le A B A.continuous.aestronglyMeasurable
      B.continuous.aestronglyMeasurable ‖A‖₊ ‖B‖₊ ‖A - B‖₊
      (ae_of_all _ A.norm_coe_le_norm) (ae_of_all _ B.norm_coe_le_norm)
      (ae_of_all _ (fun t => (A - B).norm_coe_le_norm t))
  have eq : timeEnergyOperatorPath (μ := μ) J a A - timeEnergyOperatorPath (μ := μ) J a B =
      (MA - MB).comp (P.comp I) := by
    ext1 g
    change (MA (P (I g)) + (I g).2) - (MB (P (I g)) + (I g).2) = MA (P (I g)) - MB (P (I g))
    abel
  rw [eq]
  calc
    _ ≤ ‖MA - MB‖ * ‖P.comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖MA - MB‖ * 1 := mul_le_mul_of_nonneg_left normP (norm_nonneg _)
    _ ≤ _ := by rwa [mul_one]

/-- Dependence of the spatial paths in the uniform norm transfers to the
common time-energy operators via a nonexpansive map. -/
theorem lipschitz_timeEnergyOperatorPath (J : H →L[ℝ] V) (a : ℝ) :
    LipschitzWith 1 (timeEnergyOperatorPath (μ := μ) J a) :=
  LipschitzWith.of_dist_le_mul (fun A B => by
    have bound : ‖A - B‖ ≤ dist A B := (BoundedContinuousFunction.norm_le dist_nonneg).2 (fun t => by
      change ‖A t - B t‖ ≤ dist A B
      exact (dist_eq_norm _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist t))
    rw [NNReal.coe_one, one_mul, dist_eq_norm (timeEnergyOperatorPath (μ := μ) J a A)]
    exact (norm_timeEnergyOperatorPath_sub_le (μ := μ) J a A B).trans bound)

/-- The time-energy operator is continuous in the uniform norm of the
spatial form path. -/
theorem continuous_timeEnergyOperatorPath (J : H →L[ℝ] V) (a : ℝ) :
    Continuous (timeEnergyOperatorPath (μ := μ) J a) :=
  (lipschitz_timeEnergyOperatorPath (μ := μ) J a).continuous

/-- The time-dependent construction specializes to the fixed-form operator
for a constant spatial form. -/
theorem timeEnergyOperatorPath_const (J : H →L[ℝ] V) (a : ℝ) (A : H →L[ℝ] V) :
    timeEnergyOperatorPath (μ := μ) J a (BoundedContinuousFunction.const ℝ A) = timeEnergyOperator J a A := by
  let G := Lp H 2 μ
  let W := Lp V 2 μ
  let B := BoundedContinuousFunction.const ℝ A
  have hB : ‖A‖ ≤ ‖B‖₊ := B.norm_coe_le_norm 0
  let Q := ContinuousLinearMap.snd ℝ G W
  let P := ContinuousLinearMap.fst ℝ G W
  let I := (zeroTraceTimeGraph (μ := μ) J a).subtypeL
  change ((lpOperatorFamily (p := 2) (μ := μ) (fun _ => A) aestronglyMeasurable_const ‖B‖₊
      (ae_of_all _ fun _ => hB)).comp P + Q).comp I = ((A.compLpL 2 μ).comp P + Q).comp I
  rw [lpOperatorFamily_const A ‖B‖₊ hB]

/-- The continuous retraction onto a nonempty closed time interval. -/
def clampTimeInterval {T : ℝ} (hT : 0 ≤ T) : C(ℝ, ↥(Icc 0 T)) := by
  let clamp (t : ℝ) := max 0 (min t T)
  have continuousClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have inside (t : ℝ) : clamp t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  exact ⟨fun t => ⟨clamp t,inside t⟩, continuousClamp.subtype_mk _⟩

@[simp]
theorem clampTimeInterval_apply_of_mem {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    clampTimeInterval hT t = ⟨t, ht⟩ := by
  apply Subtype.ext
  change max 0 (min t T) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- Clamping extends a jointly continuous family on a compact time interval
to bounded continuous operator paths on the real line. -/
noncomputable def compactTimeOperatorPath {P : Type*} [TopologicalSpace P] {T : ℝ}
    (hT : 0 ≤ T) (A : C(P × ↥(Icc 0 T), H →L[ℝ] V)) (p : P) :
    BoundedContinuousFunction ℝ (H →L[ℝ] V) :=
  ((ContinuousMap.linearIsometryBoundedOfCompact (↥(Icc 0 T)) (H →L[ℝ] V) ℝ) (A.curry p)).compContinuous
    (clampTimeInterval hT)

/-- Joint continuity gives continuous dependence in the uniform norm of the
extended time paths. -/
theorem continuous_compactTimeOperatorPath {P : Type*} [TopologicalSpace P] {T : ℝ}
    (hT : 0 ≤ T) (A : C(P × ↥(Icc 0 T), H →L[ℝ] V)) : Continuous (compactTimeOperatorPath hT A) :=
  (BoundedContinuousFunction.compContinuousCLM (H →L[ℝ] V) ℝ (clampTimeInterval hT)).continuous.comp
    ((ContinuousMap.linearIsometryBoundedOfCompact (↥(Icc 0 T)) (H →L[ℝ] V) ℝ).continuous.comp A.curry.continuous)

@[simp]
theorem compactTimeOperatorPath_apply {P : Type*} [TopologicalSpace P] {T : ℝ}
    (hT : 0 ≤ T) (A : C(P × ↥(Icc 0 T), H →L[ℝ] V)) (p : P) (t : ℝ) :
    compactTimeOperatorPath hT A p t = A (p, clampTimeInterval hT t) := rfl

/-- The time-dependent energy operator is represented by applying the
spatial form to the value coordinate and adding the derivative coordinate. -/
theorem timeEnergyOperatorPath_coe (J : H →L[ℝ] V) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V)) (u : zeroTraceTimeGraph (μ := μ) J a) :
    timeEnergyOperatorPath J a A u =ᵐ[μ] fun t => A t (u.val.1 t) + u.val.2 t := by
  let M : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  change ((M u.val.1 + u.val.2 : Lp V 2 μ) : ℝ → V) =ᵐ[μ] _
  have e : M u.val.1 =ᵐ[μ] fun t => A t (u.val.1 t) := lpOperatorFamily_coe _ _ _ _ _
  exact (Lp.coeFn_add _ _).trans (e.add (Filter.EventuallyEq.rfl))

set_option maxHeartbeats 900000 in
/-- An energy estimate for the spatial value field alone gives a lower
bound on the full graph, since the equation gives its time derivative. -/
theorem norm_timeEnergyGraph_le_of_value_bound (J : H →L[ℝ] V) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V)) (u : zeroTraceTimeGraph (μ := μ) J a) {C : ℝ}
    (hu : ‖u.val.1‖ ≤ C * ‖timeEnergyOperatorPath J a A u‖) :
    ‖u‖ ≤ max C (1 + ‖A‖ * C) * ‖timeEnergyOperatorPath J a A u‖ := by
  let M : Lp H 2 μ →L[ℝ] Lp V 2 μ := lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  let F := timeEnergyOperatorPath J a A u
  have hM : ‖M‖ ≤ ‖A‖ := by
    dsimp only [M, lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  have hMu : ‖M u.val.1‖ ≤ ‖A‖ * ‖u.val.1‖ :=
    (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hderivative : u.val.2 = F - M u.val.1 := by
    change u.val.2 = M u.val.1 + u.val.2 - M u.val.1
    abel
  have hout : ‖u.val.2‖ ≤ (1 + ‖A‖ * C) * ‖F‖ := by
    rw [hderivative]
    calc
      _ ≤ ‖F‖ + ‖M u.val.1‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + ‖A‖ * ‖u.val.1‖ := add_le_add_right hMu _
      _ ≤ ‖F‖ + ‖A‖ * (C * ‖F‖) := add_le_add_right (mul_le_mul_of_nonneg_left hu (norm_nonneg A)) _
      _ = _ := by rw [add_mul, one_mul, mul_assoc]
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ max C (1 + ‖A‖ * C) * ‖F‖
  exact max_le
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hout.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- The method of continuity on a preconnected parameter space, with the
constant form as the initial point of the path. -/
theorem timeEnergyOperatorPath_isInvertible_of_uniform_bound {P : Type*}
    [TopologicalSpace P] [PreconnectedSpace P] [CompleteSpace H] [CompleteSpace V]
    (J : H →L[ℝ] V) (a : ℝ) (A : P → BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (hA : Continuous A) (C : ℝ≥0)
    (hbound : ∀ p u, ‖u‖ ≤ (C : ℝ) * ‖timeEnergyOperatorPath (μ := μ) J a (A p) u‖)
    {p₀ : P} (A₀ : H →L[ℝ] V) (hstart : A p₀ = BoundedContinuousFunction.const ℝ A₀)
    (h₀ : (timeEnergyOperator (μ := μ) J a A₀).IsInvertible) (p : P) :
    (timeEnergyOperatorPath (μ := μ) J a (A p)).IsInvertible := by
  let _ : CompleteSpace (zeroTraceTimeGraph (μ := μ) J a) := completeSpace_zeroTraceTimeGraph J a
  let B := timeEnergyOperatorPath (μ := μ) J a ∘ A
  have cB : Continuous B := (continuous_timeEnergyOperatorPath (μ := μ) J a).comp hA
  have hB : (B p₀).IsInvertible := by
    change (timeEnergyOperatorPath (μ := μ) J a (A p₀)).IsInvertible
    rw [hstart, timeEnergyOperatorPath_const]
    exact h₀
  exact isInvertible_of_uniform_bound B cB C hbound hB p

/-- A projected parabolic operator uses only the projected input whenever
the spatial forms and the time-derivative coordinate have that property. -/
theorem timeEnergyOperatorPath_comp_graphProjection [CompleteSpace V]
    (J : H →L[ℝ] V) (a : ℝ) (A : BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (P : H →L[ℝ] H) (Q : V →L[ℝ] V) (hJ : J.comp P = Q.comp J)
    (hQ : ∀ w, Q (Q w) = Q w) (hA : ∀ t u, Q (A t (P u)) = Q (A t u)) :
    (Q.compLpL 2 μ).comp (timeEnergyOperatorPath J a A) =
      ((Q.compLpL 2 μ).comp (timeEnergyOperatorPath J a A)).comp
        (zeroTraceTimeGraphMap J J a P Q hJ) := by
  apply ContinuousLinearMap.ext
  intro u
  let R := zeroTraceTimeGraphMap (μ := μ) J J a P Q hJ
  let B := timeEnergyOperatorPath (μ := μ) J a A
  let q := Q.compLpL 2 μ
  change q (B u) = q (B (R u))
  apply Lp.ext
  have pAE : (R u).val.1 =ᵐ[μ] fun t => P (u.val.1 t) := by
    change P.compLpL 2 μ u.val.1 =ᵐ[μ] _
    exact P.coeFn_compLpL _
  have qAE : (R u).val.2 =ᵐ[μ] fun t => Q (u.val.2 t) := by
    change Q.compLpL 2 μ u.val.2 =ᵐ[μ] _
    exact Q.coeFn_compLpL _
  filter_upwards [Q.coeFn_compLpL (B u), Q.coeFn_compLpL (B (R u)),
    timeEnergyOperatorPath_coe J a A u, timeEnergyOperatorPath_coe J a A (R u), pAE, qAE] with t hl hr hbl hbr hp hq
  change (Q.compLpL 2 μ (B u)) t = (Q.compLpL 2 μ (B (R u))) t
  rw [hl, hr, hbl, hbr, hp, hq, map_add, map_add, hA, hQ]

section GraphMap

variable {K F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace V] [CompleteSpace F]

/-- A map of zero-trace graphs intertwines the parabolic operators whenever
the spatial forms intertwine almost everywhere in time. -/
theorem timeEnergyOperatorPath_comp_graphMap
    (J : H →L[ℝ] V) (J' : K →L[ℝ] F) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (B : BoundedContinuousFunction ℝ (K →L[ℝ] F))
    (P : H →L[ℝ] K) (Q : V →L[ℝ] F) (hJ : J'.comp P = Q.comp J)
    (hA : ∀ᵐ t ∂μ, ∀ u, Q (A t u) = B t (P u)) :
    (Q.compLpL 2 μ).comp (timeEnergyOperatorPath (μ := μ) J a A) =
      (timeEnergyOperatorPath (μ := μ) J' a B).comp (zeroTraceTimeGraphMap J J' a P Q hJ) := by
  apply ContinuousLinearMap.ext
  intro u
  let R := zeroTraceTimeGraphMap (μ := μ) J J' a P Q hJ u
  let Au := timeEnergyOperatorPath J a A u
  let BR := timeEnergyOperatorPath J' a B R
  change Q.compLpL 2 μ Au = BR
  apply Lp.ext
  have hp : R.val.1 =ᵐ[μ] fun t => P (u.val.1 t) := P.coeFn_compLpL _
  have hq : R.val.2 =ᵐ[μ] fun t => Q (u.val.2 t) := Q.coeFn_compLpL _
  filter_upwards [Q.coeFn_compLpL Au, timeEnergyOperatorPath_coe J a A u,
    timeEnergyOperatorPath_coe J' a B R, hp, hq, hA] with t hl hAu hBR hP hQ h
  change (Q.compLpL 2 μ Au) t = BR t
  rw [hl, hAu, hBR, hP, hQ, map_add, h]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Passing spatial forms through a map of zero-trace time graphs carries
their spatial commutator bound to Bochner norms. The time-derivative terms
cancel, and the bound can use a weaker spatial norm of the value. -/
theorem norm_timeEnergyOperatorPath_commutator_le
    (J : H →L[ℝ] V) (J' : K →L[ℝ] F) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (B : BoundedContinuousFunction ℝ (K →L[ℝ] F))
    (P : H →L[ℝ] K) (Q : V →L[ℝ] F) (hJ : J'.comp P = Q.comp J)
    (S : H →L[ℝ] Z) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ᵐ t ∂μ, ∀ u, ‖B t (P u) - Q (A t u)‖ ≤ C * ‖S u‖)
    (u : zeroTraceTimeGraph (μ := μ) J a) :
    ‖timeEnergyOperatorPath J' a B (zeroTraceTimeGraphMap J J' a P Q hJ u) -
      Q.compLpL 2 μ (timeEnergyOperatorPath J a A u)‖ ≤ C * ‖S.compLpL 2 μ u.val.1‖ := by
  let R := zeroTraceTimeGraphMap (μ := μ) J J' a P Q hJ u
  let Au := timeEnergyOperatorPath J a A u
  let BR := timeEnergyOperatorPath J' a B R
  let Qu := Q.compLpL 2 μ Au
  let Su := S.compLpL 2 μ u.val.1
  have hp : R.val.1 =ᵐ[μ] fun t => P (u.val.1 t) := P.coeFn_compLpL _
  have hq : R.val.2 =ᵐ[μ] fun t => Q (u.val.2 t) := Q.coeFn_compLpL _
  have e : ∀ᵐ t ∂μ, ‖(BR - Qu) t‖ ≤ ‖(C • Su) t‖ := by
    filter_upwards [Q.coeFn_compLpL Au, timeEnergyOperatorPath_coe J a A u,
      timeEnergyOperatorPath_coe J' a B R, hp, hq, hA, Lp.coeFn_sub BR Qu, Lp.coeFn_smul C Su,
      S.coeFn_compLpL u.val.1] with t hl hAu hBR hP hQ h hsub hsmul hS
    change Qu t = Q (Au t) at hl
    change Su t = S (u.val.1 t) at hS
    rw [hsub, hsmul, Pi.sub_apply, Pi.smul_apply, hl, hAu, hBR, hP, hQ, map_add,
      add_sub_add_right_eq_sub, hS, norm_smul, Real.norm_of_nonneg hC]
    exact h _
  calc
    ‖BR - Qu‖ ≤ ‖C • Su‖ := Lp.norm_le_norm_of_ae_le e
    _ = C * ‖Su‖ := by rw [norm_smul, Real.norm_of_nonneg hC]

end GraphMap

end DufetelleMath.Analysis
