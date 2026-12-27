/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentHigherPhysicalTimePath

/-! Explicit bounds on the spatial generator in higher graph norms. -/

open MeasureTheory Set LSV LSV.CommonMarginal

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1

local instance higherBudgetOperatorNorm (n m : ℕ) : NormedAddCommGroup (H n →L[ℝ] H m) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H n) (H m)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- Bound obtained by estimating each of the two physical currents and
then their two divergence terms. The entries bound the six coefficient
multiplications at order `s+2` in the order of the current definition. -/
def tangentHigherSpatialCoefficientBound (b : Fin 6 → ℝ) : ℝ :=
  b 0 * (1 + b 1 * b 2) + b 3 * (1 + b 1 * b 2 / 2) + b 4 / 2 + b 5

private theorem half_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A spatial operator norm bound in terms of any six bounds on the
coefficient multipliers. Fibre averaging, restriction and differentiation
into the next lower graph have norm at most one. -/
theorem norm_tangentHigherSpatialOperatorFromMultipliers_le (s : ℕ)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) (b : Fin 6 → ℝ)
    (hb : ∀ i, ‖M i‖ ≤ b i) :
    ‖tangentHigherSpatialOperatorFromMultipliers s M‖ ≤ tangentHigherSpatialCoefficientBound b := by
  let P := periodicHigherFibreProjection (s + 2)
  let p := b 1 * b 2
  let a := b 0 * (1 + p)
  let c := b 3 * (1 + p / 2)
  have bn (i : Fin 6) : 0 ≤ b i := (norm_nonneg (M i)).trans (hb i)
  have pn : 0 ≤ p := mul_nonneg (bn 1) (bn 2)
  have an : 0 ≤ a := mul_nonneg (bn 0) (add_nonneg zero_le_one pn)
  have cn : 0 ≤ c := mul_nonneg (bn 3) (add_nonneg zero_le_one (div_nonneg pn (by norm_num)))
  have hn : 0 ≤ tangentHigherSpatialCoefficientBound b :=
    add_nonneg (add_nonneg (add_nonneg an cn) (div_nonneg (bn 4) (by norm_num))) (bn 5)
  have mBound (i : Fin 6) (z : H (s + 2)) : ‖M i z‖ ≤ b i * ‖z‖ :=
    ((M i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
  have pBound (z : H (s + 2)) : ‖P z‖ ≤ ‖z‖ :=
    (P.le_opNorm z).trans ((mul_le_mul_of_nonneg_right (norm_periodicHigherFibreProjection_le_one (s + 2))
      (norm_nonneg z)).trans_eq (one_mul _))
  refine (tangentHigherSpatialOperatorFromMultipliers s M).opNorm_le_bound hn fun u => ?_
  let k := M 1 (P (M 2 u))
  let t := M 0 (u - k)
  let v := M 3 (u - (1 / 2 : ℝ) • k)
  have hk : ‖k‖ ≤ p * ‖u‖ := calc
    _ ≤ b 1 * ‖P (M 2 u)‖ := mBound 1 _
    _ ≤ b 1 * ‖M 2 u‖ := mul_le_mul_of_nonneg_left (pBound _) (bn 1)
    _ ≤ b 1 * (b 2 * ‖u‖) := mul_le_mul_of_nonneg_left (mBound 2 _) (bn 1)
    _ = _ := (mul_assoc _ _ _).symm
  have ht : ‖t‖ ≤ a * ‖u‖ := calc
    _ ≤ b 0 * (‖u‖ + ‖k‖) := (mBound 0 _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (bn 0))
    _ ≤ b 0 * (‖u‖ + p * ‖u‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hk) (bn 0)
    _ = _ := by dsimp only [a]; ring
  have hv : ‖v‖ ≤ c * ‖u‖ := calc
    _ ≤ b 3 * (‖u‖ + ‖(1 / 2 : ℝ) • k‖) := (mBound 3 _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (bn 3))
    _ ≤ b 3 * (‖u‖ + p * ‖u‖ / 2) := by
      rw [half_norm k]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hk (by norm_num))) (bn 3)
    _ = _ := by dsimp only [c]; ring
  let X := (tangentHigherCurrentsFromMultipliers s M u).1
  let Y := (tangentHigherCurrentsFromMultipliers s M u).2
  have hX : ‖X‖ ≤ (a + c) * ‖u‖ := calc
    _ ≤ ‖(1 / 2 : ℝ) • (periodicSobolevHnDx 1 1 (s + 1) t +
          periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1)) t)‖ + ‖periodicSobolevHnDy 1 1 (s + 1) v‖ := norm_add_le _ _
    _ ≤ (‖t‖ + ‖t‖) / 2 + ‖v‖ := by
      rw [half_norm (periodicSobolevHnDx 1 1 (s + 1) t +
        periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1)) t)]
      refine add_le_add (div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)) ?_
      · exact add_le_add (norm_periodicSobolevHnDx_apply_le 1 1 (s + 1) t)
          (norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ (s + 1)) t)
      · exact norm_periodicSobolevHnDy_apply_le 1 1 (s + 1) v
    _ ≤ _ := by rw [add_mul]; linarith only [ht,hv]
  have hY : ‖Y‖ ≤ (b 4 / 2 + b 5) * ‖u‖ := calc
    _ ≤ ‖(1 / 2 : ℝ) • periodicSobolevHnDy 1 1 (s + 1) (M 4 u)‖ +
      ‖periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1)) (M 5 u)‖ := norm_sub_le _ _
    _ ≤ (b 4 * ‖u‖) / 2 + b 5 * ‖u‖ := by
      rw [half_norm (periodicSobolevHnDy 1 1 (s + 1) (M 4 u))]
      exact add_le_add (div_le_div_of_nonneg_right
        ((norm_periodicSobolevHnDy_apply_le 1 1 (s + 1) (M 4 u)).trans (mBound 4 u)) (by norm_num))
        ((norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ (s + 1)) (M 5 u)).trans (mBound 5 u))
    _ = _ := by ring
  change ‖-(periodicSobolevHnDx 1 1 s X + periodicSobolevHnDy 1 1 s Y)‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖X‖ + ‖Y‖ := (norm_add_le _ _).trans
      (add_le_add (norm_periodicSobolevHnDx_apply_le 1 1 s X) (norm_periodicSobolevHnDy_apply_le 1 1 s Y))
    _ ≤ (a + c) * ‖u‖ + (b 4 / 2 + b 5) * ‖u‖ := add_le_add hX hY
    _ = _ := by dsimp only [tangentHigherSpatialCoefficientBound,a,c,p]; ring

/-- Physical `K_L` from independently provided bounds on the six
multipliers of the actual periodic strong generator. -/
theorem norm_tangentHigherPhysicalSpatialOperator_le (s : ℕ) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (b : Fin 6 → ℝ)
    (hb : ∀ i, ‖tangentHigherPhysicalMultipliers (s + 2) d hx hy i‖ ≤ b i) :
    ‖tangentHigherPhysicalSpatialOperator s d hx hy‖ ≤ tangentHigherSpatialCoefficientBound b :=
  norm_tangentHigherSpatialOperatorFromMultipliers_le s (tangentHigherPhysicalMultipliers (s + 2) d hx hy) b hb

private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev Cell := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
local instance compactCell : CompactSpace Cell :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
private abbrev Weight := BoundedContinuousFunction (ℝ × ℝ) ℝ
private abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

private theorem mixedPartial_zero_field (i j : ℕ) : mixedPartial (i,j) (0 : ℝ × ℝ → ℝ) = 0 := by
  have hx : repeatedPartialX i (0 : ℝ × ℝ → ℝ) = 0 := by
    ext ⟨x,y⟩
    rw [repeatedPartialX_eq_iteratedDeriv_slice i 0 contDiff_const x y]
    exact iteratedDeriv_const_zero
  have hy : repeatedPartialY j (0 : ℝ × ℝ → ℝ) = 0 := by
    ext ⟨x,y⟩
    rw [repeatedPartialY_eq_iteratedDeriv_slice j 0 contDiff_const x y]
    exact iteratedDeriv_const_zero
  change repeatedPartialX i (repeatedPartialY j 0) = 0
  rw [hy,hx]

set_option maxHeartbeats 1300000 in
/-- The order-`k` multiplication norm is bounded by the largest binomial
row sum times a uniform bound for all coefficient jets on the cell. -/
theorem norm_periodicUnitSobolevMultiplier_le_of_jet_bound (k : ℕ) (g : Smooth) (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ (α : PeriodicDerivativeIndex k) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val) g.val z.val‖ ≤ B) :
    ‖periodicUnitSobolevMultiplier k g‖ ≤ (2 : ℝ) ^ k * B := by
  let j (α : PeriodicDerivativeIndex k) : C(Cell, ℝ) :=
    ⟨fun z => mixedPartial (α.val.1.val,α.val.2.val) g.val z.val,
      (mixedPartial_smooth (α.val.1.val,α.val.2.val) g.val g.prop.1).continuous.comp continuous_subtype_val⟩
  let a (α : PeriodicDerivativeIndex k) : Weight := unitRectangleExtension (j α)
  have ej : ∀ α, (a α : ℝ × ℝ → ℝ) =ᵐ[μ] mixedPartial (α.val.1.val,α.val.2.val) g.val := by
    intro α
    have e : μ = rectangleMeasure 1 1 := by simp [μ,cellMeasure,rectangleMeasure]
    have supp : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by rw [e]; exact rectangleMeasure_ae_mem 1 1
    exact supp.mono fun z hz => unitRectangleExtension_apply _ z hz
  have aB : ‖a‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).mpr fun α => ?_
    change ‖unitRectangleExtension (j α)‖ ≤ B
    rw [norm_unitRectangleExtension]
    exact (ContinuousMap.norm_le (j α) hB).mpr (hjets α)
  have e0 : ∀ α : PeriodicDerivativeIndex k,
      ((0 : Weight) : ℝ × ℝ → ℝ) =ᵐ[μ] mixedPartial (α.val.1.val,α.val.2.val) (0 : Smooth).val := by
    intro α
    filter_upwards [] with z
    change (0 : ℝ) = mixedPartial (α.val.1.val,α.val.2.val) 0 z
    rw [mixedPartial_zero_field]
    rfl
  let Z := periodicHigherSobolevWeight (fun (_ : PeriodicDerivativeIndex k) => (0 : Weight)) (0 : Smooth) e0
  have hZ : Z = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 k).induction_on u
      (isClosed_eq Z.continuous (ContinuousLinearMap.continuous 0)) fun v => ?_
    let embed := smoothPeriodicHigherSobolevLinearMap 1 1 k
    have hvz : (fun z => (0 : ℝ) * v.val z) = (0 : ℝ × ℝ → ℝ) :=
      funext fun _ => zero_mul _
    let zv : Smooth := ⟨_, hvz.symm ▸ Smooth.zero_mem⟩
    have ez : zv = 0 := Subtype.ext hvz
    have hev : Z (embed v) = embed zv := periodicHigherSobolevWeight_on_smooth _ (0 : Smooth) v e0
    exact hev.trans ((congrArg embed ez).trans (map_zero embed))
  have h := norm_periodicHigherSobolevWeight_sub_le a (fun _ => (0 : Weight)) g 0 ej e0
  change ‖periodicUnitSobolevMultiplier k g - Z‖ ≤ (2 : ℝ) ^ k * ‖a - 0‖ at h
  rw [hZ, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left aB (by positivity))

/-- A bound for the physical higher spatial operator from the sup norms
of the derivatives of its six scalar coefficient fields. -/
theorem norm_tangentHigherPhysicalSpatialOperator_le_of_jet_bounds (s : ℕ) (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (B : Fin 6 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjets : ∀ (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val) (tangentHigherSmoothCoefficients d hx hy i).val z.val‖ ≤ B i) :
    ‖tangentHigherPhysicalSpatialOperator s d hx hy‖ ≤
      tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ) ^ (s + 2) * B i) :=
  norm_tangentHigherPhysicalSpatialOperator_le s d hx hy _
    (fun i => norm_periodicUnitSobolevMultiplier_le_of_jet_bound _ _ _ (hB i) (hjets i))

set_option maxHeartbeats 1300000 in
/-- Bounds for the spatial jets uniform in time give the same coefficient
bound on the clamped physical spatial operator path. -/
theorem norm_tangentHigherPhysicalTimePath_le_of_jet_bounds {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P)
    (B : Fin 6 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjets : ∀ t (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (d (p,t)) (hx (p,t)) (hy (p,t)) i).val z.val‖ ≤ B i) :
    ‖tangentHigherPhysicalTimePath hT s d hx hy hd p‖ ≤
      tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ) ^ (s + 2) * B i) := by
  let A := tangentHigherPhysicalTimePath hT s d hx hy hd p
  let K := tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ) ^ (s + 2) * B i)
  have h atTime : ‖A atTime‖ ≤ K := by
    rw [show A atTime = _ from tangentHigherPhysicalTimePath_apply hT s d hx hy hd p atTime]
    exact norm_tangentHigherPhysicalSpatialOperator_le_of_jet_bounds s _ _ _ B hB
      (hjets (Analysis.clampTimeInterval hT atTime))
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg (A 0)).trans (h 0))).mpr h

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform jets give the operator norm bound `1 + K_L` on the full
physical strong parabolic graph, including the time derivative. -/
theorem norm_tangentHigherPhysicalParabolicOperator_le_of_jet_bounds {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P)
    (B : Fin 6 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjets : ∀ t (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (d (p,t)) (hx (p,t)) (hy (p,t)) i).val z.val‖ ≤ B i) :
    ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p‖ ≤
      1 + tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ) ^ (s + 2) * B i) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let A := tangentHigherPhysicalTimePath hT s d hx hy hd p
  let J : H (s + 2) →L[ℝ] H s := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  have h := @Analysis.norm_timeEnergyOperatorPath_le (H (s + 2)) (H s)
    (inferInstanceAs (NormedAddCommGroup (H (s + 2)))) (inferInstanceAs (NormedSpace ℝ (H (s + 2))))
    (inferInstanceAs (NormedAddCommGroup (H s))) (inferInstanceAs (NormedSpace ℝ (H s)))
    μ inferInstance inferInstance J 0 A
  exact h.trans (add_le_add le_rfl (norm_tangentHigherPhysicalTimePath_le_of_jet_bounds hT s d hx hy hd p B hB hjets))

private theorem bound_timeDerivative {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (J : U →L[ℝ] V) (A : BoundedContinuousFunction ℝ (U →L[ℝ] V))
    (u : Analysis.zeroTraceTimeGraph (μ := μ) J 0) :
    ‖u.val.2‖ ≤ ‖Analysis.timeEnergyOperatorPath J 0 A u‖ + ‖A‖ * ‖u.val.1‖ := by
  let M : Lp U 2 μ →L[ℝ] Lp V 2 μ := Analysis.lpOperatorFamily A A.continuous.aestronglyMeasurable ‖A‖₊
    (ae_of_all _ A.norm_coe_le_norm)
  let F := Analysis.timeEnergyOperatorPath J 0 A u
  have hM : ‖M‖ ≤ ‖A‖ := by
    dsimp only [M, Analysis.lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  have he : u.val.2 = F - M u.val.1 := by
    change u.val.2 = M u.val.1 + u.val.2 - M u.val.1
    abel
  calc
    _ = ‖F - M u.val.1‖ := congrArg norm he
    _ ≤ ‖F‖ + ‖M u.val.1‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The order-`s` Bochner time derivative is bounded by the source norm
plus `K_L` times the order-`s+2` Bochner value norm. -/
theorem tangentHigherPhysical_timeDerivative_norm_le_of_jet_bounds {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hd : TangentHigherPrimitiveContinuity (s + 2) d) (p : P)
    (B : Fin 6 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hjets : ∀ t (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val)
        (tangentHigherSmoothCoefficients (d (p,t)) (hx (p,t)) (hy (p,t)) i).val z.val‖ ≤ B i)
    (u : periodicHigherEnergyGraph 1 1 T s) :
    ‖u.val.2‖ ≤ ‖tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u‖ +
      tangentHigherSpatialCoefficientBound (fun i => (2 : ℝ) ^ (s + 2) * B i) * ‖u.val.1‖ := by
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let A := tangentHigherPhysicalTimePath hT s d hx hy hd p
  let F := tangentHigherPhysicalParabolicOperator hT s d hx hy hd p u
  have ht : ‖u.val.2‖ ≤ ‖F‖ + ‖A‖ * ‖u.val.1‖ := bound_timeDerivative J A u
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (norm_tangentHigherPhysicalTimePath_le_of_jet_bounds hT s d hx hy hd p B hB hjets) (norm_nonneg _)))

end
end DufetelleMath.MathematicalFinance
