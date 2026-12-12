import DufetelleMath.MathematicalFinance.TangentAppendixClosedEnergyRate

/-! Weighted energy increments and the tested physical generator on closed Sobolev jets. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped InnerProductSpace ContDiff

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev X := PeriodicRectangleL2 1 1
private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev μ := (cellMeasure 1).prod (cellMeasure 1)

/-- The order-`k` weighted pairing on the closed state graph, with the
weight acting on the first entry. -/
noncomputable def tangentAppendixClosedMass (k : ℕ) (w : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (u v : H k) : ℝ :=
  ∑ a : PeriodicDerivativeIndex k, ⟪Analysis.lpBoundedMultiplier w (u.val a), v.val a⟫_ℝ

/-- Joint continuity of the weighted pairing for a fixed weight. -/
theorem continuous_tangentAppendixClosedMass (k : ℕ) (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Continuous (fun p : H k × H k => tangentAppendixClosedMass k w p.1 p.2) := by
  let W : X →L[ℝ] X := Analysis.lpBoundedMultiplier w
  have c (a : PeriodicDerivativeIndex k) : Continuous (fun v : H k => v.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  exact continuous_finsetSum _ fun a _ => (W.continuous.comp ((c a).comp continuous_fst)).inner
    ((c a).comp continuous_snd)

private theorem tangentAppendixClosedMass_on_smooth (d : TorusLSVData) (k : ℕ)
    (u v : smoothPeriodicFunctions 1 1) :
    tangentAppendixClosedMass k (tangentAppendixClosedWeight d)
      (smoothPeriodicHigherSobolevLinearMap 1 1 k u) (smoothPeriodicHigherSobolevLinearMap 1 1 k v) =
      tangentAppendixSourceTestSum k (tangentInverseFibreDensity d) u.val v.val := by
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 k
  let w := tangentAppendixClosedWeight d
  unfold tangentAppendixClosedMass tangentAppendixSourceTestSum
  refine Finset.sum_congr rfl fun a _ => ?_
  let m := a.val.1.val
  let n := a.val.2.val
  let F := mixedPartial (m,n) u.val
  let G := mixedPartial (m,n) v.val
  have hu : (j u).val a =ᵐ[μ] F := smoothPeriodicHigherSobolevJet_coe 1 1 k u a
  have hv : (j v).val a =ᵐ[μ] G := smoothPeriodicHigherSobolevJet_coe 1 1 k v a
  change ⟪Analysis.lpBoundedMultiplier w ((j u).val a), (j v).val a⟫_ℝ =
    ∫ p, (tangentInverseFibreDensity d p * F p) * G p ∂rectangleMeasure 1 1
  rw [L2.inner_def, show rectangleMeasure 1 1 = μ by simp [μ,rectangleMeasure,cellMeasure]]
  apply integral_congr_ae
  filter_upwards [Analysis.lpBoundedMultiplier_coe w ((j u).val a), tangentAppendixClosedWeight_ae d,
    hu, hv] with p h₁ h₂ h₃ h₄
  rw [Real.inner_apply, h₁, h₂, h₃, h₄]

private theorem continuous_mapped_pairing {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (S : F × G → ℝ) (cS : Continuous S) (p : E → F) (q : E → G)
    (cp : Continuous p) (cq : Continuous q) : Continuous (fun v => S (p v, q v)) :=
  cS.comp' (cp.prodMk cq)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On strong state increments the weak source pairing is exactly the
weighted inner product of the two order-`s+1` jets. -/
theorem tangentAppendixClosedSourceTest_restrict_state (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (s : ℕ) (u v : H (s+2)) :
    let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
    tangentAppendixClosedSourceTest d s u (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2) v) =
      tangentAppendixClosedMass (s+1) (tangentAppendixClosedWeight d) (R u) (R v) := by
  intro R
  let restrict := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let S := fun p : H (s+2) × H (s+2) => tangentAppendixClosedSourceTest d s p.1 (restrict p.2)
  let B := fun p : H (s+2) × H (s+2) =>
    tangentAppendixClosedMass (s+1) (tangentAppendixClosedWeight d) (R p.1) (R p.2)
  have c₁ : Continuous (Prod.fst : H (s+2) × H (s+2) → H (s+2)) := continuous_fst
  have c₂ : Continuous (Prod.snd : H (s+2) × H (s+2) → H (s+2)) := continuous_snd
  have cS : Continuous S := continuous_mapped_pairing
    (fun p : H (s+2) × H s => tangentAppendixClosedSourceTest d s p.1 p.2)
    (continuous_tangentAppendixClosedSourceTest d s) Prod.fst (fun p => restrict p.2) c₁
    (restrict.continuous.comp' c₂)
  let Rpair : (H (s+2) × H (s+2)) →L[ℝ] (H (s+1) × H (s+1)) := R.prodMap R
  let M := fun p : H (s+1) × H (s+1) => tangentAppendixClosedMass (s+1) (tangentAppendixClosedWeight d) p.1 p.2
  have cM : Continuous M := continuous_tangentAppendixClosedMass (s+1) (tangentAppendixClosedWeight d)
  have cB : Continuous B := by
    change Continuous (M ∘ Rpair)
    exact cM.comp Rpair.continuous
  have cl : IsClosed {p | S p = B p} := isClosed_eq cS cB
  have dense := (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).prodMap
    (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2))
  refine dense.induction_on (u,v) (p := fun p => S p = B p) cl ?_
  rintro ⟨x,y⟩
  simp only [Prod.map_apply, S, B, R, restrict, periodicSobolevHnRestrict_on_smooth,
    tangentAppendixClosedSourceTest_on_smooth d hx hy, tangentAppendixClosedMass_on_smooth]

private theorem weightedInner_symm (w : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u v : X) :
    ⟪Analysis.lpBoundedMultiplier w u, v⟫_ℝ = ⟪Analysis.lpBoundedMultiplier w v, u⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Analysis.lpBoundedMultiplier_coe w u, Analysis.lpBoundedMultiplier_coe w v] with z h₁ h₂
  rw [Real.inner_apply, Real.inner_apply, h₁, h₂]
  ring

private theorem lpBoundedMultiplier_sub_apply (w v : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u : X) :
    Analysis.lpBoundedMultiplier (w-v) u = Analysis.lpBoundedMultiplier w u - Analysis.lpBoundedMultiplier v u := by
  apply Lp.ext
  filter_upwards [Analysis.lpBoundedMultiplier_coe (w-v) u, Analysis.lpBoundedMultiplier_coe w u,
    Analysis.lpBoundedMultiplier_coe v u,
    Lp.coeFn_sub (Analysis.lpBoundedMultiplier w u) (Analysis.lpBoundedMultiplier v u)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
  change (w z - v z) * u z = _
  ring

/-- An energy increment splits into the symmetric weighted pairing of the
state increment and the quadratic contribution of the weight increment. -/
theorem tangentAppendixClosedEnergy_sub_eq_increment (k : ℕ)
    (w₀ w₁ : BoundedContinuousFunction (ℝ × ℝ) ℝ) (u₀ u₁ : H k) :
    tangentAppendixClosedEnergy k w₁ u₁ - tangentAppendixClosedEnergy k w₀ u₀ =
      tangentAppendixClosedMass k w₀ (u₁+u₀) (u₁-u₀) +
        tangentAppendixClosedEnergy k (w₁-w₀) u₁ := by
  unfold tangentAppendixClosedEnergy tangentAppendixClosedMass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let U := u₁.val a
  let V := u₀.val a
  let W₀ : X →L[ℝ] X := Analysis.lpBoundedMultiplier w₀
  let W₁ : X →L[ℝ] X := Analysis.lpBoundedMultiplier w₁
  change ⟪U, W₁ U⟫_ℝ - ⟪V, W₀ V⟫_ℝ =
    ⟪W₀ (U+V), U-V⟫_ℝ + ⟪U, Analysis.lpBoundedMultiplier (w₁-w₀) U⟫_ℝ
  rw [map_add, inner_sub_right, inner_add_left, inner_add_left, lpBoundedMultiplier_sub_apply, inner_sub_right,
    weightedInner_symm w₀ U V, real_inner_comm (W₀ U) U, real_inner_comm (W₀ V) V]
  ring

private noncomputable abbrev ν := rectangleMeasure 1 1

private theorem tested_mixed_neg_divergence (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (k : ℕ) (u x y v : smoothPeriodicFunctions 1 1)
    (hX : x.val = tangentPriceCurrent d u.val) (hY : y.val = tangentFactorCurrent d u.val)
    (hv : v.val = fun z => -(partialX x.val z + partialY y.val z)) :
    tangentAppendixSourceTestSum k (tangentInverseFibreDensity d) u.val v.val =
      tangentAppendixFullFluxTestSum d k (tangentInverseFibreDensity d) u.val := by
  let w := tangentInverseFibreDensity d
  have hw := (tangent_torus_current_regularity d u.val u.prop.1 (by simpa only [hx, hy] using u.prop.2)).2.1
  have sw : ContDiff ℝ ∞ w := hw.1
  have pw : PeriodicXY w 1 1 := by
    change PeriodicXY (fun z => d.q z.1 / d.p z) 1 1
    simpa only [hx, hy] using hw.2
  unfold tangentAppendixSourceTestSum tangentAppendixFullFluxTestSum
  rw [← hX, ← hY]
  refine Finset.sum_congr rfl fun a _ => ?_
  let m := a.val.1.val
  let n := a.val.2.val
  let X := mixedPartial (m,n) x.val
  let Y := mixedPartial (m,n) y.val
  let U := mixedPartial (m,n) u.val
  let z := fun p => w p * U p
  have sz : ContDiff ℝ ∞ z := sw.mul (mixedPartial_smooth _ _ u.prop.1)
  have pz : PeriodicXY z 1 1 := pw.mul (mixedPartial_periodicXY _ u.prop.1 u.prop.2 _ _)
  have e : mixedPartial (m,n) v.val = fun p => -(partialX X p + partialY Y p) := by
    let div := partialX x.val + partialY y.val
    have sd : ContDiff ℝ ∞ div := (smooth_partialX _ x.prop.1).add (smooth_partialY _ y.prop.1)
    have hsum : v.val + div = 0 := by
      funext p
      simp [hv, div]
    have hsum' := mixedPartial_add_fields v.val div v.prop.1 sd m n
    rw [hsum] at hsum'
    have hz : mixedPartial (m,n) (0 : ℝ × ℝ → ℝ) = 0 := by
      have h := mixedPartial_add_fields (0 : ℝ × ℝ → ℝ) 0 contDiff_const contDiff_const m n
      simp only [zero_add] at h
      funext p
      have hp := congrFun h p
      simp only [Pi.add_apply, Pi.zero_apply] at hp ⊢
      linarith only [hp]
    rw [hz] at hsum'
    have eq : mixedPartial (m,n) v.val = -(mixedPartial (m,n) div) := by
      exact eq_neg_of_add_eq_zero_left hsum'.symm
    rw [eq, show div = partialX x.val + partialY y.val from rfl,
      mixedPartial_add_fields _ _ (smooth_partialX _ x.prop.1) (smooth_partialY _ y.prop.1),
      mixedPartial_partialX _ x.prop.1, mixedPartial_partialY _ y.prop.1]
    rfl
  change (∫ p, z p * mixedPartial (m,n) v.val p ∂ν) =
    (∫ p, partialX z p * X p ∂ν) + ∫ p, partialY z p * Y p ∂ν
  rw [e]
  have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one z X Y sz
    (mixedPartial_smooth _ _ x.prop.1) (mixedPartial_smooth _ _ y.prop.1) pz
    (mixedPartial_periodicXY _ x.prop.1 x.prop.2 _ _) (mixedPartial_periodicXY _ y.prop.1 y.prop.2 _ _)
  simp_rw [mul_neg, integral_neg, ibp]
  ring

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Testing the closed physical negative divergence as a source gives the
full weighted current test. -/
theorem tangentAppendixClosedSourceTest_physicalSpatialOperator (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (s : ℕ) (u : H (s+2)) :
    tangentAppendixClosedSourceTest d s u (tangentHigherPhysicalSpatialOperator s d hx hy u) =
      tangentAppendixClosedFullFluxTest d s (tangentHigherPhysicalMultipliers (s+2) d hx hy) u := by
  let A := tangentHigherPhysicalSpatialOperator s d hx hy
  let M := tangentHigherPhysicalMultipliers (s+2) d hx hy
  let T := fun v : H (s+2) => tangentAppendixClosedSourceTest d s v (A v)
  let F := tangentAppendixClosedFullFluxTest d s M
  have cT : Continuous T := continuous_mapped_pairing
    (fun p : H (s+2) × H s => tangentAppendixClosedSourceTest d s p.1 p.2)
    (continuous_tangentAppendixClosedSourceTest d s)
    (fun v : H (s+2) => v) (fun v : H (s+2) => A v)
    continuous_id' (show Continuous (fun v : H (s+2) => A v) from A.continuous)
  have cF : Continuous F := continuous_tangentAppendixClosedFullFluxTest d s M
  have closed : IsClosed {v | T v = F v} := isClosed_eq cT cF
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s+2)).induction_on u closed fun w => ?_
  obtain ⟨x, y, hX, hY, hF⟩ :=
    tangentHigherCurrentsFromMultipliers_physical_on_smooth s d hx hy M
      (fun i f => periodicUnitSobolevMultiplier_on_smooth (s+2) (tangentHigherSmoothCoefficients d hx hy i) f) w
  obtain ⟨v, hV, hA⟩ := tangentHigherPhysicalSpatialOperator_on_smooth s d hx hy w
  change T _ = F _
  simp only [T, A, F, hA, tangentAppendixClosedSourceTest_on_smooth d hx hy,
    tangentAppendixClosedFullFluxTest_on_smooth d s M w x y hX hY hF]
  rw [← hX, ← hY] at hV
  exact tested_mixed_neg_divergence d hx hy (s+1) w x y v hX hY hV

/-- The higher weak source pairing is additive in the source field. -/
theorem tangentAppendixClosedSourceTest_add (d : TorusLSVData) (s : ℕ)
    (u : H (s+2)) (f g : H s) :
    tangentAppendixClosedSourceTest d s u (f+g) =
      tangentAppendixClosedSourceTest d s u f + tangentAppendixClosedSourceTest d s u g := by
  unfold tangentAppendixClosedSourceTest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · simp [inner_add_right]
  · split <;> simp [inner_add_right, add_comm]

/-- The higher weak source pairing preserves subtraction of source fields. -/
theorem tangentAppendixClosedSourceTest_sub (d : TorusLSVData) (s : ℕ)
    (u : H (s+2)) (f g : H s) :
    tangentAppendixClosedSourceTest d s u (f-g) =
      tangentAppendixClosedSourceTest d s u f - tangentAppendixClosedSourceTest d s u g := by
  have h := tangentAppendixClosedSourceTest_add d s u (f-g) g
  rw [sub_add_cancel] at h
  linarith only [h]

/-- The closed spatial rate pairs the residual `f - A u` with the weighted
state and adds the quadratic term for the derivative of the weight. -/
theorem tangentAppendixClosedEnergyRate_eq_residual (d : TorusLSVData)
    (hx : d.Lx = 1) (hy : d.Ly = 1) (s : ℕ) (dw : BoundedContinuousFunction (ℝ × ℝ) ℝ)
    (u : H (s+2)) (f : H s) :
    tangentAppendixClosedEnergyRate d hx hy s dw u f =
      2 * tangentAppendixClosedSourceTest d s u (f - tangentHigherPhysicalSpatialOperator s d hx hy u) +
        tangentAppendixClosedEnergy (s+1) dw (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) u) := by
  rw [tangentAppendixClosedEnergyRate, tangentAppendixClosedSourceTest_sub,
    tangentAppendixClosedSourceTest_physicalSpatialOperator d hx hy s u]
  ring

/-- The spatial rate pairs the weak time derivative on any path whose
source is the sum of that derivative and the physical spatial operator
almost everywhere. -/
theorem tangentAppendixClosedEnergyRate_eq_timeDerivativeTest_ae (μ : Measure ℝ)
    (s : ℕ) (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ) (u : ℝ → H (s+2)) (f du : ℝ → H s)
    (heq : ∀ᵐ t ∂μ, f t = tangentHigherPhysicalSpatialOperator s (d t) (hx t) (hy t) (u t) + du t) :
    ∀ᵐ t ∂μ, tangentAppendixClosedEnergyRate (d t) (hx t) (hy t) s (dw t) (u t) (f t) =
      2 * tangentAppendixClosedSourceTest (d t) s (u t) (du t) +
        tangentAppendixClosedEnergy (s+1) (dw t) (periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1)) (u t)) :=
  heq.mono fun t ht => by rw [tangentAppendixClosedEnergyRate_eq_residual, ht, add_sub_cancel_left]

end DufetelleMath.MathematicalFinance
