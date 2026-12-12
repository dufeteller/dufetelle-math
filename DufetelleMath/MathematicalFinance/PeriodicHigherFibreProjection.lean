import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import DufetelleMath.MathematicalFinance.PeriodicFibreProjection

/-! The fibre projection at every integer Sobolev order on the unit torus. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "X" => PeriodicRectangleL2 1 1

local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private abbrev average : X →L[ℝ] X := Analysis.l2FibreProjection

private theorem mixedPartial_smoothFibreAverage (m n : ℕ) (u : smoothPeriodicFunctions 1 1) :
    mixedPartial (m,n) (periodicSmoothFibreAverage u).val =
      if n = 0 then liftX (marginal 1 (mixedPartial (m,n) u.val)) else 0 := by
  cases n with
  | zero =>
    simp only [mixedPartial, repeatedPartialY, ite_true]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [repeatedPartialX, repeatedPartialX, ih]
      funext z
      let f := repeatedPartialX m u.val
      have sf := repeatedPartialX_smooth m u.val u.prop.1
      have c : ContDiff ℝ ∞ (liftX (marginal 1 f)) :=
        (smooth_marginal 1 f sf).comp contDiff_fst
      exact (smooth_slice_derivative_x _ c z.1 z.2).unique (marginal_derivative 1 f sf z.1)
  | succ n =>
    simp only [mixedPartial, Nat.succ_ne_zero, ite_false]
    have y (k : ℕ) : repeatedPartialY (k + 1) (periodicSmoothFibreAverage u).val = 0 := by
      induction k with
      | zero =>
        simp only [repeatedPartialY]
        funext z
        exact (smooth_slice_derivative_y _ (periodicSmoothFibreAverage u).prop.1 z.1 z.2).unique
          (hasDerivAt_const z.2 (marginal 1 u.val z.1))
      | succ k ih =>
        rw [repeatedPartialY, ih]
        funext z
        simp [partialY]
    rw [y n]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [repeatedPartialX, ih]
      funext z
      simp [partialX]

private def averageHigherJet (s : ℕ) : (PeriodicDerivativeIndex s → X) →L[ℝ] (PeriodicDerivativeIndex s → X) :=
  ContinuousLinearMap.pi fun α =>
    if α.val.2.val = 0 then average.comp (ContinuousLinearMap.proj α) else 0

private theorem averageHigherJet_apply (s : ℕ) (u : PeriodicDerivativeIndex s → X)
    (α : PeriodicDerivativeIndex s) : averageHigherJet s u α =
      if α.val.2.val = 0 then average (u α) else 0 := by
  change (if α.val.2.val = 0 then average.comp (ContinuousLinearMap.proj α) else 0) u = _
  split <;> rfl

private theorem averageHigherJet_on_smooth (s : ℕ) (u : smoothPeriodicFunctions 1 1) :
    averageHigherJet s (smoothPeriodicHigherSobolevJet 1 1 s u) =
      smoothPeriodicHigherSobolevJet 1 1 s (periodicSmoothFibreAverage u) := by
  funext α
  let j := smoothPeriodicHigherSobolevJet 1 1 s
  let w := periodicSmoothFibreAverage u
  have hw := smoothPeriodicHigherSobolevJet_coe 1 1 s w α
  have hu := smoothPeriodicHigherSobolevJet_coe 1 1 s u α
  have hD := mixedPartial_smoothFibreAverage α.val.1.val α.val.2.val u
  by_cases hn : α.val.2.val = 0
  · have eq : averageHigherJet s (j u) α = average (j u α) := by
      rw [averageHigherJet_apply, ite_eq_left hn]
    rw [eq]
    apply Lp.ext
    refine (periodicRectangleFibreProjection_coe_of_ae hu).trans ?_
    rw [ite_eq_left hn] at hD
    exact (Filter.EventuallyEq.of_eq hD.symm).trans hw.symm
  · have eq : averageHigherJet s (j u) α = 0 := by
      rw [averageHigherJet_apply, ite_eq_right hn]
    rw [eq]
    apply Lp.ext
    rw [ite_eq_right hn] at hD
    exact (Lp.coeFn_zero _ _ _).trans ((Filter.EventuallyEq.of_eq hD.symm).trans hw.symm)

/-- The factor average acts on each price derivative and erases every
coordinate that includes a factor derivative. -/
def periodicHigherFibreProjection (s : ℕ) :
    periodicSobolevHn 1 1 s →L[ℝ] periodicSobolevHn 1 1 s :=
  let H := periodicSobolevHn 1 1 s
  let A := (averageHigherJet s).comp H.subtypeL
  A.codRestrict H fun u => by
    have hc : IsClosed (H : Set (PeriodicDerivativeIndex s → X)) :=
      Submodule.isClosed_topologicalClosure _
    refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 s).induction_on u
      (hc.preimage A.continuous) fun f => ?_
    change averageHigherJet s (smoothPeriodicHigherSobolevJet 1 1 s f) ∈ H
    rw [averageHigherJet_on_smooth]
    exact (smoothPeriodicHigherSobolevLinearMap 1 1 s (periodicSmoothFibreAverage f)).prop

/-- The higher projection agrees with actual fibre averaging on smooth fields. -/
theorem periodicHigherFibreProjection_on_smooth (s : ℕ) (u : smoothPeriodicFunctions 1 1) :
    periodicHigherFibreProjection s (smoothPeriodicHigherSobolevLinearMap 1 1 s u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 s (periodicSmoothFibreAverage u) :=
  Subtype.ext (averageHigherJet_on_smooth s u)

/-- The coordinate formula holds on the closed higher Sobolev graph. -/
theorem periodicHigherFibreProjection_val (s : ℕ) (u : periodicSobolevHn 1 1 s)
    (α : PeriodicDerivativeIndex s) : (periodicHigherFibreProjection s u).val α =
      if α.val.2.val = 0 then Analysis.l2FibreProjection (u.val α) else 0 := by
  exact averageHigherJet_apply s u.val α

/-- Fibre averaging is a contraction at every integer order. -/
theorem norm_periodicHigherFibreProjection_le_one (s : ℕ) : ‖periodicHigherFibreProjection s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  change ‖(periodicHigherFibreProjection s u).val‖ ≤ ‖u.val‖
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α => ?_
  rw [periodicHigherFibreProjection_val]
  by_cases h : α.val.2.val = 0
  · rw [ite_eq_left h]
    exact ((average.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      Analysis.norm_l2FibreProjection_le_one)).trans (norm_le_pi_norm _ _)
  · rw [ite_eq_right h, norm_zero]
    exact norm_nonneg _

/-- The higher-order fibre average is idempotent on the Sobolev graph. -/
theorem periodicHigherFibreProjection_idempotent (s : ℕ) (u : periodicSobolevHn 1 1 s) :
    periodicHigherFibreProjection s (periodicHigherFibreProjection s u) = periodicHigherFibreProjection s u := by
  apply Subtype.ext
  funext α
  by_cases h : α.val.2.val = 0
  · simp only [periodicHigherFibreProjection_val, ite_eq_left h, Analysis.l2FibreProjection_idempotent]
  · simp only [periodicHigherFibreProjection_val, ite_eq_right h]

/-- Fibre averaging agrees with restriction to any lower integer order. -/
theorem periodicHigherFibreProjection_commutes_restrict {r s : ℕ} (h : r ≤ s) :
    (periodicSobolevHnRestrict 1 1 h).comp (periodicHigherFibreProjection s) =
      (periodicHigherFibreProjection r).comp (periodicSobolevHnRestrict 1 1 h) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  let β : PeriodicDerivativeIndex s :=
    ⟨(Fin.castLE (Nat.succ_le_succ h) α.val.1, Fin.castLE (Nat.succ_le_succ h) α.val.2), α.prop.trans h⟩
  change (periodicHigherFibreProjection s u).val β =
    (periodicHigherFibreProjection r (periodicSobolevHnRestrict 1 1 h u)).val α
  rw [periodicHigherFibreProjection_val, periodicHigherFibreProjection_val]
  rfl

/-- The factor average commutes with the bounded price derivative. -/
theorem periodicHigherFibreProjection_commutes_dx (s : ℕ) :
    (periodicSobolevHnDx 1 1 s).comp (periodicHigherFibreProjection (s + 1)) =
      (periodicHigherFibreProjection s).comp (periodicSobolevHnDx 1 1 s) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  change (periodicHigherFibreProjection (s + 1) u).val α.shiftX =
    (periodicHigherFibreProjection s (periodicSobolevHnDx 1 1 s u)).val α
  rw [periodicHigherFibreProjection_val, periodicHigherFibreProjection_val, periodicSobolevHnDx_val]
  rfl

/-- The range of the fibre projection has zero factor derivative. -/
theorem periodicHigherFibreProjection_dy_eq_zero (s : ℕ) :
    (periodicSobolevHnDy 1 1 s).comp (periodicHigherFibreProjection (s + 1)) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  change (periodicHigherFibreProjection (s + 1) u).val α.shiftY = 0
  rw [periodicHigherFibreProjection_val, ite_eq_right]
  change α.val.2.val + 1 ≠ 0
  exact Nat.succ_ne_zero _

/-- The factor derivative has zero fibre average on the full higher graph,
by periodic integration on the smooth core and closure. -/
theorem periodicHigherFibreProjection_comp_dy_eq_zero (s : ℕ) :
    (periodicHigherFibreProjection s).comp (periodicSobolevHnDy 1 1 s) = 0 := by
  let P := periodicHigherFibreProjection s
  let D := periodicSobolevHnDy 1 1 s
  let F := P.comp D
  apply ContinuousLinearMap.ext
  intro u
  change F u = 0
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1)).induction_on u
    (isClosed_eq F.continuous continuous_const) fun v => ?_
  let w : smoothPeriodicFunctions 1 1 :=
    ⟨partialY v.val, smooth_partialY _ v.prop.1, periodicXY_partialY _ _ _ v.prop.1 v.prop.2⟩
  have hz : periodicSmoothFibreAverage w = 0 := by
    apply Subtype.ext
    funext z
    change marginal 1 (partialY v.val) z.1 = 0
    exact congrFun (marginal_partialY_zero 1 zero_le_one v.val (v.prop.1.of_le (by simp)) v.prop.2.2) z.1
  change P (D (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) v)) = 0
  rw [show D (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) v) =
    smoothPeriodicHigherSobolevLinearMap 1 1 s w from periodicSobolevHnDy_on_smooth 1 1 s v]
  rw [show P (smoothPeriodicHigherSobolevLinearMap 1 1 s w) =
    smoothPeriodicHigherSobolevLinearMap 1 1 s (periodicSmoothFibreAverage w) from
    periodicHigherFibreProjection_on_smooth s w, hz, map_zero]


/-- Every element of the higher Sobolev kernel can be approximated in its
full graph norm by smooth perturbations of identically zero marginal. -/
theorem mem_closure_smoothPeriodicHigherSobolev_zero_fibre (s : ℕ)
    (u : periodicSobolevHn 1 1 s) (hu : periodicHigherFibreProjection s u = 0) :
    u ∈ closure (smoothPeriodicHigherSobolevLinearMap 1 1 s ''
      {w : smoothPeriodicFunctions 1 1 | marginal 1 w.val = 0}) := by
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 s
  let Q : periodicSobolevHn 1 1 s →L[ℝ] periodicSobolevHn 1 1 s :=
    ContinuousLinearMap.id ℝ _ - periodicHigherFibreProjection s
  have hQ : Q u = u := by change u - periodicHigherFibreProjection s u = u; rw [hu, sub_zero]
  have hd := Q.continuous.range_subset_closure_image_dense
    (denseRange_smoothPeriodicHigherSobolevLinearMap 1 1 s)
  have hImage : Q '' range j ⊆ j '' {w : smoothPeriodicFunctions 1 1 | marginal 1 w.val = 0} := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    let avg := periodicSmoothFibreAverage w
    refine ⟨w - avg, ?_, ?_⟩
    · funext x
      change (∫ y in Icc (0 : ℝ) 1, w.val (x,y) - avg.val (x,y)) = 0
      rw [integral_sub]
      · change marginal 1 w.val x - marginal 1 avg.val x = 0
        rw [periodicSmoothFibreAverage_marginal, sub_self]
      · exact (w.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      · exact (avg.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    · rw [map_sub]
      change j w - j avg = j w - periodicHigherFibreProjection s (j w)
      rw [periodicHigherFibreProjection_on_smooth]
  exact closure_mono hImage (hd ⟨u, hQ⟩)

/-- Averaging both components of the parabolic graph preserves the zero
initial trace in the lower Sobolev space. -/
def periodicHigherEnergyFibreProjection (T : ℝ) (s : ℕ) :
    periodicHigherEnergyGraph 1 1 T s →L[ℝ] periodicHigherEnergyGraph 1 1 T s := by
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  exact Analysis.zeroTraceTimeGraphMap (μ := volume.restrict (Ioc 0 T)) R R 0
    (periodicHigherFibreProjection (s + 2)) (periodicHigherFibreProjection s)
    (periodicHigherFibreProjection_commutes_restrict (Nat.le_add_right s 2))

end
end DufetelleMath.MathematicalFinance
