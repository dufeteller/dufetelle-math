/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicRectangleTorusTranslation
import DufetelleMath.MathematicalFinance.TangentAppendixPrincipal
import LSV.CompactSpatialTestDescent

/-! Translation on the closed periodic Sobolev jets. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H (x y : ℝ) (s : ℕ) := periodicSobolevHn x y s
private abbrev R (x y : ℝ) := ↥(PeriodicRectangleL2 x y)
private abbrev Jet (x y : ℝ) (s : ℕ) := PeriodicDerivativeIndex s → R x y

private theorem repeatedPartialX_add_shift (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) (m : ℕ) :
    repeatedPartialX m (fun z => f (z+c)) = fun z => repeatedPartialX m f (z+c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatedPartialX,repeatedPartialX,ih]
    simpa only [sub_neg_eq_add] using partialX_translate (repeatedPartialX m f) (-c)

private theorem repeatedPartialY_add_shift (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) (m : ℕ) :
    repeatedPartialY m (fun z => f (z+c)) = fun z => repeatedPartialY m f (z+c) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatedPartialY,repeatedPartialY,ih]
    simpa only [sub_neg_eq_add] using partialY_translate (repeatedPartialY m f) (-c)

/-- Classical mixed derivatives commute with a spatial translation. -/
theorem mixedPartial_add_shift (a : ℕ × ℕ) (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) :
    mixedPartial a (fun z => f (z+c)) = fun z => mixedPartial a f (z+c) := by
  unfold mixedPartial
  rw [repeatedPartialY_add_shift,repeatedPartialX_add_shift]

private def translateSmooth {x y : ℝ} (c : ℝ × ℝ) (f : smoothPeriodicFunctions x y) :
    smoothPeriodicFunctions x y :=
  ⟨fun z => f.val (z+c), f.prop.1.comp (contDiff_id.add contDiff_const),
    by simpa only [sub_neg_eq_add] using periodicXY_translate f.val (-c) x y f.prop.2⟩

private def jetTranslate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (c : ℝ × ℝ) :
    Jet x y s →L[ℝ] Jet x y s :=
  ContinuousLinearMap.pi fun i =>
    (periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y c)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj i)

private theorem jetTranslate_smooth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ)
    (c : ℝ × ℝ) (f : smoothPeriodicFunctions x y) :
    jetTranslate hx hy s c (smoothPeriodicHigherSobolevJet x y s f) =
      smoothPeriodicHigherSobolevJet x y s (translateSmooth c f) := by
  funext i
  apply Lp.ext
  let a : ℕ × ℕ := (i.val.1.val,i.val.2.val)
  let g := mixedPartial a f.val
  have hg : Continuous g := (mixedPartial_smooth a f.val f.prop.1).continuous
  have hp : PeriodicXY g x y := mixedPartial_periodicXY f.val f.prop.1 f.prop.2 a.1 a.2
  have hq : (smoothPeriodicHigherSobolevJet x y s f i) =ᵐ[(cellMeasure x).prod (cellMeasure y)] g :=
    smoothPeriodicHigherSobolevJet_coe x y s f i
  have h := periodicRectangleRealTranslate_coeFn_of_periodic hx hy _ g hg hp hq c
  have h' := smoothPeriodicHigherSobolevJet_coe x y s (translateSmooth c f) i
  change (smoothPeriodicHigherSobolevJet x y s (translateSmooth c f) i) =ᵐ[(cellMeasure x).prod (cellMeasure y)]
    mixedPartial a (fun z => f.val (z+c)) at h'
  rw [mixedPartial_add_shift] at h'
  exact h.trans h'.symm

private theorem jetTranslate_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ)
    (c : ℝ × ℝ) (u : H x y s) :
    jetTranslate hx hy s c u.val ∈ H x y s := by
  let A := jetTranslate hx hy s c
  let Q := H x y s
  have hQ : IsClosed (Q : Set (Jet x y s)) := Submodule.isClosed_topologicalClosure _
  refine (denseRange_smoothPeriodicHigherSobolevLinearMap x y s).induction_on u ?_ ?_
  · exact hQ.preimage (A.continuous.comp continuous_subtype_val)
  · intro f
    change A (smoothPeriodicHigherSobolevJet x y s f) ∈ Q
    rw [jetTranslate_smooth]
    exact subset_closure (LinearMap.mem_range_self _ _)

set_option maxHeartbeats 1200000 in
/-- A spatial translation acts isometrically on the full periodic
Sobolev jet with its original product norm. -/
def periodicSobolevHnTranslate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℕ) (c : ℝ × ℝ) :
    H x y s →ₗᵢ[ℝ] H x y s where
  toLinearMap := ((jetTranslate hx hy s c).comp (H x y s).subtypeL).codRestrict _
    (jetTranslate_mem hx hy s c) |>.toLinearMap
  norm_map' u := by
    let A := jetTranslate hx hy s c
    let P := periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y c)
    change ‖A u.val‖ = ‖u.val‖
    have e (i : PeriodicDerivativeIndex s) : ‖A u.val i‖ = ‖u.val i‖ :=
      P.norm_map (u.val i)
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).le.trans (norm_le_pi_norm u.val i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).ge.trans (norm_le_pi_norm (A u.val) i))

/-- Each derivative component is translated by the same physical shift. -/
theorem periodicSobolevHnTranslate_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (c : ℝ × ℝ) (u : H x y s) (i : PeriodicDerivativeIndex s) :
    (periodicSobolevHnTranslate hx hy s c u).val i =
      periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y c) (u.val i) := rfl

theorem normalizedTorusPoint_neg_rectangle (x y : ℝ) (c : ℝ × ℝ) :
    normalizedTorusPoint x y (-c) = -normalizedTorusPoint x y c := by
  funext i
  fin_cases i <;> simp [normalizedTorusPoint,neg_div]

theorem periodicRectangleRealTranslate_neg_apply {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (c : ℝ × ℝ) (u : R x y) :
    periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y c)
      (periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y (-c)) u) = u := by
  apply (realLpComplexification ((cellMeasure x).prod (cellMeasure y))).injective
  apply (rectangleIsometry hx hy).symm.injective
  rw [periodicRectangleRealTranslate_fourier_chart,periodicRectangleRealTranslate_fourier_chart,
    normalizedTorusPoint_neg_rectangle,unitTorusTranslation_neg_apply]

theorem periodicSobolevHnTranslate_neg_apply {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (c : ℝ × ℝ) (u : H x y s) :
    periodicSobolevHnTranslate hx hy s c (periodicSobolevHnTranslate hx hy s (-c) u) = u := by
  apply Subtype.ext
  funext i
  rw [periodicSobolevHnTranslate_coordinate,periodicSobolevHnTranslate_coordinate,
    periodicRectangleRealTranslate_neg_apply]

/-- Translation on the periodic Sobolev jet is invertible, with inverse
the opposite shift. -/
def periodicSobolevHnTranslateEquiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℕ) (c : ℝ × ℝ) : H x y s ≃ₗᵢ[ℝ] H x y s :=
  LinearIsometryEquiv.ofSurjective (periodicSobolevHnTranslate hx hy s c)
    (fun u => ⟨periodicSobolevHnTranslate hx hy s (-c) u, periodicSobolevHnTranslate_neg_apply hx hy s c u⟩)

/-- Taking the lower Sobolev derivative tuple commutes with translation. -/
theorem periodicSobolevHnTranslate_restrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r s : ℕ} (hrs : r ≤ s) (c : ℝ × ℝ) (u : H x y s) :
    periodicSobolevHnRestrict x y hrs (periodicSobolevHnTranslate hx hy s c u) =
      periodicSobolevHnTranslate hx hy r c (periodicSobolevHnRestrict x y hrs u) := rfl

end
end DufetelleMath.MathematicalFinance
