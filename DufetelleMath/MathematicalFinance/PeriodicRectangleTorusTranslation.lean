/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicFourierTranslation
import DufetelleMath.MathematicalFinance.PeriodicEnergyOperator
import LSV.TorusFactorMarginal
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Real periodic rectangle translations and their complex Fourier model. -/

open MeasureTheory LSV LSV.CommonMarginal
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev Torus := UnitAddTorus (Fin 2)
private abbrev MeasureOf (x y : ℝ) := (cellMeasure x).prod (cellMeasure y)
private abbrev R (x y : ℝ) := ↥(PeriodicRectangleL2 x y)
private abbrev TorusReal := ↥(Lp ℝ 2 unitTorusVolume)

private theorem representative_inverse_lp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    torusRectangleRepresentative x y ∘ normalizedTorusPoint x y =ᵐ[MeasureOf x y] id := by
  change _ =ᵐ[(cellMeasure x).prod (cellMeasure y)] id
  rw [normalized_rectangle_measure]
  exact Measure.ae_smul_measure (torusRectangleRepresentative_inverse_ae x y hx hy) _

/-- Normalizing a rectangle to the torus is an isometry on its real L² fields. -/
def periodicRectangleRealIsometry {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : TorusReal ≃ₗᵢ[ℝ] R x y := by
  let f := normalizedTorusPoint x y
  let r := torusRectangleRepresentative x y
  have hf := normalize_rectangle hx hy
  have hr := torusRectangleRepresentative_measurable x y
  have hinv := representative_inverse_lp hx hy
  have hm : MeasurePreserving r unitTorusVolume (MeasureOf x y) := by
    refine ⟨hr, ?_⟩
    rw [← hf.map_eq,Measure.map_map hr hf.measurable,Measure.map_congr hinv,Measure.map_id]
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ f hf) ?_
  intro z
  refine ⟨Lp.compMeasurePreserving r hm z, Lp.ext ?_⟩
  have he := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving r hm z) hf
  have he' := hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving z hm)
  filter_upwards [he, he', hinv] with w hw hw' hw''
  exact hw.trans (hw'.trans (congrArg (fun u => z u) hw''))

private def torusRealTranslate (h : Torus) : TorusReal →ₗᵢ[ℝ] TorusReal :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun w : Torus => w+h) (measurePreserving_unitTorus_add h)

/-- Transport torus translation to the original real rectangle L² space. -/
def periodicRectangleRealTranslate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Torus) :
    R x y →ₗᵢ[ℝ] R x y :=
  let I := periodicRectangleRealIsometry hx hy
  I.toLinearIsometry.comp ((torusRealTranslate h).comp I.symm.toLinearIsometry)

/-- Embed a real square-integrable field in the complex space isometrically. -/
def realLpComplexification {α : Type*} [MeasurableSpace α] (ρ : Measure α) :
    Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℂ 2 ρ where
  toLinearMap := (Complex.ofRealCLM.compLpL 2 ρ).toLinearMap
  norm_map' z := by
    let F := Complex.ofRealCLM.compLpL 2 ρ
    have e : ∀ᵐ w ∂ρ, ‖F z w‖ = ‖z w‖ := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) z] with w hw
      rw [hw]
      exact Complex.norm_real _
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge))

private theorem realLpComplexification_translate (h : Torus) (u : TorusReal) :
    realLpComplexification unitTorusVolume (torusRealTranslate h u) =
      unitTorusTranslation h (realLpComplexification unitTorusVolume u) := by
  let f : Torus → Torus := fun w => w+h
  let hf := measurePreserving_unitTorus_add h
  let P := realLpComplexification unitTorusVolume
  let Q := torusRealTranslate h
  let W := unitTorusTranslation h
  have ha : P (Q u) =ᵐ[unitTorusVolume] fun t => ((Q u t : ℝ) : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (Q u)
  have hb : Q u =ᵐ[unitTorusVolume] fun t => u (f t) := Lp.coeFn_compMeasurePreserving u hf
  have hc : W (P u) =ᵐ[unitTorusVolume] fun t => (P u) (f t) := Lp.coeFn_compMeasurePreserving (P u) hf
  have hd : (fun t => P u (f t)) =ᵐ[unitTorusVolume] fun t => ((u (f t) : ℝ) : ℂ) :=
    hf.quasiMeasurePreserving.ae (Complex.ofRealCLM.coeFn_compLpL (p := 2) u)
  apply Lp.ext
  filter_upwards [ha,hb,hc,hd] with t hA hB hC hD
  rw [hA,hB,hC,hD]

/-- The real rectangle-to-torus isometry preserves the previously used
complex rectangle chart after complexification. -/
theorem periodicRectangleRealIsometry_complexification {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : TorusReal) :
    realLpComplexification (MeasureOf x y) (periodicRectangleRealIsometry hx hy u) =
      rectangleIsometry hx hy (realLpComplexification unitTorusVolume u) := by
  let f := normalizedTorusPoint x y
  let hf := normalize_rectangle hx hy
  let P := realLpComplexification unitTorusVolume
  let Q := realLpComplexification (MeasureOf x y)
  let I := periodicRectangleRealIsometry hx hy
  let J := rectangleIsometry hx hy
  have ha : Q (I u) =ᵐ[MeasureOf x y] fun t => ((I u t : ℝ) : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (I u)
  have hb : I u =ᵐ[MeasureOf x y] fun t => u (f t) := Lp.coeFn_compMeasurePreserving u hf
  have hc : J (P u) =ᵐ[MeasureOf x y] fun t => (P u) (f t) := Lp.coeFn_compMeasurePreserving (P u) hf
  have hd : (fun t => P u (f t)) =ᵐ[MeasureOf x y] fun t => ((u (f t) : ℝ) : ℂ) :=
    hf.quasiMeasurePreserving.ae (Complex.ofRealCLM.coeFn_compLpL (p := 2) u)
  apply Lp.ext
  filter_upwards [ha,hb,hc,hd] with t hA hB hC hD
  rw [hA,hB,hC,hD]

/-- The original real rectangle translation has precisely the torus
Fourier representation established for complex fields. -/
theorem periodicRectangleRealTranslate_fourier_chart {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Torus) (u : R x y) :
    (rectangleIsometry hx hy).symm (realLpComplexification (MeasureOf x y) (periodicRectangleRealTranslate hx hy h u))
      = unitTorusTranslation h ((rectangleIsometry hx hy).symm (realLpComplexification (MeasureOf x y) u)) := by
  let I := periodicRectangleRealIsometry hx hy
  let J := rectangleIsometry hx hy
  let P := realLpComplexification (MeasureOf x y)
  let Q := realLpComplexification unitTorusVolume
  change J.symm (P (I (torusRealTranslate h (I.symm u)))) = _
  rw [periodicRectangleRealIsometry_complexification hx hy, J.symm_apply_apply, realLpComplexification_translate]
  have he : J (Q (I.symm u)) = P u := by
    rw [← periodicRectangleRealIsometry_complexification hx hy]
    exact congrArg P (I.apply_symm_apply u)
  rw [← he,J.symm_apply_apply]

theorem normalizedTorusPoint_add_rectangle (x y : ℝ) (z c : ℝ × ℝ) :
    normalizedTorusPoint x y (z+c) = normalizedTorusPoint x y z + normalizedTorusPoint x y c := by
  funext i
  fin_cases i <;> simp [normalizedTorusPoint,add_div]

/-- The real rectangle shift agrees with ordinary translation of every
continuous periodic representative. -/
theorem periodicRectangleRealTranslate_coeFn_of_periodic {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (u : R x y) (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hp : PeriodicXY f x y)
    (hu : u =ᵐ[MeasureOf x y] f) (c : ℝ × ℝ) :
    periodicRectangleRealTranslate hx hy (normalizedTorusPoint x y c) u =ᵐ[MeasureOf x y]
      fun z => f (z+c) := by
  let T := normalizedTorusPoint x y
  let I := periodicRectangleRealIsometry hx hy
  let h := T c
  obtain ⟨g,hg⟩ := periodic_test_descends x y hx hy f hf hp
  let v : TorusReal := ContinuousMap.toLp 2 unitTorusVolume ℝ g
  have hgv : v =ᵐ[unitTorusVolume] g := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusVolume g
  have hI : I v = u := by
    apply Lp.ext
    have h₀ : I v =ᵐ[MeasureOf x y] fun z => v (T z) :=
      Lp.coeFn_compMeasurePreserving v (normalize_rectangle hx hy)
    filter_upwards [h₀, (normalize_rectangle hx hy).quasiMeasurePreserving.ae hgv, hu] with z hz hv hu'
    change v (T z) = g (T z) at hv
    rw [hz,hv,hg,hu']
  let w := torusRealTranslate h v
  have h₁ : w =ᵐ[unitTorusVolume] fun t => v (t+h) :=
    Lp.coeFn_compMeasurePreserving v (measurePreserving_unitTorus_add h)
  have h₂ : (fun t => v (t+h)) =ᵐ[unitTorusVolume] fun t => g (t+h) :=
    (measurePreserving_unitTorus_add h).quasiMeasurePreserving.ae hgv
  have h₃ : I w =ᵐ[MeasureOf x y] fun z => w (T z) :=
    Lp.coeFn_compMeasurePreserving w (normalize_rectangle hx hy)
  have he : periodicRectangleRealTranslate hx hy h u = I w := by
    change I (torusRealTranslate h (I.symm u)) = I w
    rw [← hI, I.symm_apply_apply]
  rw [he]
  filter_upwards [h₃, (normalize_rectangle hx hy).quasiMeasurePreserving.ae (h₁.trans h₂)] with z hz hw
  change w (T z) = g (T z + h) at hw
  rw [hz,hw,← normalizedTorusPoint_add_rectangle,hg]

end
end DufetelleMath.MathematicalFinance
