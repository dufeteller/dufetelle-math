/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.BanachNormalizedNonlinearSource
import Foundations.Analysis.ComplexifiedBinomial

/-! Compatibility of the complex recalibration source with its real restriction. -/

open scoped Ring

namespace DufetelleMath.MathematicalFinance.BanachLSV

open Analysis Analysis.Complexification

variable {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem ofReal_normalizedPriceCoefficients (c sqrtc : A) (x : Fin 4 → A)
    (hx : ∀ i, ‖x i‖ < 1) :
    let C := normalizedPriceCoefficients (𝕂 := ℝ) c sqrtc x
    normalizedPriceCoefficients (𝕂 := ℂ) (ofReal c) (ofReal sqrtc) (fun i => ofReal (x i)) =
      (ofReal C.1, ofReal C.2) := by
  intro C
  let ι := ofRealAlgHom (A := A)
  have huv : ‖-(x 3)‖ < 1 := by rw [norm_neg]; exact hx 3
  have hu : IsUnit (1 + x 3) := by
    rw [← sub_neg_eq_add]
    exact (Units.oneSub (-(x 3)) huv).isUnit
  have hi : (1 + ι (x 3))⁻¹ʳ = ι ((1 + x 3)⁻¹ʳ) := by
    rw [← map_one ι, ← map_add]
    exact (ofReal_inverse_of_isUnit _ hu).symm
  have hs (i : Fin 4) : sqrtOneAdd (𝕂 := ℂ) (ι (x i)) = ι (sqrtOneAdd (𝕂 := ℝ) (x i)) :=
    (ofReal_banachBinomialSeries_sum (1/2) (by norm_num) (x i) (hx i)).symm
  have ht : invSqrtOneAdd (𝕂 := ℂ) (ι (x 3)) = ι (invSqrtOneAdd (𝕂 := ℝ) (x 3)) :=
    (ofReal_banachBinomialSeries_sum (-(1 : ℝ)/2) (by norm_num) (x 3) (hx 3)).symm
  apply Prod.ext
  · change ι c * ((1 + ι (x 0)) * (1 + ι (x 1)) * (1 + ι (x 2)) * (1 + ι (x 3))⁻¹ʳ) =
      ι (c * ((1 + x 0) * (1 + x 1) * (1 + x 2) * (1 + x 3)⁻¹ʳ))
    rw [hi]
    simp only [map_mul, map_add, map_one]
  · change ι sqrtc * (sqrtOneAdd (𝕂 := ℂ) (ι (x 0)) * sqrtOneAdd (𝕂 := ℂ) (ι (x 1)) *
      sqrtOneAdd (𝕂 := ℂ) (ι (x 2)) * invSqrtOneAdd (𝕂 := ℂ) (ι (x 3))) =
        ι (sqrtc * (sqrtOneAdd (𝕂 := ℝ) (x 0) * sqrtOneAdd (𝕂 := ℝ) (x 1) *
          sqrtOneAdd (𝕂 := ℝ) (x 2) * invSqrtOneAdd (𝕂 := ℝ) (x 3)))
    simp only [hs, ht, map_mul]

/-- On real inputs in the unit ball of relative perturbations, the complex source equals the
isometric image of the real source. -/
theorem normalizedNonlinearSource_complex_ofReal (D : Fin 4 → A →L[ℝ] V)
    (p ρ η b c sqrtc : A) (x : Fin 4 → A) (hx : ∀ i, ‖x i‖ < 1) :
    normalizedNonlinearSource (fun i => extend (D i)) (ofReal p) (ofReal ρ)
      (ofReal η) (ofReal b) (ofReal c) (ofReal sqrtc) (fun i => ofReal (x i)) =
    ofReal (normalizedNonlinearSource D p ρ η b c sqrtc x) := by
  unfold normalizedNonlinearSource
  rw [ofReal_normalizedPriceCoefficients c sqrtc x hx]
  let C := normalizedPriceCoefficients (𝕂 := ℝ) c sqrtc x
  let ι := ofRealAlgHom (A := A)
  change extend (D 0) (ι C.1 * ι p) + extend (D 1) (ι ρ * ι η * ι C.2 * ι p) +
    extend (D 2) ((ι η)^2 * ι p) - extend (D 3) (ι b * ι p) =
    ofReal (D 0 (C.1 * p) + D 1 (ρ * η * C.2 * p) + D 2 (η^2 * p) - D 3 (b*p))
  simp only [← map_mul, ← map_pow]
  simp only [ι, ofRealAlgHom_apply, extend_ofReal, ofReal.map_add, ofReal.map_sub]

omit [CompleteSpace A] in
private theorem relativePriceIncrements_complex_ofReal (P : A →L[ℝ] A)
    (p v inva invv invq invA dp da dv : A) :
    relativePriceIncrements (extend P) (ofReal p) (ofReal v) (ofReal inva) (ofReal invv)
      (ofReal invq) (ofReal invA) (ofReal dp) (ofReal da) (ofReal dv) =
    fun i => ofReal (relativePriceIncrements P p v inva invv invq invA dp da dv i) := by
  let ι := ofRealAlgHom (A := A)
  funext i
  fin_cases i
  · exact (map_mul ι _ _).symm
  · exact (map_mul ι _ _).symm
  · change extend P (ofReal dp) * ι invq = ι (P dp * invq)
    rw [extend_ofReal, map_mul]
    rfl
  · change (extend P ((ι v + ι dv) * (ι p + ι dp)) - extend P (ι v * ι p)) * ι invA =
      ι ((P ((v+dv)*(p+dp)) - P (v*p)) * invA)
    have hact (q : A) : extend P (ι q) = ι (P q) := extend_ofReal P q
    simp only [← map_add, ← map_mul, hact, ← map_sub]

/-- The extension of the data-radius source agrees with the real source on embedded increments. -/
theorem sourceOnIncrements_complex_ofReal (P : A →L[ℝ] A) (D : Fin 4 → A →L[ℝ] V)
    (p v ρ η b c sqrtc inva invv invq invA : A) (d : Fin 6 → A)
    (hx : ∀ i, ‖relativePriceIncrements P p v inva invv invq invA (d 0) (d 1) (d 2) i‖ < 1) :
    sourceOnIncrements (extend P) (fun i => extend (D i)) (ofReal p) (ofReal v) (ofReal ρ)
      (ofReal η) (ofReal b) (ofReal c) (ofReal sqrtc) (ofReal inva) (ofReal invv) (ofReal invq)
      (ofReal invA) (fun i => ofReal (d i)) =
    ofReal (sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA d) := by
  unfold sourceOnIncrements
  rw [relativePriceIncrements_complex_ofReal P]
  simp only [← ofReal.map_add]
  exact normalizedNonlinearSource_complex_ofReal D _ _ _ _ c sqrtc _ hx

end DufetelleMath.MathematicalFinance.BanachLSV
