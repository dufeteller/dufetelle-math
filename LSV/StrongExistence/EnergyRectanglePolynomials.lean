/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyFourierProjection
import LSV.StrongExistence.Proposition157Divergence
import LSV.StrongExistence.RelativeFluxPairing

/-! Physical representatives and spatial derivatives of the finite
Fourier truncations used in the periodic energy equation. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff

noncomputable section

namespace LSV.CommonMarginal

/-- A finite Fourier polynomial in the physical coordinates of the cell. -/
def rectanglePolynomial (Lx Ly : ℝ) (s : Finset (Fin 2 → ℤ))
    (c : (Fin 2 → ℤ) → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, c n*character Lx Ly n z

theorem rectanglePolynomial_smooth_periodic {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    IsPeriodicTest Lx Ly (rectanglePolynomial Lx Ly s c) := by
  refine ⟨ContDiff.sum (fun n _ => contDiff_const.mul (character_test hx hy n).1),?_,?_⟩
  · intro y x
    exact Finset.sum_congr rfl (fun n _ => congrArg (c n*·) ((character_test hx hy n).2.1 y x))
  · intro x y
    exact Finset.sum_congr rfl (fun n _ => congrArg (c n*·) ((character_test hx hy n).2.2 x y))

theorem rectangle_basis_represents_character {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (n : Fin 2 → ℤ) : (rectangleFourierBasis hx hy n : ℝ × ℝ → ℂ)
      =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)] character Lx Ly n := by
  have hb : rectangleFourierBasis hx hy n =
      rectangleIsometry hx hy (UnitAddTorus.mFourierBasis n) := by classical rfl
  rw [hb]
  have h := Lp.coeFn_compMeasurePreserving (UnitAddTorus.mFourierBasis n) (normalize_rectangle hx hy)
  have he := (normalize_rectangle hx hy).quasiMeasurePreserving.ae (UnitAddTorus.coeFn_mFourierLp 2 n)
  filter_upwards [h,he] with z h h'
  exact h.trans (by simpa only [UnitAddTorus.coe_mFourierBasis,Function.comp_apply,character] using h')

theorem rectangle_modes_represent_polynomial {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    let b := rectangleFourierBasis hx hy
    (⇑(∑ n ∈ s, c n • b n) : ℝ × ℝ → ℂ) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      rectanglePolynomial Lx Ly s c := by
  intro b
  have h (n : Fin 2 → ℤ) : (c n • b n : RectangleState Lx Ly)
        =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)] fun z => c n*character Lx Ly n z := by
    refine (Lp.coeFn_smul _ _).trans ?_
    exact (rectangle_basis_represents_character hx hy n).mono (fun z hz => by
      change c n*b n z=c n*character Lx Ly n z
      rw [hz])
  filter_upwards [Lp.coeFn_finsetSum s (fun n => c n • b n),ae_all_iff.2 h] with z ez hz
  rw [ez, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun n _ => hz n)

theorem rectangle_real_modes_represent_polynomial {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    ⇑(Complex.reCLM.compLpL 2 ν (∑ n ∈ s, c n • b n)) =ᵐ[ν]
      fun z => (rectanglePolynomial Lx Ly s c z).re := by
  intro ν b
  refine (Complex.reCLM.coeFn_compLpL (∑ n ∈ s, c n • b n)).trans ?_
  exact (rectangle_modes_represent_polynomial hx hy s c).mono (fun z hz => congrArg Complex.re hz)

theorem rectangle_real_projection_represents_polynomial {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (u : RectangleState Lx Ly) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let b := rectangleFourierBasis hx hy
    ⇑(Complex.reCLM.compLpL 2 ν (hilbertPartialSum b s u)) =ᵐ[ν]
      fun z => (rectanglePolynomial Lx Ly s (fun n => ⟪b n,u⟫_ℂ) z).re := by
  intro ν b
  rw [hilbertPartialSum_apply]
  exact rectangle_real_modes_represent_polynomial hx hy s _

theorem rectanglePolynomial_real_smooth_periodic {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) :
    ContDiff ℝ ∞ (fun z => (rectanglePolynomial Lx Ly s c z).re) ∧
    PeriodicXY (fun z => (rectanglePolynomial Lx Ly s c z).re) Lx Ly := by
  obtain ⟨h,px,py⟩ := rectanglePolynomial_smooth_periodic hx hy s c
  exact ⟨Complex.reCLM.contDiff.comp h,fun y => (px y).comp Complex.re,fun x => (py x).comp Complex.re⟩

/-- Multiplication by the modal frequency differentiates the real
polynomial, in the price and factor coordinates respectively. -/
theorem rectanglePolynomial_real_derivatives {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (c : (Fin 2 → ℤ) → ℂ) (z : ℝ × ℝ) :
    let P := fun z => (rectanglePolynomial Lx Ly s c z).re
    let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
    let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
    partialX P z=(rectanglePolynomial Lx Ly s (fun n => (l n:ℂ)*Complex.I*c n) z).re ∧
    partialY P z=(rectanglePolynomial Lx Ly s (fun n => (m n:ℂ)*Complex.I*c n) z).re := by
  intro P l m
  have hP := (rectanglePolynomial_real_smooth_periodic hx hy s c).1.of_le (show (1:ℕ∞ω)≤∞ by simp)
  have dx (n : Fin 2 → ℤ) : HasDerivAt (fun x => character Lx Ly n (x,z.2))
      ((l n:ℂ)*Complex.I*character Lx Ly n z) z.1 := by
    have C : ContDiff ℝ ∞ (fun x => character Lx Ly n (x,z.2)) :=
      (character_test hx hy n).1.comp (contDiff_id.prodMk (contDiff_const (c := z.2)))
    have H := (C.differentiable (by simp) z.1).hasDerivAt
    change HasDerivAt _ (priceTestDerivative (character Lx Ly n) z) _ at H
    rwa [(character_derivatives n z).1] at H
  have dy (n : Fin 2 → ℤ) : HasDerivAt (fun y => character Lx Ly n (z.1,y))
      ((m n:ℂ)*Complex.I*character Lx Ly n z) z.2 := by
    have C : ContDiff ℝ ∞ (fun y => character Lx Ly n (z.1,y)) :=
      (character_test hx hy n).1.comp ((contDiff_const (c := z.1)).prodMk contDiff_id)
    have H := (C.differentiable (by simp) z.2).hasDerivAt
    change HasDerivAt _ (factorTestDerivative (character Lx Ly n) z) _ at H
    rwa [(character_derivatives n z).2] at H
  have x := HasDerivAt.fun_sum (u := s) (fun n _ => (dx n).const_mul (c n))
  have y := HasDerivAt.fun_sum (u := s) (fun n _ => (dy n).const_mul (c n))
  have x' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.1 x
  have y' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.2 y
  refine ⟨(hasDerivAt_partialX_slice_of_contDiff_one P hP z.1 z.2).unique x' |>.trans ?_,
    (hasDerivAt_partialY_slice_of_contDiff_one P hP z.1 z.2).unique y' |>.trans ?_⟩
  · exact congrArg Complex.re (Finset.sum_congr rfl (fun n _ => by ring))
  · exact congrArg Complex.re (Finset.sum_congr rfl (fun n _ => by ring))

end LSV.CommonMarginal
