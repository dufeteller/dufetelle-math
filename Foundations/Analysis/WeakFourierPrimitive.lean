/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Passing from mode equations to the weak equation in the Hilbert space. -/

open MeasureTheory intervalIntegral
open scoped InnerProductSpace ComplexConjugate

namespace DufetelleMath.Analysis

/-- The diagonal equations of a divergence current give the integrated weak
identity against any test with matching spectral gradient coordinates. -/
theorem weak_pairing_of_fourier_primitives {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (u w x y : H) (F J K : ℝ → H) (t : ℝ) (c d : ι → ℂ)
    (hc : ∀ i, conj (c i) = -c i) (hd : ∀ i, conj (d i) = -d i)
    (hx : ∀ i, ⟪b i,x⟫_ℂ = c i * ⟪b i,w⟫_ℂ) (hy : ∀ i, ⟪b i,y⟫_ℂ = d i * ⟪b i,w⟫_ℂ)
    (hF : IntervalIntegrable F volume 0 t) (hJ : IntervalIntegrable J volume 0 t)
    (hK : IntervalIntegrable K volume 0 t)
    (he : ∀ i, ⟪b i,u⟫_ℂ = ∫ s in 0..t, ⟪b i,F s⟫_ℂ + c i * ⟪b i,J s⟫_ℂ + d i * ⟪b i,K s⟫_ℂ) :
    ⟪w,u⟫_ℂ = ∫ s in 0..t, ⟪w,F s⟫_ℂ - ⟪x,J s⟫_ℂ - ⟪y,K s⟫_ℂ := by
  let Z := ∫ s in 0..t, F s
  let P := ∫ s in 0..t, J s
  let Q := ∫ s in 0..t, K s
  have commute (a : H) (v : ℝ → H) (hv : IntervalIntegrable v volume 0 t) :
      (∫ s in 0..t, ⟪a,v s⟫_ℂ) = ⟪a,∫ s in 0..t, v s⟫_ℂ :=
    (innerSL ℂ a).intervalIntegral_comp_comm hv
  have split (i : ι) : ⟪b i,u⟫_ℂ = ⟪b i,Z⟫_ℂ + c i * ⟪b i,P⟫_ℂ + d i * ⟪b i,Q⟫_ℂ := by
    have int (v : ℝ → H) (hv : IntervalIntegrable v volume 0 t) :
        IntervalIntegrable (fun s => ⟪b i,v s⟫_ℂ) volume 0 t :=
      ⟨(innerSL ℂ (b i)).integrable_comp hv.1, (innerSL ℂ (b i)).integrable_comp hv.2⟩
    rw [he i, intervalIntegral.integral_add ((int F hF).add ((int J hJ).const_mul _))
      ((int K hK).const_mul _), intervalIntegral.integral_add (int F hF) ((int J hJ).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      commute (b i) F hF, commute (b i) J hJ, commute (b i) K hK]
  have hsum : ⟪w,u⟫_ℂ = ⟪w,Z⟫_ℂ - ⟪x,P⟫_ℂ - ⟪y,Q⟫_ℂ := by
    apply (b.hasSum_inner_mul_inner w u).unique
    apply (((b.hasSum_inner_mul_inner w Z).sub (b.hasSum_inner_mul_inner x P)).sub
      (b.hasSum_inner_mul_inner y Q)).congr_fun
    intro i
    change ⟪w,b i⟫_ℂ * ⟪b i,u⟫_ℂ =
      ⟪w,b i⟫_ℂ * ⟪b i,Z⟫_ℂ - ⟪x,b i⟫_ℂ * ⟪b i,P⟫_ℂ - ⟪y,b i⟫_ℂ * ⟪b i,Q⟫_ℂ
    have sx : ⟪x,b i⟫_ℂ = -c i * ⟪w,b i⟫_ℂ := by
      rw [← inner_conj_symm x (b i), hx i, map_mul, hc i, inner_conj_symm]
    have sy : ⟪y,b i⟫_ℂ = -d i * ⟪w,b i⟫_ℂ := by
      rw [← inner_conj_symm y (b i), hy i, map_mul, hd i, inner_conj_symm]
    rw [split i, sx, sy]
    ring
  have int (a : H) (v : ℝ → H) (hv : IntervalIntegrable v volume 0 t) :
      IntervalIntegrable (fun s => ⟪a,v s⟫_ℂ) volume 0 t :=
    ⟨(innerSL ℂ a).integrable_comp hv.1, (innerSL ℂ a).integrable_comp hv.2⟩
  rw [hsum, intervalIntegral.integral_sub ((int w F hF).sub (int x J hJ)) (int y K hK),
    intervalIntegral.integral_sub (int w F hF) (int x J hJ),
    commute w F hF, commute x J hJ, commute y K hK]

end DufetelleMath.Analysis
