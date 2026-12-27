/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOperatorFamily

/-! A difference estimate for translated sources in a Bochner space. -/

open Filter MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The source difference after transposition is controlled by the
translated input difference and the change of the source operator family. -/
theorem norm_lpOperatorFamily_transposed_sub_apply_le
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (A B : α → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) (C D K : ℝ≥0)
    (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) (hD : ∀ᵐ a ∂μ, ‖B a‖ ≤ D)
    (hK : ∀ᵐ a ∂μ, ‖B a-A a‖ ≤ K) (he : ∀ᵐ a ∂μ, Q.comp (A a) = (B a).comp P)
    (u : Lp X p μ) :
    let F := lpOperatorFamily A hA C hC u
    ‖Q.compLpL p μ F-F‖ ≤ (D : ℝ)*‖P.compLpL p μ u-u‖+K*‖u‖ := by
  intro F
  let U := P.compLpL p μ u
  let A₀ := lpOperatorFamily (p := p) A hA C hC
  let B₀ := lpOperatorFamily (p := p) B hB D hD
  have ht : Q.compLpL p μ F = B₀ U := by
    apply Lp.ext
    filter_upwards [Q.coeFn_compLpL F,P.coeFn_compLpL u,lpOperatorFamily_coe A hA C hC u,
      lpOperatorFamily_coe B hB D hD U,he] with a hq hp ha hb hs
    change U a = _ at hp
    change F a = _ at ha
    change B₀ U a = _ at hb
    rw [hq,hb,hp,ha]
    exact DFunLike.congr_fun hs _
  have hB₀ (v : Lp X p μ) : ‖B₀ v‖ ≤ D*‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [lpOperatorFamily_coe B hB D hD v,hD] with a ha hb
    change B₀ v a = _ at ha
    rw [ha]
    exact ((B a).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hDiff : ‖B₀-A₀‖ ≤ K := norm_lpOperatorFamily_sub_le B A hB hA D C K hD hC hK
  have hSplit : B₀ U-F = B₀ (U-u)+(B₀-A₀) u := by
    change B₀ U-A₀ u = _
    rw [map_sub,sub_apply]
    abel
  rw [ht,hSplit]
  exact (norm_add_le _ _).trans
    (add_le_add (hB₀ _) (((B₀-A₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))))

end DufetelleMath.Analysis
