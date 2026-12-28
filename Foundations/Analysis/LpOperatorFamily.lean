/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Multiplication by a measurable, essentially bounded family of operators. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace DufetelleMath.Analysis

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memLp_apply_operator (A : α → E →L[ℝ] F)
    (hA : AEStronglyMeasurable A μ) {C : ℝ≥0} (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) (u : Lp E p μ) :
    MemLp (fun a => A a (u a)) p μ := by
  have meas : AEStronglyMeasurable (fun a => A a (u a)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable u))
  refine ((Lp.memLp u).norm.const_mul (C : ℝ)).mono' meas ?_
  filter_upwards [hC] with a ha
  exact ((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [Fact (1 ≤ p)] in
private theorem norm_toLp_le_of_bound (f : α → F) (hf : MemLp f p μ) (u : Lp E p μ) (C : ℝ≥0)
    (hC : ∀ᵐ a ∂μ, ‖f a‖ ≤ (C : ℝ) * ‖u a‖) : ‖hf.toLp f‖ ≤ (C : ℝ) * ‖u‖ := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable hC p
  have ht : ENNReal.ofReal (C : ℝ) * eLpNorm u p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  have real := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal C.coe_nonneg, ← Lp.norm_def] at real
  rwa [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hf)]

/-- A measurable family of continuous linear maps with an essential bound
acts as a continuous linear map on the Bochner space. -/
noncomputable def lpOperatorFamily (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) : Lp E p μ →L[ℝ] Lp F p μ := by
  let Au (u : Lp E p μ) := (memLp_apply_operator A hA hC u).toLp (fun a => A a (u a))
  have ae (u : Lp E p μ) : Au u =ᵐ[μ] fun a => A a (u a) := MemLp.coeFn_toLp _
  let L : Lp E p μ →ₗ[ℝ] Lp F p μ :=
    { toFun := Au
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [ae (u + v), ae u, ae v, Lp.coeFn_add u v, Lp.coeFn_add (Au u) (Au v)] with a h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,map_add]
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [ae (r • u), ae u, Lp.coeFn_smul r u, Lp.coeFn_smul r (Au u)] with a h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,map_smul] }
  refine L.mkContinuous C fun u => norm_toLp_le_of_bound _ (memLp_apply_operator A hA hC u) u C ?_
  filter_upwards [hC] with a ha
  exact ((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

/-- Pointwise evaluation represents the induced Bochner-space operator. -/
theorem lpOperatorFamily_coe (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) (u : Lp E p μ) :
    lpOperatorFamily A hA C hC u =ᵐ[μ] fun a => A a (u a) :=
  MemLp.coeFn_toLp (memLp_apply_operator A hA hC u)

/-- Essential uniform differences bound the operator norm of the induced difference. -/
theorem norm_lpOperatorFamily_sub_le (A B : α → E →L[ℝ] F)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ) (C D K : ℝ≥0)
    (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) (hD : ∀ᵐ a ∂μ, ‖B a‖ ≤ D) (hK : ∀ᵐ a ∂μ, ‖A a - B a‖ ≤ K) :
    ‖(lpOperatorFamily A hA C hC : Lp E p μ →L[ℝ] Lp F p μ) - lpOperatorFamily B hB D hD‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun u => ?_
  let X : Lp F p μ := lpOperatorFamily A hA C hC u
  let Y : Lp F p μ := lpOperatorFamily B hB D hD u
  let Z := X - Y
  change ‖Z‖ ≤ (K : ℝ) * ‖u‖
  have hZu : ∀ᵐ a ∂μ, ‖Z a‖ ≤ (K : ℝ) * ‖u a‖ := by
    filter_upwards [lpOperatorFamily_coe A hA C hC u, lpOperatorFamily_coe B hB D hD u,
      Lp.coeFn_sub X Y, hK] with a ha hb hab hk
    change ‖(X - Y) a‖ ≤ (K : ℝ) * ‖u a‖
    rw [hab]
    change ‖X a - Y a‖ ≤ (K : ℝ) * ‖u a‖
    rw [show X a = A a (u a) from ha, show Y a = B a (u a) from hb, ← sub_apply]
    exact ((A a - B a).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h := norm_toLp_le_of_bound Z (Lp.memLp Z) u K hZu
  rwa [Lp.toLp_coeFn] at h

/-- Multiplication by a constant family is the pointwise lift of its single map. -/
theorem lpOperatorFamily_const (A : E →L[ℝ] F) (C : ℝ≥0) (hC : ‖A‖ ≤ C) :
    lpOperatorFamily (μ := μ) (p := p) (fun _ => A) aestronglyMeasurable_const C (ae_of_all _ fun _ => hC) =
      A.compLpL p μ := by
  ext1 u
  apply Lp.ext
  filter_upwards [lpOperatorFamily_coe (fun _ => A) aestronglyMeasurable_const C
    (ae_of_all _ fun _ => hC) u, A.coeFn_compLpL u] with a ha hb
  exact ha.trans hb.symm

end DufetelleMath.Analysis
