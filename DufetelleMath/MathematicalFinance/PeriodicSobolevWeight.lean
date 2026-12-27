/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSmoothSobolev
import Foundations.Analysis.LpBoundedMultiplier
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Multiplication by a smooth weight on a periodic Sobolev graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

variable {Lx Ly : ℝ}

local notation "X" => PeriodicRectangleL2 Lx Ly
local notation "H" => periodicSobolevH1 Lx Ly
private abbrev Plane := ℝ × ℝ
private abbrev Weight := BoundedContinuousFunction Plane ℝ
local notation "μ" => Measure.prod (cellMeasure Lx) (cellMeasure Ly)

private def weightJet (a ax ay : Weight) : (X × X × X) →L[ℝ] (X × X × X) :=
  let v := ContinuousLinearMap.fst ℝ X (X × X)
  let tail := ContinuousLinearMap.snd ℝ X (X × X)
  let dx := (ContinuousLinearMap.fst ℝ X X).comp tail
  let dy := (ContinuousLinearMap.snd ℝ X X).comp tail
  let M : Weight → X →L[ℝ] X := Analysis.lpBoundedMultiplier
  ((M a).comp v).prod (((M ax).comp v + (M a).comp dx).prod
    ((M ay).comp v + (M a).comp dy))

private theorem weightJet_on_smooth (a ax ay : Weight) (g v : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) :
    weightJet a ax ay (smoothPeriodicSobolevLinearJet Lx Ly v).val =
      (smoothPeriodicSobolevTest (fun z => g.val z * v.val z) (g.prop.1.mul v.prop.1)
        (g.prop.2.mul v.prop.2)).val := by
  let V := (smoothPeriodicSobolevLinearJet Lx Ly v).val
  let f (z : Plane) := g.val z * v.val z
  let sf : ContDiff ℝ ∞ f := g.prop.1.mul v.prop.1
  let W := (smoothPeriodicSobolevTest f sf (g.prop.2.mul v.prop.2)).val
  let M : Weight → X →L[ℝ] X := Analysis.lpBoundedMultiplier
  have v0 : V.1 =ᵐ[μ] v.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly v.prop.1.continuous)
  have vx : V.2.1 =ᵐ[μ] partialX v.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly (smooth_partialX _ v.prop.1).continuous)
  have vy : V.2.2 =ᵐ[μ] partialY v.val :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly (smooth_partialY _ v.prop.1).continuous)
  have w0 : W.1 =ᵐ[μ] f :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly sf.continuous)
  have wx : W.2.1 =ᵐ[μ] partialX f :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly (smooth_partialX _ sf).continuous)
  have wy : W.2.2 =ᵐ[μ] partialY f :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle Lx Ly (smooth_partialY _ sf).continuous)
  have eval (c : Weight) (q : X) (c₀ q₀ : Plane → ℝ) (hc : (c : Plane → ℝ) =ᵐ[μ] c₀)
      (hq : q =ᵐ[μ] q₀) : M c q =ᵐ[μ] fun z => c₀ z * q₀ z :=
    (Analysis.lpBoundedMultiplier_coe c q).trans (hc.mul hq)
  change (M a V.1, M ax V.1 + M a V.2.1, M ay V.1 + M a V.2.2) = W
  refine Prod.ext (Lp.ext ((eval a _ _ _ ha v0).trans w0.symm))
    (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · refine (Lp.coeFn_add (M ax V.1) (M a V.2.1)).trans ?_
    have hf := (eval ax _ _ _ hx v0).add (eval a _ _ _ ha vx)
    refine hf.trans ?_
    filter_upwards [wx] with z hz
    rw [hz]
    exact ((smooth_slice_derivative_x f sf z.1 z.2).unique
      ((smooth_slice_derivative_x g.val g.prop.1 z.1 z.2).mul
        (smooth_slice_derivative_x v.val v.prop.1 z.1 z.2))).symm
  · refine (Lp.coeFn_add (M ay V.1) (M a V.2.2)).trans ?_
    have hf := (eval ay _ _ _ hy v0).add (eval a _ _ _ ha vy)
    refine hf.trans ?_
    filter_upwards [wy] with z hz
    rw [hz]
    exact ((smooth_slice_derivative_y f sf z.1 z.2).unique
      ((smooth_slice_derivative_y g.val g.prop.1 z.1 z.2).mul
        (smooth_slice_derivative_y v.val v.prop.1 z.1 z.2))).symm

/-- Bounded multiplication by a smooth periodic weight on the real Sobolev
graph. The bounded representatives of the weight and both derivatives are
required to agree only almost everywhere on the periodic cell. -/
def periodicSobolevWeight (a ax ay : Weight) (g : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) : H →L[ℝ] H :=
  let j := smoothPeriodicSobolevLinearJet Lx Ly
  let A := (weightJet a ax ay).comp (periodicSobolevH1 Lx Ly).subtypeL
  A.codRestrict _ (fun u => by
    have hc : IsClosed (periodicSobolevH1 Lx Ly : Set (X × X × X)) :=
      Submodule.isClosed_topologicalClosure _
    refine (denseRange_smoothPeriodicSobolevLinearJet Lx Ly).induction_on u
      (hc.preimage A.continuous) fun v => ?_
    change weightJet a ax ay (j v).val ∈ periodicSobolevH1 Lx Ly
    rw [weightJet_on_smooth a ax ay g v ha hx hy]
    exact (smoothPeriodicSobolevTest _ (g.prop.1.mul v.prop.1) (g.prop.2.mul v.prop.2)).prop)

/-- Multiplication on H¹ agrees with multiplication of the smooth tests. -/
theorem periodicSobolevWeight_on_smooth (a ax ay : Weight) (g v : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) :
    periodicSobolevWeight a ax ay g ha hx hy (smoothPeriodicSobolevLinearJet Lx Ly v) =
      smoothPeriodicSobolevTest (fun z => g.val z * v.val z) (g.prop.1.mul v.prop.1)
        (g.prop.2.mul v.prop.2) :=
  Subtype.ext (weightJet_on_smooth a ax ay g v ha hx hy)

/-- On all of H¹ the value coordinate of the weighted test is multiplication
of the value coordinate by the same weight. -/
theorem periodicSobolevWeight_value (a ax ay : Weight) (g : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) (u : H) :
    (periodicSobolevWeight a ax ay g ha hx hy u).val.1 =
      Analysis.lpBoundedMultiplier a u.val.1 := rfl


/-- Two times the maximum of the coefficient norms bounds the weighted
test in the Sobolev graph norm. The derivative coordinates each contain
two terms from the product rule. -/
theorem norm_periodicSobolevWeight_le (a ax ay : Weight) (g : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) :
    ‖periodicSobolevWeight a ax ay g ha hx hy‖ ≤ 2 * max ‖a‖ (max ‖ax‖ ‖ay‖) := by
  let W := max ‖a‖ (max ‖ax‖ ‖ay‖)
  have hW : 0 ≤ W := (norm_nonneg a).trans (le_max_left _ _)
  let M : Weight → X →L[ℝ] X := Analysis.lpBoundedMultiplier
  have nM (b : Weight) : ‖M b‖ ≤ ‖b‖ := by
    dsimp only [M, Analysis.lpBoundedMultiplier, Analysis.lpOperatorFamily]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hW) fun u => ?_
  have hU₀ : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
  have hUx : ‖u.val.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hUy : ‖u.val.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  have est (b : Weight) (hb : ‖b‖ ≤ W) (f : X) (hf : ‖f‖ ≤ ‖u‖) :
      ‖M b f‖ ≤ W * ‖u‖ := by
    exact ((M b).le_opNorm f).trans (mul_le_mul ((nM b).trans hb) hf (norm_nonneg _) hW)
  have ha₁ : ‖a‖ ≤ W := le_max_left _ _
  have hax : ‖ax‖ ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hay : ‖ay‖ ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  change max ‖M a u.val.1‖
    (max ‖M ax u.val.1 + M a u.val.2.1‖ ‖M ay u.val.1 + M a u.val.2.2‖) ≤ 2 * W * ‖u‖
  have sum : W * ‖u‖ + W * ‖u‖ = 2 * W * ‖u‖ := by ring
  refine max_le ((est a ha₁ _ hU₀).trans (by rw [← sum]; exact le_add_of_nonneg_right (mul_nonneg hW (norm_nonneg _)))) (max_le ?_ ?_)
  · exact (norm_add_le _ _).trans ((add_le_add (est ax hax _ hU₀) (est a ha₁ _ hUx)).trans_eq sum)
  · exact (norm_add_le _ _).trans ((add_le_add (est ay hay _ hU₀) (est a ha₁ _ hUy)).trans_eq sum)

/-- Continuity of the weight and both derivative coefficients in the
supremum norm gives continuity of the H¹ multipliers in operator norm. -/
theorem continuous_periodicSobolevWeight {P : Type*} [TopologicalSpace P]
    (a ax ay : P → Weight) (ca : Continuous a) (cx : Continuous ax) (cy : Continuous ay)
    (g : P → smoothPeriodicFunctions Lx Ly)
    (ha : ∀ p, (a p : Plane → ℝ) =ᵐ[μ] (g p).val)
    (hx : ∀ p, (ax p : Plane → ℝ) =ᵐ[μ] partialX (g p).val)
    (hy : ∀ p, (ay p : Plane → ℝ) =ᵐ[μ] partialY (g p).val) :
    Continuous (fun p => periodicSobolevWeight (a p) (ax p) (ay p) (g p) (ha p) (hx p) (hy p)) := by
  let _ : NormedAddCommGroup (H →L[ℝ] H) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H H
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedAddCommGroup (H →L[ℝ] (X × X × X)) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H (X × X × X)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let post : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] (X × X × X)) :=
    (periodicSobolevH1 Lx Ly).subtypeₗᵢ.postcomp
  have hIso : Isometry (⇑post) := post.isometry
  have hpost : Topology.IsEmbedding (⇑post) := hIso.isEmbedding
  apply hpost.continuous_iff.mpr
  change Continuous (fun p => (weightJet (a p) (ax p) (ay p)).comp (periodicSobolevH1 Lx Ly).subtypeL)
  refine Continuous.clm_comp ?_ continuous_const
  let Ambient := X × X × X
  let v := ContinuousLinearMap.fst ℝ X (X × X)
  let tail := ContinuousLinearMap.snd ℝ X (X × X)
  let dx := (ContinuousLinearMap.fst ℝ X X).comp tail
  let dy := (ContinuousLinearMap.snd ℝ X X).comp tail
  let M : Weight → X →L[ℝ] X := Analysis.lpBoundedMultiplier
  have cM : Continuous M := Analysis.lipschitz_lpBoundedMultiplier.continuous
  let Cv (p : P) := (M (a p)).comp v
  let Cx (p : P) := (M (ax p)).comp v + (M (a p)).comp dx
  let Cy (p : P) := (M (ay p)).comp v + (M (a p)).comp dy
  have cV : Continuous Cv := (cM.comp ca).clm_comp continuous_const
  have cX : Continuous Cx :=
    ((cM.comp cx).clm_comp continuous_const).add ((cM.comp ca).clm_comp continuous_const)
  have cY : Continuous Cy :=
    ((cM.comp cy).clm_comp continuous_const).add ((cM.comp ca).clm_comp continuous_const)
  let prod₁ := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := Ambient) (F := X) (G := X) ℝ
  let prod₂ := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := Ambient) (F := X) (G := X × X) ℝ
  exact prod₂.continuous.comp (cV.prodMk (prod₁.continuous.comp (cX.prodMk cY)))

/-- The pivot-space pairing with a weighted Sobolev test is the integral
with the same scalar multiplier, also on the closed Sobolev graph. -/
theorem inner_periodicSobolevWeight_value (a ax ay : Weight) (g : smoothPeriodicFunctions Lx Ly)
    (ha : (a : Plane → ℝ) =ᵐ[μ] g.val) (hx : (ax : Plane → ℝ) =ᵐ[μ] partialX g.val)
    (hy : (ay : Plane → ℝ) =ᵐ[μ] partialY g.val) (u v : H) :
    ⟪u.val.1, (periodicSobolevWeight a ax ay g ha hx hy v).val.1⟫_ℝ =
      ∫ z, g.val z * (u.val.1 z * v.val.1 z) ∂μ := by
  rw [periodicSobolevWeight_value, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Analysis.lpBoundedMultiplier_coe a v.val.1, ha] with z h1 h2
  rw [Real.inner_apply, h1, h2]
  ring

end
end DufetelleMath.MathematicalFinance
