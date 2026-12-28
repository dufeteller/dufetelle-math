/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TwoFixingGaussianStructuralSensitivity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.CondDistrib

/-! Disintegration of a jointly Gaussian two-fixing law using an
observation, a bridge, and an independent regression residual. -/

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

private theorem gaussian_scalar_indep_pair_of_covariance_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z U V : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (Z ω,(U ω,V ω))) μ)
    (hU : cov[Z,U; μ] = 0) (hV : cov[Z,V; μ] = 0) :
    IndepFun Z (fun ω => (U ω,V ω)) μ := by
  have := h.isProbabilityMeasure
  refine h.indepFun_of_covariance_strongDual (fun L₁ L₂ => ?_)
  have hLeft : L₁ ∘ Z = fun ω => L₁ 1 * Z ω := by
    funext ω
    calc
      L₁ (Z ω) = L₁ (Z ω • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = L₁ 1 * Z ω := by rw [map_smul,smul_eq_mul,mul_comm]
  have hRight : L₂ ∘ (fun ω => (U ω,V ω)) =
      (fun ω => L₂ (1,0)*U ω) + (fun ω => L₂ (0,1)*V ω) := by
    funext ω
    have h₁ : (U ω,V ω) = U ω • ((1,0):ℝ × ℝ) + V ω • ((0,1):ℝ × ℝ) := by simp
    rw [comp_apply,h₁,map_add,map_smul,map_smul]
    simp only [Pi.add_apply,smul_eq_mul]
    ring
  rw [hLeft,hRight,covariance_add_right (h.fst.memLp_two.const_mul _)
    (h.snd.fst.memLp_two.const_mul _) (h.snd.snd.memLp_two.const_mul _),
    covariance_const_mul_left,covariance_const_mul_left,covariance_const_mul_right,
    covariance_const_mul_right,hU,hV]
  simp

/-- A jointly Gaussian observation and two marks admit a product
representation by the observation, its first bridge residual, and a
second residual independent of both. The conditional regression slope
uses the Schur-complement variance of the first mark. -/
theorem twoFixing_gaussian_bridge_product_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Z X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (Z ω,(X ω,Y ω))) μ)
    (hZ : 0 < Var[Z; μ])
    (hU : 0 < Var[X; μ] - cov[X,Z; μ]^2/Var[Z; μ]) :
    let r := cov[X,Z; μ]/Var[Z; μ]
    let s := cov[Y,Z; μ]/Var[Z; μ]
    let U := fun ω => X ω-r*Z ω
    let slope := (cov[X,Y; μ]-cov[X,Z; μ]*cov[Y,Z; μ]/Var[Z; μ])/
      (Var[X; μ]-cov[X,Z; μ]^2/Var[Z; μ])
    let V := fun ω => Y ω-s*Z ω-slope*U ω
    μ.map (fun ω => (Z ω,(U ω,V ω))) =
      (μ.map Z).prod ((gaussianReal (∫ ω,U ω ∂μ) (Var[X; μ]-cov[X,Z; μ]^2/Var[Z; μ]).toNNReal).prod
        (μ.map V)) ∧
      (∀ ω, X ω = U ω + r*Z ω ∧ Y ω = slope*U ω + s*Z ω + V ω) := by
  intro r s U slope V
  have := h.isProbabilityMeasure
  have hZm := h.fst.memLp_two
  have hXm := h.snd.fst.memLp_two
  have hYm := h.snd.snd.memLp_two
  have hUm : MemLp U 2 μ := hXm.sub (hZm.const_mul r)
  let Y₀ := fun ω => Y ω-s*Z ω
  have hY₀m : MemLp Y₀ 2 μ := hYm.sub (hZm.const_mul s)
  have hVz : V = fun ω => Y₀ ω - slope*U ω := rfl
  have hUZ : cov[U,Z; μ] = 0 := by
    change cov[fun ω => X ω-r*Z ω,Z; μ] = _
    rw [covariance_fun_sub_left hXm (hZm.const_mul r) hZm,covariance_const_mul_left,
      covariance_self hZm.aemeasurable]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hZ.ne',sub_self]
  have hY₀Z : cov[Y₀,Z; μ] = 0 := by
    change cov[fun ω => Y ω-s*Z ω,Z; μ] = _
    rw [covariance_fun_sub_left hYm (hZm.const_mul s) hZm,covariance_const_mul_left,
      covariance_self hZm.aemeasurable]
    dsimp only [s]
    rw [div_mul_cancel₀ _ hZ.ne',sub_self]
  have hVZ : cov[V,Z; μ] = 0 := by
    rw [hVz,covariance_fun_sub_left hY₀m (hUm.const_mul slope) hZm,covariance_const_mul_left,hY₀Z,hUZ]
    ring
  have hUU : cov[U,U; μ] = Var[X; μ]-cov[X,Z; μ]^2/Var[Z; μ] := by
    calc
      _ = cov[U,X; μ] := by
        conv_lhs => arg 2; change fun ω => X ω-r*Z ω
        rw [covariance_fun_sub_right hUm hXm (hZm.const_mul r),covariance_const_mul_right,hUZ]
        ring
      _ = _ := by
        change cov[fun ω => X ω-r*Z ω,X; μ] = _
        rw [covariance_fun_sub_left hXm (hZm.const_mul r) hXm,covariance_const_mul_left,
          covariance_self hXm.aemeasurable,covariance_comm Z X]
        dsimp only [r]
        ring
  have hUY₀ : cov[U,Y₀; μ] = cov[X,Y; μ]-cov[X,Z; μ]*cov[Y,Z; μ]/Var[Z; μ] := by
    change cov[U,fun ω => Y ω-s*Z ω; μ] = _
    rw [covariance_fun_sub_right hUm hYm (hZm.const_mul s),covariance_const_mul_right,hUZ]
    change cov[fun ω => X ω-r*Z ω,Y; μ]-s*0 = _
    rw [covariance_fun_sub_left hXm (hZm.const_mul r) hYm,covariance_const_mul_left,covariance_comm Z Y]
    dsimp only [r]
    ring
  have hUV : cov[U,V; μ] = 0 := by
    rw [hVz,covariance_fun_sub_right hUm hY₀m (hUm.const_mul slope),covariance_const_mul_right,hUU,hUY₀]
    dsimp only [slope]
    rw [div_mul_cancel₀ _ hU.ne',sub_self]
  let fst : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let snd : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let trd : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let u := snd-r • fst
  let v := trd-s • fst-slope • u
  have hGauss : HasGaussianLaw (fun ω => (Z ω,(U ω,V ω))) μ := h.map (fst.prod (u.prod v))
  have hI₁ := gaussian_scalar_indep_pair_of_covariance_zero hGauss
    ((covariance_comm Z U).trans hUZ) ((covariance_comm Z V).trans hVZ)
  have hI₂ := hGauss.snd.indepFun_of_covariance_eq_zero hUV
  have hVar : Var[U; μ] = Var[X; μ]-cov[X,Z; μ]^2/Var[Z; μ] :=
    (covariance_self hUm.aemeasurable).symm.trans hUU
  refine ⟨?_,fun ω => ⟨by dsimp only [U]; ring,by dsimp only [V]; ring⟩⟩
  rw [hI₁.map_prod_eq_prod_map_map hGauss.fst.aemeasurable hGauss.snd.aemeasurable,
    hI₂.map_prod_eq_prod_map_map hGauss.snd.fst.aemeasurable hGauss.snd.snd.aemeasurable,
    hGauss.snd.fst.map_eq_gaussianReal,hVar]

/-- A measurable transformation of an independent residual gives the
conditional law by pushing that residual's law forward at the observed
value. -/
theorem twoFixing_condDistrib_of_product_residual
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {R : Ω → ℝ × ℝ} {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hZ : AEMeasurable Z μ) (hR : AEMeasurable R μ) (hF : Measurable F)
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hLaw : μ.map (fun ω => (Z ω,R ω)) = (μ.map Z).prod ν) :
    ∀ᵐ z ∂μ.map Z, condDistrib (fun ω => F (Z ω,R ω)) Z μ z =
      ν.map (fun p => F (z,p)) := by
  let κ : Kernel ℝ (ℝ × ℝ) := (Kernel.id ×ₖ Kernel.const ℝ ν).map F
  have hκ (z : ℝ) : κ z = ν.map (fun p => F (z,p)) := by
    dsimp only [κ]
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hF (measurable_prodMk_left)]
    rfl
  let mapWithObs := fun p : ℝ × (ℝ × ℝ) => (p.1,F p)
  have hM : Measurable mapWithObs := measurable_fst.prodMk hF
  have hPair : μ.map (fun ω => (Z ω,F (Z ω,R ω))) = μ.map Z ⊗ₘ κ := by
    have hFirst : μ.map (fun ω => (Z ω,F (Z ω,R ω))) = ((μ.map Z).prod ν).map mapWithObs := by
      rw [← hLaw,AEMeasurable.map_map_of_aemeasurable hM.aemeasurable (hZ.prodMk hR)]
      rfl
    rw [hFirst]
    ext s hs
    rw [Measure.map_apply hM hs,Measure.prod_apply (hM hs),Measure.compProd_apply hs]
    apply lintegral_congr
    intro z
    have hFz : Measurable (fun p : ℝ × ℝ => F (z,p)) := hF.comp measurable_prodMk_left
    rw [hκ,Measure.map_apply hFz (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hZ
    (hF.aemeasurable.comp_aemeasurable (hZ.prodMk hR)) hPair] with z hz
  exact hz.trans (hκ z)

/-- The conditional covariance of the two increasing marks is positive
almost everywhere under a jointly Gaussian law with positive bridge
variance and positive Schur-complement cross covariance. -/
theorem twoFixing_gaussian_condDistrib_covariance_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Z X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (Z ω,(X ω,Y ω))) μ)
    (hZ : 0 < Var[Z; μ])
    (hU : 0 < Var[X; μ] - cov[X,Z; μ]^2/Var[Z; μ])
    (hXY : 0 < cov[X,Y; μ] - cov[X,Z; μ]*cov[Y,Z; μ]/Var[Z; μ])
    {g b : ℝ → ℝ} (hg : StrictMono g) (hb : StrictMono b) {G B : ℝ}
    (hG : ∀ x, |g x| ≤ G) (hB : ∀ x, |b x| ≤ B) :
    ∀ᵐ z ∂μ.map Z, 0 < cov[g ∘ Prod.fst,b ∘ Prod.snd; condDistrib (fun ω => (X ω,Y ω)) Z μ z] := by
  let r := cov[X,Z; μ]/Var[Z; μ]
  let s := cov[Y,Z; μ]/Var[Z; μ]
  let U := fun ω => X ω-r*Z ω
  let d := Var[X; μ]-cov[X,Z; μ]^2/Var[Z; μ]
  let slope := (cov[X,Y; μ]-cov[X,Z; μ]*cov[Y,Z; μ]/Var[Z; μ])/d
  let V := fun ω => Y ω-s*Z ω-slope*U ω
  let ν := (gaussianReal (∫ ω,U ω ∂μ) d.toNNReal).prod (μ.map V)
  let F := fun p : ℝ × (ℝ × ℝ) => (p.2.1+r*p.1,slope*p.2.1+s*p.1+p.2.2)
  have hUm : AEMeasurable U μ := h.snd.fst.aemeasurable.sub (aemeasurable_const.mul h.fst.aemeasurable)
  have hVm : AEMeasurable V μ := (h.snd.snd.aemeasurable.sub
    (aemeasurable_const.mul h.fst.aemeasurable)).sub (aemeasurable_const.mul hUm)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  obtain ⟨hLaw,hRecovery⟩ := twoFixing_gaussian_bridge_product_law μ h hZ hU
  have hMap : (fun ω => (X ω,Y ω)) = fun ω => F (Z ω,(U ω,V ω)) := by
    funext ω
    exact Prod.ext (hRecovery ω).1 (hRecovery ω).2
  rw [hMap]
  filter_upwards [twoFixing_condDistrib_of_product_residual μ h.fst.aemeasurable
    (hUm.prodMk hVm) hF ν hLaw] with z hz
  rw [hz]
  have hSlope : 0 < slope := div_pos hXY hU
  have hVar : d.toNNReal ≠ 0 := by
    intro hz
    have hdn := Real.coe_toNNReal d (show 0 ≤ d from hU.le)
    rw [hz,NNReal.coe_zero] at hdn
    exact (show d ≠ 0 from hU.ne') hdn.symm
  let g₀ := fun x => g (x+r*z)
  have hg₀ : StrictMono g₀ := fun _ _ hxy => hg (add_lt_add_left hxy _)
  have hPair := twoFixing_gaussianAffinePair_covariance_pos hg₀ hb
    (fun x => hG (x+r*z)) hB hSlope (s*z) (∫ ω,U ω ∂μ) hVar (μ.map V)
  have hFz : Measurable (fun p : ℝ × ℝ => F (z,p)) := hF.comp measurable_prodMk_left
  rw [covariance_map (hg.monotone.measurable.comp measurable_fst).aestronglyMeasurable
    (hb.monotone.measurable.comp measurable_snd).aestronglyMeasurable hFz.aemeasurable]
  exact hPair

/-- The covariance data of the early correlated Gaussian segment give
the positive conditional covariance for each pair of active fixing times. -/
theorem twoFixing_condDistrib_covariance_pos_of_early_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Z X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (Z ω,(X ω,Y ω))) μ)
    {a₀ σ s t R : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hs : 0 < s) (hst : s < t) (hR : 0 < R)
    (hXvar : Var[X; μ] = a₀*s) (hZvar : Var[Z; μ] = a₀*t)
    (hXZ : cov[X,Z; μ] = a₀*s)
    (hXY : cov[X,Y; μ] = Real.sqrt a₀*σ*R)
    (hYZ : cov[Y,Z; μ] = Real.sqrt a₀*σ*R)
    {g b : ℝ → ℝ} (hg : StrictMono g) (hb : StrictMono b) {G B : ℝ}
    (hG : ∀ x, |g x| ≤ G) (hB : ∀ x, |b x| ≤ B) :
    ∀ᵐ z ∂μ.map Z, 0 < cov[g ∘ Prod.fst,b ∘ Prod.snd; condDistrib (fun ω => (X ω,Y ω)) Z μ z] := by
  refine twoFixing_gaussian_condDistrib_covariance_pos μ h ?_ ?_ ?_ hg hb hG hB
  · rw [hZvar]
    exact mul_pos ha₀ (hs.trans hst)
  · rw [hXvar,hZvar,hXZ]
    exact (twoFixing_gaussianBridge_variance_and_slope ha₀ hσ hs hst hR).2.1
  · rw [hXY,hXZ,hYZ,hZvar]
    obtain ⟨he,hp⟩ := twoFixing_gaussianConditionalCovariance ha₀ hσ hs.le hst hR
    rwa [he]

end DufetelleMath.MathematicalFinance
