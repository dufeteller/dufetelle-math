/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph
import Foundations.Analysis.SmoothMarginalProjection
import DufetelleMath.MathematicalFinance.CIRCompactMeanLift
import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.Extend

/-! The bounded gamma-mean lift on the smooth core and the closed stationary CIR graph. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.MathematicalFinance

/-- A compact smooth factor profile lifts any compact smooth price
profile to the interior test core. -/
noncomputable def cirInteriorTensorTest (l η : ℝ → ℝ) (hl : ContDiff ℝ ∞ l)
    (hC : HasCompactSupport l) (hη : ContDiff ℝ ∞ η) (hηC : HasCompactSupport η)
    (hηSupp : tsupport η ⊆ Ioi 0) : cirInteriorTests := by
  let u (z : ℝ × ℝ) := l z.1*η z.2
  have hU : ContDiff ℝ ∞ u := (hl.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hs : tsupport u ⊆ (tsupport l) ×ˢ (tsupport η) := by
    apply closure_minimal _ ((isClosed_tsupport l).prod (isClosed_tsupport η))
    intro z hz
    have hn : l z.1 * η z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ ((mul_ne_zero_iff.mp hn).1), subset_tsupport _ ((mul_ne_zero_iff.mp hn).2)⟩
  exact ⟨u, hU, (hC.prod hηC).of_isClosed_subset (isClosed_tsupport _) hs,
    fun z hz => hηSupp (hs hz).2⟩

/-- The two directional derivatives of the tensor lift are the ordinary
price and factor derivatives times the other profile. -/
theorem cirInteriorTensorTest_derivatives {l η : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (hC : HasCompactSupport l) (hη : ContDiff ℝ ∞ η) (hηC : HasCompactSupport η)
    (hηSupp : tsupport η ⊆ Ioi 0) (z : ℝ × ℝ) :
    let u := (cirInteriorTensorTest l η hl hC hη hηC hηSupp).val
    fderiv ℝ u z (1,0) = deriv l z.1*η z.2 ∧ fderiv ℝ u z (0,1) = l z.1*deriv η z.2 := by
  intro u
  have hdL : DifferentiableAt ℝ l z.1 := hl.differentiable (by simp) z.1
  have hdη : DifferentiableAt ℝ η z.2 := hη.differentiable (by simp) z.2
  have hL := hdL.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hF := hdη.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h := (hL.fun_mul hF).fderiv
  change fderiv ℝ u z = _ at h
  rw [h]
  constructor <;>
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul,
      map_zero, mul_zero, add_zero, zero_add, deriv]
  rw [mul_comm]

/-- The gamma mean projected to a compact factor section acts linearly
on the actual compact smooth core. -/
noncomputable def cirInteriorMeanProjection (ν rate : ℝ) (hν : 0 < ν) (hr : 0 < rate)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0) :
    cirInteriorTests →ₗ[ℝ] cirInteriorTests := by
  let γ := gammaMeasure ν rate
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let m (u : cirInteriorTests) (x : ℝ) := ∫ y, u.val (x,y) ∂γ
  have hSmooth (u : cirInteriorTests) : ContDiff ℝ ∞ (m u) ∧ HasCompactSupport (m u) := by
    have h : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u.prop
    exact ⟨(DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ h.1 h.2.1).1,
      (DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ h.1 h.2.1).2.1⟩
  have hi (u : cirInteriorTests) (x : ℝ) : Integrable (fun y => u.val (x,y)) γ := by
    have h : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u.prop
    obtain ⟨C, -, hB⟩ := h.2.1.exists_bound_iteratedFDeriv h.1 0
    exact (integrable_const C).mono'
      (h.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [norm_iteratedFDeriv_zero] using hB 0 le_rfl (x,y))
  refine { toFun := fun u => cirInteriorTensorTest (m u) η (hSmooth u).1 (hSmooth u).2 hη hηC hηSupp
           map_add' := ?_
           map_smul' := ?_ }
  · intro u v
    apply Subtype.ext
    funext z
    change m (u+v) z.1 * η z.2 = m u z.1 * η z.2 + m v z.1 * η z.2
    have he : m (u+v) z.1 = m u z.1 + m v z.1 := integral_add (hi u z.1) (hi v z.1)
    rw [he, add_mul]
  · intro c u
    apply Subtype.ext
    funext z
    change m (c • u) z.1 * η z.2 = c * (m u z.1 * η z.2)
    have he : m (c • u) z.1 = c * m u z.1 := integral_const_mul ..
    rw [he, mul_assoc]

/-- The core projection has the correct pointwise mean and is idempotent
when the compact factor profile is normalized. -/
theorem cirInteriorMeanProjection_idempotent {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0)
    (hηMass : (∫ y, η y ∂gammaMeasure ν rate) = 1) :
    ∀ u, cirInteriorMeanProjection ν rate hν hr η hη hηC hηSupp
      (cirInteriorMeanProjection ν rate hν hr η hη hηC hηSupp u) =
        cirInteriorMeanProjection ν rate hν hr η hη hηC hηSupp u := by
  intro u
  apply Subtype.ext
  funext z
  let γ := gammaMeasure ν rate
  change (∫ y, (∫ r, u.val (z.1,r) ∂γ)*η y ∂γ)*η z.2 = _
  rw [integral_const_mul, hηMass, mul_one]
  rfl

private theorem compactSupport_square {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun z => (f z)^2) := by
  apply hf.mono'
  intro x hx
  apply subset_tsupport
  exact fun hz => hx (by simp [show f x = 0 from hz])

private theorem compactSupport_gamma_slice {f : (ℝ × ℝ) → ℝ}
    (hf : HasCompactSupport f) (x : ℝ) : HasCompactSupport (fun y => f (x,y)) := by
  apply (hf.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hf.image continuous_snd).isClosed
  intro y hy
  by_contra hn
  exact hy (image_eq_zero_of_notMem_tsupport (fun h => hn ⟨(x,y), h, rfl⟩))

/-- The energy estimate for the actual gamma marginal and its price
first derivative, with the factor `ν/(ν−1)` from the inverse moment. -/
theorem cirSmoothGammaMarginal_energy_le
    (w : Measure ℝ) [SFinite w] [IsLocallyFiniteMeasure w]
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) {u : (ℝ × ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hComp : HasCompactSupport u) :
    let γ := gammaMeasure ν rate
    let l x := ∫ y, u (x,y) ∂γ
    let Ex := ∫ z : ℝ × ℝ, (rate*z.2/ν) * (fderiv ℝ u z (1,0))^2 ∂w.prod γ
    let E₀ := ∫ z : ℝ × ℝ, (u z)^2 ∂w.prod γ
    (∫ x, (l x)^2 ∂w) ≤ E₀ ∧ (∫ x, (deriv l x)^2 ∂w) ≤ (ν/(ν-1))*Ex := by
  intro γ l Ex E₀
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let ux z := fderiv ℝ u z (1,0)
  let m (y : ℝ) := rate*y/ν
  let G z := m z.2*(ux z)^2
  let U z := (u z)^2
  have huC : Continuous u := hu.continuous
  have hxC : Continuous ux := (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hxComp : HasCompactSupport ux := hComp.fderiv_apply (𝕜 := ℝ) _
  have hmC : Continuous m := by unfold m; fun_prop
  have hGs : HasCompactSupport G := (compactSupport_square hxComp).mul_left
  have hUs : HasCompactSupport U := compactSupport_square hComp
  have hGC : Continuous G := (hmC.comp continuous_snd).mul (hxC.pow 2)
  have hUC : Continuous U := huC.pow 2
  have iG : Integrable G (w.prod γ) := hGC.integrable_of_hasCompactSupport hGs
  have iU : Integrable U (w.prod γ) := hUC.integrable_of_hasCompactSupport hUs
  have hMarginal := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hu hComp
  have iL : Integrable (fun x => (l x)^2) w :=
    (hMarginal.1.continuous.pow 2).integrable_of_hasCompactSupport (compactSupport_square hMarginal.2.1)
  have iLD : Integrable (fun x => (deriv l x)^2) w :=
    (((hMarginal.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).pow 2)
      |>.integrable_of_hasCompactSupport (compactSupport_square hMarginal.2.1.deriv)
  have hL (x : ℝ) : (l x)^2 ≤ ∫ y, U (x,y) ∂γ := by
    have hC : Continuous (fun y => u (x,y)) := huC.comp (continuous_const.prodMk continuous_id)
    have hs : HasCompactSupport (fun y => u (x,y)) := compactSupport_gamma_slice hComp x
    have iS : Integrable (fun y => (u (x,y))^2) γ :=
      (hC.pow 2).integrable_of_hasCompactSupport (compactSupport_square hs)
    have hCS := (DufetelleMath.MeasureTheory.integrable_weighted_pairing_and_integral_sq_le γ
      (fun _ => 1) (fun y => u (x,y)) (fun _ => 1) aestronglyMeasurable_const hC.aestronglyMeasurable
      aestronglyMeasurable_const (ae_of_all _ fun _ => zero_le_one)
      (by simpa only [one_mul] using iS) (by simp)).2
    simpa only [one_mul, one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul] using hCS
  have hLD (x : ℝ) : (deriv l x)^2 ≤ (ν/(ν-1))*(∫ y, G (x,y) ∂γ) := by
    have hs : HasCompactSupport (fun y => ux (x,y)) := compactSupport_gamma_slice hxComp x
    have hC : Continuous (fun y => ux (x,y)) := hxC.comp (continuous_const.prodMk continuous_id)
    have hI : Integrable (fun y => m y*(ux (x,y))^2) γ :=
      (hmC.mul (hC.pow 2)).integrable_of_hasCompactSupport ((compactSupport_square hs).mul_left)
    have hh := (gammaMeasure_mean_and_centered_horizontal_energy hν hr hC.aestronglyMeasurable hI).2.1
    rw [hMarginal.2.2 x]
    exact hh
  constructor
  · rw [show E₀ = ∫ z, U z ∂w.prod γ from rfl, integral_prod U iU]
    exact integral_mono iL iU.integral_prod_left (fun x => hL x)
  · rw [show Ex = ∫ z, G z ∂w.prod γ from rfl, integral_prod G iG, ← integral_const_mul]
    exact integral_mono iLD (iG.integral_prod_left.const_mul _) (fun x => hLD x)

/-- The unweighted gamma pivot is dominated by each of the two energy measures. -/
theorem cirLightMeasure_le {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) :
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    w.prod (gammaMeasure ν rate) ≤ cirEnergyMeasure ν rate j heavy := by
  intro w
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure (γ.withDensity (fun y => ENNReal.ofReal (σ y))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by cases heavy <;> simp [σ] <;> fun_prop)
  change w.prod γ ≤ w.prod (γ.withDensity (fun y => ENNReal.ofReal (σ y)))
  apply Measure.prod_mono le_rfl
  calc
    γ = γ.withDensity 1 := (withDensity_one (μ := γ)).symm
    _ ≤ _ := by
      apply withDensity_mono
      filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
      rw [Pi.one_apply, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      cases heavy <;> simp [σ, hy]

/-- The gamma-mean lift on compact tests is bounded in the actual jet
norm, with the two price costs controlled by gamma Hardy moments. -/
theorem cirInteriorMeanProjection_jet_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : cirInteriorTests,
      ‖cirInteriorTestJetLinearMap ν rate (cirEnergyMeasure ν rate j heavy)
        (cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp u)‖ ≤
      C*‖cirInteriorTestJetLinearMap ν rate (cirEnergyMeasure ν rate j heavy) u‖ := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let μ := cirEnergyMeasure ν rate j heavy
  let m (y : ℝ) := rate*y/ν
  let A := ∫ y, σ y*(η y)^2 ∂γ
  let B := ∫ y, σ y*m y*(η y)^2 ∂γ
  let C := ∫ y, σ y*y*(deriv η y)^2 ∂γ
  let J := ν/(ν-1)
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal hW
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hσ₀ : ∀ᵐ y ∂γ, 0 ≤ σ y := (ae_nonneg_gammaMeasure ν rate).mono fun y hy => by
    cases heavy <;> simp [σ]
    positivity
  have hA : 0 ≤ A := integral_nonneg_of_ae (hσ₀.mono fun _ h => mul_nonneg h (sq_nonneg _))
  have hB : 0 ≤ B := integral_nonneg_of_ae (hσ₀.mp ((ae_nonneg_gammaMeasure ν rate).mono fun y hy hs =>
    mul_nonneg (mul_nonneg hs (div_nonneg (mul_nonneg hr.le hy) hν₀.le)) (sq_nonneg _)))
  have hC : 0 ≤ C := integral_nonneg_of_ae (hσ₀.mp ((ae_nonneg_gammaMeasure ν rate).mono fun y hy hs =>
    mul_nonneg (mul_nonneg hs hy) (sq_nonneg _)))
  have hJ : 0 ≤ J := div_nonneg hν₀.le (sub_nonneg.mpr hν.le)
  refine ⟨Real.sqrt (A+C+B*J), Real.sqrt_nonneg _, fun u => ?_⟩
  have hμ : ∀ᵐ z ∂μ, 0 ≤ z.2 := (cirEnergyMeasure_ae_factor_pos hν j heavy).mono fun _ h => h.le
  have hu : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ×ℝ | 0 < z.2} := u.prop
  let l x := ∫ y, u.val (x,y) ∂γ
  let p := cirInteriorMeanProjection ν rate hν₀ hr η hη hηC hηSupp u
  let T (v : cirInteriorTests) := cirInteriorTestJetLinearMap ν rate μ v
  have hSmooth := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hu.1 hu.2.1
  have hDerivs := cirInteriorTensorTest_derivatives hSmooth.1 hSmooth.2.1 hη hηC hηSupp
  have hv : ∀ z, p.val z = l z.1 * η z.2 := fun _ => rfl
  have hfub := integral_cirCompactMeanLift_product_energy w hν₀ hr l (deriv l) η heavy
  have hP : ‖T p‖^2 = (A+C)*(∫ x, (l x)^2 ∂w) + B*(∫ x, (deriv l x)^2 ∂w) := by
    rw [show T p = cirInteriorTestJetLinearMap ν rate μ p from rfl, cirInteriorTestJet_norm_sq hν₀ hr μ hμ]
    -- Each term is integrable since it is a continuous product with compact support.
    let f₀ (z : ℝ × ℝ) := (p.val z)^2
    let fx (z : ℝ × ℝ) := m z.2 * (fderiv ℝ p.val z (1,0))^2
    let fy (z : ℝ × ℝ) := z.2 * (fderiv ℝ p.val z (0,1))^2
    have hp : ContDiff ℝ ∞ p.val ∧ HasCompactSupport p.val ∧ tsupport p.val ⊆ {z : ℝ×ℝ | 0 < z.2} := p.prop
    have sqComp {g : (ℝ × ℝ) → ℝ} (hg : HasCompactSupport g) : HasCompactSupport (fun z => (g z)^2) := by
      apply hg.mono'
      intro z hz
      apply subset_tsupport
      exact fun hg0 => hz (by simp [show g z = 0 from hg0])
    have i₀ : Integrable f₀ μ := (hp.1.continuous.pow 2).integrable_of_hasCompactSupport (sqComp hp.2.1)
    have hd := hp.1.continuous_fderiv (by simp)
    have ix : Integrable fx μ :=
      ((show Continuous (fun z : ℝ×ℝ => m z.2) by unfold m; fun_prop).mul
        ((hd.clm_apply continuous_const).pow 2)).integrable_of_hasCompactSupport
          (sqComp (hp.2.1.fderiv_apply (𝕜 := ℝ) (1,0))).mul_left
    have iy : Integrable fy μ := (continuous_snd.mul ((hd.clm_apply continuous_const).pow 2))
      |>.integrable_of_hasCompactSupport (sqComp (hp.2.1.fderiv_apply (𝕜 := ℝ) (0,1))).mul_left
    change (∫ z, (f₀+fx) z + fy z ∂μ) = _
    rw [integral_add (i₀.add ix) iy, integral_add' i₀ ix]
    have hμEq : μ = (w.prod γ).withDensity (fun z => ENNReal.ofReal (σ z.2)) := by
      unfold μ cirEnergyMeasure
      exact prod_withDensity_right hσ.measurable.ennreal_ofReal
    have hSlice (f : (ℝ × ℝ) → ℝ) : (∫ z, f z ∂μ) =
        ∫ z, σ z.2*f z ∂w.prod γ := by
      have hMeas : Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (σ z.2)) :=
        (hσ.measurable.comp measurable_snd).ennreal_ofReal
      rw [hμEq, integral_withDensity_eq_integral_toReal_smul hMeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hs : ∀ᵐ z ∂w.prod γ, 0 ≤ σ z.2 := by
        exact (Measure.ae_prod_iff_ae_ae (μ := w) (ν := γ)
          (p := fun z : ℝ × ℝ => 0 ≤ σ z.2)
          (measurableSet_le measurable_const (hσ.measurable.comp measurable_snd))).mpr
          (ae_of_all _ fun _ => hσ₀)
      exact integral_congr_ae (hs.mono fun z hz => by
        change (ENNReal.ofReal (σ z.2)).toReal • f z = _
        rw [ENNReal.toReal_ofReal hz, smul_eq_mul])
    rw [hSlice f₀, hSlice fx, hSlice fy]
    have h₀ : (∫ z, σ z.2*f₀ z ∂w.prod γ) = (∫ x, (l x)^2 ∂w)*A := by
      simpa only [f₀, hv] using hfub.1
    have hx : (∫ z, σ z.2*fx z ∂w.prod γ) = (∫ x, (deriv l x)^2 ∂w)*B := by
      have he (z : ℝ×ℝ) : fderiv ℝ p.val z (1,0) = deriv l z.1*η z.2 := (hDerivs z).1
      simp only [fx, he, ← mul_assoc] at *
      exact hfub.2.1
    have hy : (∫ z, σ z.2*fy z ∂w.prod γ) = (∫ x, (l x)^2 ∂w)*C := by
      have he (z : ℝ×ℝ) : fderiv ℝ p.val z (0,1) = l z.1*deriv η z.2 := (hDerivs z).2
      simpa only [fy, he, ← mul_assoc] using hfub.2.2
    rw [h₀, hx, hy]
    ring
  have hL := cirSmoothGammaMarginal_energy_le w hν hr hu.1 hu.2.1
  have hCompare := cirLightMeasure_le hν hr j heavy
  have iNorm : Integrable (fun z => ‖cirEnergyJet ν rate u.val z‖^2) μ := by
    apply (memLp_two_iff_integrable_sq ?_).mp ?_
    · exact ((Lp.aestronglyMeasurable (T u)).norm).congr (by
        filter_upwards [(memLp_cirEnergyJet ν rate μ u).coeFn_toLp] with z hz
        exact congrArg norm hz)
    · exact (memLp_cirEnergyJet ν rate μ u).norm
  have hE (f : (ℝ×ℝ) → ℝ) (hf₀ : 0 ≤ᵐ[μ] f)
      (hfle : f ≤ᵐ[μ] fun z => ‖cirEnergyJet ν rate u.val z‖^2)
      (hf : AEStronglyMeasurable f μ) : ∫ z, f z ∂w.prod γ ≤ ‖T u‖^2 := by
    have hi : Integrable f μ := iNorm.mono' hf (hf₀.mp (hfle.mono fun _ h h₀ => by
      rw [Real.norm_eq_abs, abs_of_nonneg h₀]; exact h))
    have hEq : (∫ z, ‖cirEnergyJet ν rate u.val z‖^2 ∂μ) = ‖T u‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(memLp_cirEnergyJet ν rate μ u).coeFn_toLp] with z hz
      change (T u) z = cirEnergyJet ν rate u.val z at hz
      rw [hz, real_inner_self_eq_norm_sq]
    exact ((integral_mono_measure hCompare hf₀ hi).trans (integral_mono_ae hi iNorm hfle)).trans_eq hEq
  have hL₀ : (∫ x, (l x)^2 ∂w) ≤ ‖T u‖^2 := hL.1.trans (hE (fun z => (u.val z)^2)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun z => by
      change (u.val z)^2 ≤ ‖cirEnergyJet ν rate u.val z‖^2
      have h0 := pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (cirEnergyJet ν rate u.val z) 0)) 2
      simpa [cirEnergyJet, Real.norm_eq_abs] using h0) (hu.1.continuous.pow 2).aestronglyMeasurable)
  have hLx : (∫ x, (deriv l x)^2 ∂w) ≤ J*‖T u‖^2 := hL.2.trans
    (mul_le_mul_of_nonneg_left (hE (fun z => m z.2*(fderiv ℝ u.val z (1,0))^2)
      (hμ.mono fun z hz => mul_nonneg (div_nonneg (mul_nonneg hr.le hz) hν₀.le) (sq_nonneg _))
      (hμ.mono fun z hz => by
        change m z.2*(fderiv ℝ u.val z (1,0))^2 ≤ ‖cirEnergyJet ν rate u.val z‖^2
        have hm : 0 ≤ m z.2 := div_nonneg (mul_nonneg hr.le hz) hν₀.le
        have h1 := pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (cirEnergyJet ν rate u.val z) 1)) 2
        simpa [cirEnergyJet, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hm, m] using h1)
      ((show Continuous (fun z : ℝ×ℝ => m z.2) by unfold m; fun_prop).mul
        (((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)).aestronglyMeasurable) hJ)
  have hc : 0 ≤ A+C+B*J := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  change ‖T p‖^2 ≤ (Real.sqrt (A+C+B*J)*‖T u‖)^2
  rw [hP, mul_pow, Real.sq_sqrt hc]
  exact (add_le_add (mul_le_mul_of_nonneg_left hL₀ (add_nonneg hA hC))
    (mul_le_mul_of_nonneg_left hLx hB)).trans_eq (by ring)

/-- The compact test jets are dense in the closed CIR energy graph. -/
noncomputable def cirInteriorTestOnGraph (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    cirInteriorTests →ₗ[ℝ] cirClosedEnergyGraph ν rate μ :=
  (cirInteriorTestJetLinearMap ν rate μ).codRestrict _
    (fun u => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u))

theorem denseRange_cirInteriorTestOnGraph (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    DenseRange (cirInteriorTestOnGraph ν rate μ) := by
  intro x
  rw [closure_subtype, ← range_comp]
  change x.val ∈ closure ((cirInteriorTestJetLinearMap ν rate μ).range : Set _)
  exact x.prop

/-- The bounded extension of the original gamma-mean lift to the closed
energy graph, for a fixed compact factor section. -/
noncomputable def cirClosedMeanProjection {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let G := cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)
    G →L[ℝ] G :=
  let jet := cirInteriorTestOnGraph ν rate (cirEnergyMeasure ν rate j heavy)
  (jet.comp (cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp)).extendOfNorm jet

/-- On interior tests the closed projection is the original gamma mean
lifted by the chosen compact section. -/
theorem cirClosedMeanProjection_on_test {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0) (u : cirInteriorTests)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let jet := cirInteriorTestOnGraph ν rate (cirEnergyMeasure ν rate j heavy)
    cirClosedMeanProjection hν hr j heavy η hη hηC hηSupp (jet u) =
      jet (cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp u) := by
  intro jet
  unfold cirClosedMeanProjection
  obtain ⟨C, -, hC⟩ := cirInteriorMeanProjection_jet_bound hν hr j heavy η hη hηC hηSupp
  exact LinearMap.extendOfNorm_eq (denseRange_cirInteriorTestOnGraph ν rate _) ⟨C, hC⟩ u

/-- A factor section of gamma mean one induces an idempotent bounded
projection on the closed graph. -/
theorem cirClosedMeanProjection_idempotent {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηC : HasCompactSupport η) (hηSupp : tsupport η ⊆ Ioi 0)
    (hηMass : (∫ y, η y ∂gammaMeasure ν rate) = 1)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let P := cirClosedMeanProjection hν hr j heavy η hη hηC hηSupp
    ∀ x, P (P x) = P x := by
  intro P x
  let jet := cirInteriorTestOnGraph ν rate (cirEnergyMeasure ν rate j heavy)
  let p := cirInteriorMeanProjection ν rate (by linarith) hr η hη hηC hηSupp
  refine (denseRange_cirInteriorTestOnGraph ν rate _).induction_on x
    (isClosed_eq (P.continuous.comp P.continuous) P.continuous) ?_
  intro u
  have he (u : cirInteriorTests) : P (jet u) = jet (p u) :=
    cirClosedMeanProjection_on_test hν hr j heavy η hη hηC hηSupp u
  change P (P (jet u)) = P (jet u)
  rw [he, he, cirInteriorMeanProjection_idempotent (by linarith : 0 < ν) hr η hη hηC hηSupp hηMass]

end DufetelleMath.MathematicalFinance
