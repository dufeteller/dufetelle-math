/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy
import DufetelleMath.MathematicalFinance.CIRCenteredFluxBounds
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Foundations.Probability.GammaHardy

/-! Closed CIR transport cancellations under the physical stationary weights. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

/-- Integration by parts in the price coordinate pays for the affine
transport by the mass and first factor moment at either stationary weight. -/
theorem cirInteriorLocalized_affine_transport_energy_le
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    (D c : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (hc : ContDiff ℝ 1 c)
    {CD Cc : ℝ} (hDb : ∀ x, |D x| + |deriv D x| ≤ CD)
    (hcb : ∀ x, |c x| + |deriv c x| ≤ Cc) (u : cirInteriorTests) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    |∫ z, (D z.1*m z.2+c z.1*(ν-rate*z.2))*u.val z*fderiv ℝ u.val z (1,0) ∂μ| ≤
      (Cc*ν)/2*(∫ z, (u.val z)^2 ∂μ) +
        (CD*rate/ν+Cc*rate)/2*(∫ z, z.2*(u.val z)^2 ∂μ) := by
  intro μ m
  let weight := cirPriceBandWeight j
  let w := volume.withDensity (ENNReal.ofReal ∘ weight)
  let γ := gammaMeasure ν rate
  let σ (y : ℝ) := if heavy then 1+y else 1
  let τ := γ.withDensity (fun y => ENNReal.ofReal (σ y))
  let A (z : ℝ × ℝ) := (D z.1*m z.2+c z.1*(ν-rate*z.2))*u.val z*fderiv ℝ u.val z (1,0)
  let U (z : ℝ × ℝ) := (u.val z)^2
  let V (z : ℝ × ℝ) := z.2*(u.val z)^2
  let a := Cc*ν/2
  let b := (CD*rate/ν+Cc*rate)/2
  have hν₀ : 0 < ν := by linarith
  have hweight : Continuous weight := by unfold weight cirPriceBandWeight; fun_prop
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal hweight
  let : IsLocallyFiniteMeasure τ := IsLocallyFiniteMeasure.withDensity_ofReal hσ
  let : IsLocallyFiniteMeasure μ := cirEnergyMeasure_locallyFinite hν₀ hr j heavy
  have hτ : ∀ᵐ y ∂τ, 0 ≤ y :=
    (show τ ≪ γ from withDensity_absolutelyContinuous γ _).ae_le (ae_nonneg_gammaMeasure ν rate)
  have hu : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} :=
    u.prop
  have hm : Continuous m := by unfold m; fun_prop
  have hA : Continuous A :=
    (((hD.continuous.comp continuous_fst).mul (hm.comp continuous_snd)).add
      ((hc.continuous.comp continuous_fst).mul (continuous_const.sub
        (continuous_const.mul continuous_snd)))).mul hu.1.continuous |>.mul
        ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hAc : HasCompactSupport A := hu.2.1.mul_left.mul_right
  have hUc : HasCompactSupport U := by
    have he : U = u.val * u.val := by ext z; exact pow_two _
    rw [he]
    exact hu.2.1.mul_right
  have hVc : HasCompactSupport V := hUc.mul_left
  have iA : Integrable A (w.prod τ) := hA.integrable_of_hasCompactSupport hAc
  have iU : Integrable U (w.prod τ) := (hu.1.continuous.pow 2).integrable_of_hasCompactSupport hUc
  have iV : Integrable V (w.prod τ) :=
    (continuous_snd.mul (hu.1.continuous.pow 2)).integrable_of_hasCompactSupport hVc
  have hLeb (g : ℝ → ℝ) : (∫ x, g x ∂w) = ∫ x, weight x*g x := by
    change (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (weight x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hweight.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      have hp : 0 ≤ weight x := (Real.exp_pos _).le
      change (ENNReal.ofReal (weight x)).toReal • g x = weight x*g x
      rw [ENNReal.toReal_ofReal hp, smul_eq_mul])
  have hSlice (y : ℝ) (hy : 0 ≤ y) :
      |∫ x, A (x,y) ∂w| ≤ a*(∫ x, U (x,y) ∂w) + b*(∫ x, V (x,y) ∂w) := by
    let f (x : ℝ) := u.val (x,y)
    have hf : ContDiff ℝ 1 f := (hu.1.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    have hSup : tsupport f ⊆ Prod.fst '' tsupport u.val := by
      apply closure_minimal _ (hu.2.1.image continuous_fst).isClosed
      intro x hx
      by_contra hn
      exact hx (image_eq_zero_of_notMem_tsupport (f := u.val) (fun h => hn ⟨(x,y), h, rfl⟩))
    have hfc : HasCompactSupport f :=
      (hu.2.1.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) hSup
    have hf' (x : ℝ) : deriv f x = fderiv ℝ u.val (x,y) (1,0) :=
      (((hu.1.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
    have he : (∫ x, A (x,y) ∂w) =
        ∫ x, weight x*(D x*m y+c x*(ν-rate*y))*f x*deriv f x := by
      rw [hLeb]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change weight x*A (x,y) = weight x*(D x*m y+c x*(ν-rate*y))*f x*deriv f x
        rw [hf']
        simp only [A, f]
        ring
    have hV : (∫ x, V (x,y) ∂w) = y*(∫ x, U (x,y) ∂w) := integral_const_mul _ _
    rw [he, hV, hLeb (fun x => U (x,y))]
    convert abs_cirLocalized_transport_energy_le hν₀ hr hy j D c hD hc hDb hcb f hf hfc using 1
    ring
  have hb := integral_mono_ae iA.integral_prod_right.norm
    ((iU.integral_prod_right.const_mul a).add (iV.integral_prod_right.const_mul b))
    (hτ.mono fun y hy => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hSlice y hy)
  change |∫ z, A z ∂w.prod τ| ≤ a*(∫ z, U z ∂w.prod τ)+b*(∫ z, V z ∂w.prod τ)
  rw [integral_prod_symm _ iA, integral_prod_symm _ iU, integral_prod_symm _ iV,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      (iU.integral_prod_right.const_mul _) (iV.integral_prod_right.const_mul _)]
  exact abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs, Pi.add_apply] using hb)

private theorem sq_norm_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℝ 2 μ) :
    ‖f‖^2 = ∫ z, (f z)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])

/-- The diagonal cancellation of the affine horizontal current is
preserved by closure in both stationary energy weights. -/
theorem exists_cirLocalizedAffineTransport_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (D c : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (hc : ContDiff ℝ 1 c)
    {CD Cc : ℝ} (hDb : ∀ x, |D x| + |deriv D x| ≤ CD)
    (hcb : ∀ x, |c x| + |deriv c x| ≤ Cc) :
    let μ := cirEnergyMeasure ν rate j heavy
    let m (y : ℝ) := rate*y/ν
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
    ∃ T : cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ,
      (∀ u, T u =ᵐ[μ] fun z =>
        (D z.1*m z.2+c z.1*(ν-rate*z.2))*S u z/Real.sqrt (m z.2)) ∧
      ∀ u, |⟪T u, X u⟫_ℝ| ≤ (Cc*ν)/2*‖S u‖^2 +
        (CD*rate/ν+Cc*rate)/2*‖H u‖^2 := by
  intro μ m S X H
  let b₀ (z : ℝ × ℝ) := ν*c z.1
  let b₁ (z : ℝ × ℝ) := (rate/ν)*D z.1-rate*c z.1
  have hν₀ : 0 < ν := by linarith
  have hb₀ : Continuous b₀ := continuous_const.mul (hc.continuous.comp continuous_fst)
  have hb₁ : Continuous b₁ := (continuous_const.mul (hD.continuous.comp continuous_fst)).sub
    (continuous_const.mul (hc.continuous.comp continuous_fst))
  have hBs : ∀ x, |D x| ≤ CD ∧ |c x| ≤ Cc := fun x =>
    ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hDb x),
     le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hcb x)⟩
  have h₀ : ∀ᵐ z ∂μ, ‖b₀ z‖ ≤ ν*Cc := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, show b₀ z = ν*c z.1 from rfl, abs_mul, abs_of_nonneg hν₀.le]
    exact mul_le_mul_of_nonneg_left (hBs z.1).2 hν₀.le
  have h₁ : ∀ᵐ z ∂μ, ‖b₁ z‖ ≤ (rate/ν)*CD+rate*Cc := ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]
    have he : |(rate/ν)*D z.1-rate*c z.1| ≤ |(rate/ν)*D z.1|+|rate*c z.1| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((rate/ν)*D z.1) (-(rate*c z.1))
    refine he.trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hr.le hν₀.le), abs_of_nonneg hr.le]
    exact add_le_add (mul_le_mul_of_nonneg_left (hBs z.1).1 (div_nonneg hr.le hν₀.le))
      (mul_le_mul_of_nonneg_left (hBs z.1).2 hr.le)
  let T := cirAffineHorizontalFlux hν hr j heavy hb₀.aestronglyMeasurable hb₁.aestronglyMeasurable h₀ h₁
  have hT (u : cirClosedEnergyGraph ν rate μ) : T u =ᵐ[μ] fun z =>
      (D z.1*m z.2+c z.1*(ν-rate*z.2))*S u z/Real.sqrt (m z.2) := by
    refine (cirAffineHorizontalFlux_ae hν hr j heavy hb₀.aestronglyMeasurable hb₁.aestronglyMeasurable h₀ h₁ u).trans ?_
    exact ae_of_all _ fun z => by
      change (b₀ z + b₁ z*z.2) * S u z / Real.sqrt (m z.2) = _
      have he : b₀ z + b₁ z*z.2 = D z.1*m z.2+c z.1*(ν-rate*z.2) := by
        dsimp [b₀, b₁, m]
        ring
      rw [he]
  refine ⟨T, hT, fun u => ?_⟩
  let jet := cirInteriorTestOnGraph ν rate μ
  have hL : Continuous (fun u : cirClosedEnergyGraph ν rate μ => |⟪T u, X u⟫_ℝ|) :=
    (T.continuous.inner X.continuous).abs
  have hR : Continuous (fun u : cirClosedEnergyGraph ν rate μ =>
      (Cc*ν)/2*‖S u‖^2 + (CD*rate/ν+Cc*rate)/2*‖H u‖^2) :=
    (continuous_const.mul (S.continuous.norm.pow 2)).add (continuous_const.mul (H.continuous.norm.pow 2))
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (isClosed_le hL hR) ?_
  intro v
  change |⟪T (jet v), X (jet v)⟫_ℝ| ≤
    (Cc*ν)/2*‖S (jet v)‖^2 + (CD*rate/ν+Cc*rate)/2*‖H (jet v)‖^2
  rw [L2.inner_def, sq_norm_eq_integral, sq_norm_eq_integral]
  have hS : S (jet v) =ᵐ[μ] v.val := cirClosedEnergyGraph_component_on_test ν rate μ 0 v
  have hX : X (jet v) =ᵐ[μ] fun z =>
    Real.sqrt (m z.2)*fderiv ℝ v.val z (1,0) := cirClosedEnergyGraph_component_on_test ν rate μ 1 v
  have hH := cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false (jet v)
  have hy := cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy
  have he : (∫ z, ⟪T (jet v) z, X (jet v) z⟫_ℝ ∂μ) =
      ∫ z, (D z.1*m z.2+c z.1*(ν-rate*z.2))*v.val z*fderiv ℝ v.val z (1,0) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hT (jet v), hS, hX, hy] with z ht hs hx hz
    rw [Real.inner_apply, ht, hs, hx]
    have hPos : Real.sqrt (m z.2) ≠ 0 := (Real.sqrt_pos.2 (div_pos (mul_pos hr hz) hν₀)).ne'
    field_simp [hPos]
  have hState : (∫ z, (S (jet v) z)^2 ∂μ) = ∫ z, (v.val z)^2 ∂μ :=
    integral_congr_ae (hS.mono fun _ hs => congrArg (fun t : ℝ => t^2) hs)
  have hTail : (∫ z, (H (jet v) z)^2 ∂μ) = ∫ z, z.2*(v.val z)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hH, hS, hy] with z hz hs hp
    change H (jet v) z = Real.sqrt z.2*S (jet v) z at hz
    rw [hz, hs, mul_pow, Real.sq_sqrt hp.le]
  rw [he, hState, hTail]
  exact cirInteriorLocalized_affine_transport_energy_le hν hr j heavy D c hD hc hDb hcb v

/-- The crossed transport of the first moment is controlled by its mass
on the entire closed graph, with the exact factor from price integration
by parts. -/
theorem cirClosedRankOneTransport_bound {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (c : ℝ → ℝ) (hc : ContDiff ℝ 1 c) {C : ℝ}
    (hC : ∀ x, |c x| + |deriv c x| ≤ C)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let K := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
    let Kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
    |∫ x, (c x*ν)*K u x*Kx u x ∂w| ≤ (C*ν)/2*‖K u‖^2 := by
  intro w K Kx
  let μ := cirEnergyMeasure ν rate j heavy
  let γ := gammaMeasure ν rate
  let jet := cirInteriorTestOnGraph ν rate μ
  let m (y : ℝ) := rate*y/ν
  let d (x : ℝ) := c x * ν
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hd : Continuous d := hc.continuous.mul continuous_const
  have hDb : ∀ᵐ x ∂w, ‖d x‖ ≤ C*ν := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, show d x = c x*ν from rfl, abs_mul, abs_of_pos hν₀]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg _)).trans (hC x)) hν₀.le
  let T : Lp ℝ 2 w →L[ℝ] Lp ℝ 2 w := boundedRealLpMultiplier hd.aestronglyMeasurable hDb
  have hInt (u : cirClosedEnergyGraph ν rate μ) :
      ⟪T (K u), Kx u⟫_ℝ = ∫ x, d x*K u x*Kx u x ∂w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [boundedRealLpMultiplier_ae hd.aestronglyMeasurable hDb (K u)] with x hx
    change T (K u) x = _ at hx
    change ⟪T (K u) x, Kx u x⟫_ℝ = _
    rw [Real.inner_apply, hx]
  rw [← hInt]
  have hL : Continuous (fun u : cirClosedEnergyGraph ν rate μ => |⟪T (K u), Kx u⟫_ℝ|) :=
    ((T.continuous.comp K.continuous).inner Kx.continuous).abs
  have hR : Continuous (fun u : cirClosedEnergyGraph ν rate μ => (C*ν)/2*‖K u‖^2) :=
    continuous_const.mul (K.continuous.norm.pow 2)
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (isClosed_le hL hR) ?_
  intro v
  change |⟪T (K (jet v)), Kx (jet v)⟫_ℝ| ≤ (C*ν)/2*‖K (jet v)‖^2
  rw [hInt]
  have hn : ‖K (jet v)‖^2 = ∫ x, (K (jet v) x)^2 ∂w := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])
  rw [hn]
  obtain ⟨hv₀, hvC, -⟩ : ContDiff ℝ ∞ v.val ∧ HasCompactSupport v.val ∧
      tsupport v.val ⊆ {z : ℝ × ℝ | 0 < z.2} := v.prop
  let F (z : ℝ × ℝ) := m z.2*v.val z
  let f (x : ℝ) := ∫ y, F (x,y) ∂γ
  have hm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => m z.2) := by unfold m; fun_prop
  have hF : ContDiff ℝ ∞ F := hm.mul hv₀
  have hFC : HasCompactSupport F := hvC.mul_left
  obtain ⟨hf,hfC,hDeriv⟩ := DufetelleMath.Analysis.smooth_compactSupport_marginal_projection γ hF hFC
  have hF' (x : ℝ) : deriv f x = ∫ y, m y*fderiv ℝ v.val (x,y) (1,0) ∂γ := by
    rw [hDeriv]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have h₁ := ((show Differentiable ℝ m from by unfold m; fun_prop) y).hasFDerivAt.comp (x,y)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,y)))
      have h₂ := (hv₀.differentiable (by simp) (x,y)).hasFDerivAt
      change fderiv ℝ F (x,y) (1,0) = _
      rw [show fderiv ℝ F (x,y) = _ from (h₁.fun_mul h₂).fderiv]
      simp
  obtain ⟨hK,hKx⟩ := cirClosedEnergyFactorMoment_on_test hν hr j heavy v
  have he : K (jet v) =ᵐ[w] f := hK
  have he' : Kx (jet v) =ᵐ[w] deriv f := hKx.trans (ae_of_all _ fun x => (hF' x).symm)
  have hP : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hLeb (g : ℝ → ℝ) : (∫ x, g x ∂w) = ∫ x, cirPriceBandWeight j x*g x := by
    change (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (cirPriceBandWeight j x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hP.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      have hp : 0 ≤ cirPriceBandWeight j x := (Real.exp_pos _).le
      change (ENNReal.ofReal (cirPriceBandWeight j x)).toReal • g x = _
      rw [ENNReal.toReal_ofReal hp, smul_eq_mul])
  have hProd : (fun x => d x*K (jet v) x*Kx (jet v) x) =ᵐ[w] fun x => d x*f x*deriv f x := by
    filter_upwards [he, he'] with x hx hy
    rw [hx, hy]
  rw [integral_congr_ae hProd, integral_congr_ae (he.mono fun _ hx => congrArg (fun z : ℝ => z^2) hx),
    hLeb, hLeb]
  have h := abs_cirLocalized_rankOne_transport_energy_le hν₀ j c f hc (hf.of_le (by simp)) hfC hC
  convert h using 2
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp [d]; ring

/-- The stationary gamma covariance identity on the compact factor core,
expressed relative to the normalized factor and the original gamma mean. -/
theorem integral_gamma_verticalMoment_eq {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f) (hS : tsupport f ⊆ Ioi 0) :
    let γ := gammaMeasure ν rate
    (∫ y, y*deriv f y ∂γ) =
      ν*((∫ y, (rate*y/ν)*f y ∂γ)-(∫ y, f y ∂γ)) := by
  intro γ
  let m (y : ℝ) := rate*y/ν
  let v (y : ℝ) := ν-rate*y
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have hM : Continuous m := by unfold m; fun_prop
  have iM : Integrable (fun y => m y*f y) γ :=
    (hM.mul hf.continuous).integrable_of_hasCompactSupport hC.mul_left
  have iF : Integrable f γ := hf.continuous.integrable_of_hasCompactSupport hC
  have hGamma (g : ℝ → ℝ) : (∫ y, g y ∂γ) = ∫ y, gammaPDFReal ν rate y * g y := by
    change (∫ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal ν rate).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr _), smul_eq_mul]
  have hY : (∫ y, y*deriv f y ∂γ) = -(∫ y, v y*f y ∂γ) := by
    rw [hGamma (fun y => y*deriv f y), hGamma (fun y => v y*f y), ← integral_neg]
    have he : (fun y => gammaPDFReal ν rate y * (y*deriv f y)) =
        fun y => y*gammaPDFReal ν rate y*deriv f y := by
      funext y
      ring
    rw [he, DufetelleMath.Probability.integral_gammaPDFReal_centered_current_cancel f hf hC hS]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp [v]; ring
  have hA : (∫ y, v y*f y ∂γ) = ν*((∫ y, f y ∂γ)-(∫ y, m y*f y ∂γ)) := by
    rw [← integral_sub iF iM, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp [v, m]; field_simp [hν.ne']
  rw [hY, hA]
  ring

/-- The square root of the factor is square integrable under the original gamma law. -/
theorem cirSqrtFactor_memLp {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    MemLp Real.sqrt 2 (gammaMeasure ν rate) := by
  let γ := gammaMeasure ν rate
  have hν₀ : 0 < ν := by linarith
  have hM := (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  have iM : Integrable (fun y => rate*y/ν) γ := by
    by_contra h
    change (∫ y, rate*y/ν ∂γ) = 1 at hM
    rw [integral_undef h] at hM
    norm_num at hM
  have iY : Integrable (fun y : ℝ => y) γ := by
    refine (iM.const_mul (ν/rate)).congr (ae_of_all _ fun y => ?_)
    change (ν/rate)*(rate*y/ν) = y
    field_simp [hν₀.ne', hr.ne']
  refine (memLp_two_iff_integrable_sq Real.continuous_sqrt.aestronglyMeasurable).mpr (iY.congr ?_)
  exact (ae_nonneg_gammaMeasure ν rate).mono fun _ hy => (Real.sq_sqrt hy).symm

/-- The vertical gamma moment of the physical jet equals the shape times the
difference between its normalized first moment and its mass. -/
theorem cirClosedEnergy_verticalMoment_eq {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyFactorMoment hν hr j heavy (cirSqrtFactor_memLp hν hr) 2 u =
      ν • (cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0 u -
        cirClosedEnergyMarginal hν hr j heavy u) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let jet := cirInteriorTestOnGraph ν rate μ
  let Y := cirClosedEnergyFactorMoment hν hr j heavy (cirSqrtFactor_memLp hν hr) 2
  let K := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let M := cirClosedEnergyMarginal hν hr j heavy
  have hCont : Continuous (fun u : cirClosedEnergyGraph ν rate μ => ν • (K u - M u)) :=
    (K.continuous.sub M.continuous).const_smul ν
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (isClosed_eq Y.continuous hCont) ?_
  intro u₀
  let u := jet u₀
  have hu₀ : ContDiff ℝ ∞ u₀.val ∧ HasCompactSupport u₀.val ∧
      tsupport u₀.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u₀.prop
  have hJet (i : Fin 3) := Measure.ae_ae_of_ae_prod
    ((Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)).ae_eq
      (cirClosedEnergyGraph_component_on_test ν rate μ i u₀))
  have hMass : M u =ᵐ[w] fun x => ∫ y, u₀.val (x,y) ∂γ := by
    refine (cirClosedEnergyMarginal_ae hν hr j heavy u).trans ?_
    filter_upwards [hJet 0] with x hx
    exact integral_congr_ae hx
  have hMoment := (cirClosedEnergyFactorMoment_on_test hν hr j heavy u₀).1
  apply Lp.ext
  filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j heavy (cirSqrtFactor_memLp hν hr) 2 u,
    hJet 2, hMass, hMoment, Lp.coeFn_smul ν (K u-M u), Lp.coeFn_sub (K u) (M u)]
    with x hy hjet hm hk hs hb
  change Y u x = _ at hy
  change K u x = _ at hk
  change M u x = _ at hm
  change Y u x = (ν • (K u-M u) : Lp ℝ 2 w) x
  rw [hy, hs, Pi.smul_apply, hb, Pi.sub_apply, hm, hk, smul_eq_mul]
  let f (y : ℝ) := u₀.val (x,y)
  have hf : ContDiff ℝ ∞ f := hu₀.1.comp (contDiff_const.prodMk contDiff_id)
  have hs' : tsupport f ⊆ Prod.snd '' tsupport u₀.val := by
    apply closure_minimal _ (hu₀.2.1.image continuous_snd).isClosed
    intro y hy'
    by_contra hn
    exact hy' (image_eq_zero_of_notMem_tsupport (f := u₀.val) (fun h => hn ⟨(x,y), h, rfl⟩))
  have hC : HasCompactSupport f :=
    (hu₀.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _) hs'
  have hS : tsupport f ⊆ Ioi 0 := hs'.trans (by
    rintro _ ⟨z, hz, rfl⟩
    exact hu₀.2.2 hz)
  have hD (y : ℝ) : deriv f y = fderiv ℝ u₀.val (x,y) (0,1) :=
    (((hu₀.1.differentiable (by simp) (x,y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv
  refine (integral_congr_ae ?_).trans (integral_gamma_verticalMoment_eq (by linarith : 0 < ν) hr f hf hC hS)
  filter_upwards [hjet, ae_nonneg_gammaMeasure ν rate] with y hj hy₀
  change cirClosedEnergyGraph_component ν rate μ 2 u (x,y) =
    Real.sqrt y * fderiv ℝ u₀.val (x,y) (0,1) at hj
  change Real.sqrt y * cirClosedEnergyGraph_component ν rate μ 2 u (x,y) = y*deriv f y
  rw [hj, hD, ← mul_assoc, ← sq, Real.sq_sqrt hy₀]

/-- The light stationary pivot is the weighted price measure tensored with
the original gamma law. -/
theorem cirLightEnergyMeasure_eq_prod (ν rate j : ℝ) :
    cirEnergyMeasure ν rate j false =
      (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)).prod (gammaMeasure ν rate) := by
  unfold cirEnergyMeasure
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_one]
  rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]

/-- The centered price-energy gradient is orthogonal to the lift of the
price derivative of the first gamma moment. -/
theorem cirCenteredHorizontalLift_orthogonal {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)) :
    let μ := cirEnergyMeasure ν rate j false
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    let T := cirRankOneFactorLift hν hr j false false kx
    (∫ z, (X-T) z * T z ∂μ) = 0 := by
  intro μ X kx T
  let R := X-T
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let F (z : ℝ × ℝ) := (X z-Real.sqrt (m z.2)*kx z.1)*(Real.sqrt (m z.2)*kx z.1)
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  have hT : T =ᵐ[μ] fun z => Real.sqrt (m z.2)*kx z.1 := by
    refine (cirRankOneFactorLift_ae hν hr j false false kx).trans ?_
    exact ae_of_all _ fun z => by simp [m, mul_comm]
  have hF : (fun z => R z*T z) =ᵐ[μ] F := by
    filter_upwards [Lp.coeFn_sub X T, hT] with z hr' hz
    change R z = _ at hr'
    rw [hr', Pi.sub_apply, hz]
  have iF : Integrable F (w.prod γ) :=
    hμ ▸ (((Lp.memLp R).integrable_mul (Lp.memLp T)).congr hF)
  have hx : MemLp (X : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp X
  have hKx : ∀ᵐ x ∂w, (∫ y, Real.sqrt (m y)*X (x,y) ∂γ) = kx x :=
    (cirClosedEnergyFactorMoment_ae hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u).symm
  have hm : ∫ y, m y ∂γ = 1 := (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).1
  have him : Integrable m γ := by
    by_contra hn
    rw [integral_undef hn] at hm
    norm_num at hm
  change (∫ z, R z*T z ∂μ) = 0
  rw [integral_congr_ae hF, hμ, integral_prod F iF]
  have hz : (fun x => ∫ y, F (x,y) ∂γ) =ᵐ[w] (0 : ℝ → ℝ) := by
    filter_upwards [hKx, hx.aestronglyMeasurable.prodMk_left, hx.integrable_sq.prod_right_ae]
      with x hK hx' hi
    have hLs : MemLp (fun y => X (x,y)) 2 γ := (memLp_two_iff_integrable_sq hx').mpr hi
    have iP := ((cirGammaFactorMoment_memLp hν hr).2.integrable_mul hLs).mul_const (kx x)
    have iQ := him.mul_const ((kx x)^2)
    have he : (fun y => F (x,y)) =ᵐ[γ]
        fun y => (Real.sqrt (m y)*X (x,y))*kx x-m y*(kx x)^2 := by
      filter_upwards [ae_nonneg_gammaMeasure ν rate] with y hy
      have hm₀ : 0 ≤ m y := div_nonneg (mul_nonneg hr.le hy) (by linarith)
      change F (x,y) = _
      dsimp only [F]
      linear_combination (kx x)^2 * (Real.sq_sqrt hm₀).symm
    change (∫ y, F (x,y) ∂γ) = 0
    rw [integral_congr_ae he]
    have hSub := integral_sub (f := fun y => (Real.sqrt (m y)*X (x,y))*kx x)
      (g := fun y => m y*(kx x)^2) iP iQ
    change (∫ y, (Real.sqrt (m y)*X (x,y))*kx x - m y*(kx x)^2 ∂γ) = _ at hSub
    rw [hSub, integral_mul_const, integral_mul_const, hK, hm, one_mul]
    ring
  exact (integral_congr_ae hz).trans (integral_zero _ _)

/-- The crossed covariance term on the closed zero-marginal graph is
exactly the price transport of the original gamma first moment. -/
theorem cirClosedCentered_covariance_cross_eq {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0)
    (c : ℝ → ℝ) (hc : Measurable c) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    let μ := cirEnergyMeasure ν rate j false
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let k := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    (∫ z, c z.1 * Y z * Real.sqrt z.2 * kx z.1 ∂μ) =
      ∫ x, (c x*ν)*k x*kx x ∂w := by
  intro μ w Y k kx
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  let T := DufetelleMath.MeasureTheory.productL2TensorRight w (cirSqrtFactor_memLp hν hr) kx
  let F (z : ℝ × ℝ) := c z.1 * Y z * Real.sqrt z.2 * kx z.1
  have hY : MemLp (Y : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp Y
  have hI := (hY.integrable_mul (Lp.memLp T)).bdd_mul
    ((hc.comp measurable_fst).aestronglyMeasurable) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hC z.1)
  have iF : Integrable F (w.prod γ) := by
    refine hI.congr ?_
    filter_upwards [DufetelleMath.MeasureTheory.productL2TensorRight_ae w (cirSqrtFactor_memLp hν hr) kx]
      with z hz
    change T z = kx z.1 * Real.sqrt z.2 at hz
    change c z.1 * (Y z * T z) = F z
    rw [hz]
    dsimp only [F]
    ring
  have hv : cirClosedEnergyFactorMoment hν hr j false (cirSqrtFactor_memLp hν hr) 2 u =
      ν • k := by
    rw [cirClosedEnergy_verticalMoment_eq hν hr j false u, hu, sub_zero]
  have hm := cirClosedEnergyFactorMoment_ae hν hr j false (cirSqrtFactor_memLp hν hr) 2 u
  rw [hv] at hm
  change (∫ z, F z ∂μ) = _
  rw [hμ, integral_prod F iF]
  apply integral_congr_ae
  filter_upwards [hm.symm, Lp.coeFn_smul ν k] with x hx hs
  change (∫ y, Real.sqrt y * Y (x,y) ∂γ) = (ν • k : Lp ℝ 2 w) x at hx
  rw [hs, Pi.smul_apply, smul_eq_mul] at hx
  have hF (y : ℝ) : F (x,y) = (c x*kx x) * (Real.sqrt y * Y (x,y)) := by
    dsimp only [F]
    ring
  simp_rw [hF, integral_const_mul, hx]
  ring

/-- In the light stationary pivot, pairing a physical jet with a
square-integrable factor profile and a price weight can be performed
after taking the corresponding gamma moment. -/
theorem cirClosedFactorMoment_integral_pairing {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate)) (i : Fin 3)
    (g : Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    let μ := cirEnergyMeasure ν rate j false
    let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
    let X := cirClosedEnergyGraph_component ν rate μ i u
    let k := cirClosedEnergyFactorMoment hν hr j false hψ i u
    (∫ z, g z.1*ψ z.2*X z ∂μ) = ∫ x, g x*k x ∂w := by
  intro μ w X k
  let γ := gammaMeasure ν rate
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
    (by unfold cirPriceBandWeight; fun_prop)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hμ : μ = w.prod γ := cirLightEnergyMeasure_eq_prod ν rate j
  let T := DufetelleMath.MeasureTheory.productL2TensorRight w hψ g
  let F (z : ℝ × ℝ) := g z.1*ψ z.2*X z
  have hx : MemLp (X : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp X
  have iF : Integrable F (w.prod γ) := by
    refine ((Lp.memLp T).integrable_mul hx).congr ?_
    filter_upwards [DufetelleMath.MeasureTheory.productL2TensorRight_ae w hψ g] with z hz
    change T z*X z = F z
    rw [hz]
  have hk : ∀ᵐ x ∂w, (∫ y, ψ y*X (x,y) ∂γ) = k x :=
    (cirClosedEnergyFactorMoment_ae hν hr j false hψ i u).symm
  change (∫ z, F z ∂μ) = _
  rw [hμ, integral_prod F iF]
  apply integral_congr_ae
  filter_upwards [hk] with x hx'
  have hF (y : ℝ) : F (x,y) = g x*(ψ y*X (x,y)) := by
    dsimp only [F]
    ring
  simp_rw [hF, integral_const_mul, hx']

end DufetelleMath.MathematicalFinance
