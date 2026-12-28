/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockLamperti
import DufetelleMath.MathematicalFinance.LampertiIntegralFlow
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The time-dependent Lamperti coordinate and its generator. -/

open MeasureTheory Set Filter
open scoped Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Normalize the diffusion coefficient on each time slice. -/
noncomputable def timeLampertiCoordinate (ℓ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..x, (ℓ t z)⁻¹

private theorem continuous_timeLamperti_inv {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hPos : ∀ t z, 0 < ℓ t z) (t : ℝ) :
    Continuous (fun z => (ℓ t z)⁻¹) :=
  (hℓ.comp (continuous_const.prodMk continuous_id)).inv₀ (fun z => (hPos t z).ne')

theorem timeLampertiCoordinate_eq_window (ℓ : ℝ → ℝ → ℝ)
    (hPos : ∀ t z, 0 < ℓ t z) (t : ℝ) :
    timeLampertiCoordinate ℓ t = lampertiWindowCoordinate (fun z => (ℓ t z)^2-1) := by
  funext x
  apply intervalIntegral.integral_congr
  intro z _
  change (ℓ t z)⁻¹ = (1+((ℓ t z)^2-1))^(-1/2:ℝ)
  rw [add_sub_cancel,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq (hPos t z).le]

theorem continuous_timeLampertiCoordinate {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hPos : ∀ t z, 0 < ℓ t z) :
    Continuous (Function.uncurry (timeLampertiCoordinate ℓ)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (f := fun t z => (ℓ t z)⁻¹) (hℓ.inv₀ (fun p => (hPos p.1 p.2).ne'))

/-- The inverse coordinate is jointly continuous, with a uniform spatial
Lipschitz constant given by the upper bound of the leverage. -/
theorem exists_timeLampertiCoordinate_orderIso {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hPos : ∀ t z, 0 < ℓ t z)
    {upper : ℝ} (hUpper : ∀ t z, ℓ t z ≤ upper) :
    ∃ F : ℝ → (ℝ ≃o ℝ),
      (∀ t, (F t : ℝ → ℝ) = timeLampertiCoordinate ℓ t) ∧
      Continuous (fun p : ℝ × ℝ => (F p.1).symm p.2) ∧
      ∀ t x y, |(F t).symm x - (F t).symm y| ≤ upper * |x - y| := by
  have hSlice (t : ℝ) : Continuous (ℓ t) := hℓ.comp (continuous_const.prodMk continuous_id)
  choose F hF hLip using fun t =>
    exists_varianceClockLamperti_orderIso (hSlice t) (hPos t) (hUpper t)
  have hFEq (t : ℝ) : (F t : ℝ → ℝ) = timeLampertiCoordinate ℓ t :=
    (hF t).trans (timeLampertiCoordinate_eq_window ℓ hPos t).symm
  refine ⟨F, hFEq, ?_, hLip⟩
  rw [continuous_iff_continuousAt]
  intro p
  let x := (F p.1).symm p.2
  have hx : timeLampertiCoordinate ℓ p.1 x = p.2 := by
    rw [← hFEq p.1]
    exact (F p.1).apply_symm_apply p.2
  let error := fun q : ℝ × ℝ => upper * |q.2 - timeLampertiCoordinate ℓ q.1 x|
  have hError : Continuous error :=
    continuous_const.mul (continuous_snd.sub
      ((continuous_timeLampertiCoordinate hℓ hPos).comp
        (continuous_fst.prodMk continuous_const))).abs
  have hZero : error p = 0 := by simp [error, hx]
  have hBound (q : ℝ × ℝ) : |(F q.1).symm q.2 - x| ≤ error q := by
    simpa only [error, ← hFEq, OrderIso.symm_apply_apply] using hLip q.1 q.2 (F q.1 x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNear : ∀ᶠ q in 𝓝 p, error q < ε :=
    (hError.continuousAt.eventually_lt continuousAt_const) (by rw [hZero]; exact hε)
  filter_upwards [hNear] with q hq
  rw [Real.dist_eq]
  exact (hBound q).trans_lt hq

/-- Differentiation of the inverse profile can be integrated in space.
The local derivative majorant follows from joint continuity on a
compact time-strike rectangle. -/
theorem hasDerivAt_timeLampertiCoordinate_time {ℓ ℓt : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hPos : ∀ t z, 0 < ℓ t z) (hDt : ∀ t z, HasDerivAt (fun s => ℓ s z) (ℓt t z) t)
    (t x : ℝ) :
    HasDerivAt (fun s => timeLampertiCoordinate ℓ s x)
      (∫ z in (0:ℝ)..x, -(ℓt t z)/(ℓ t z)^2) t := by
  let G := fun y : ℝ × ℝ => -(ℓt y.1 y.2)/(ℓ y.1 y.2)^2
  have hG : Continuous G := hℓt.neg.div (hℓ.pow 2) (fun y => pow_ne_zero _ (hPos y.1 y.2).ne')
  let timeBand := Icc (t-1) (t+1)
  let S := timeBand ×ˢ Set.uIcc (0:ℝ) x
  have hcS : IsCompact S := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨B,hB⟩ := (hcS.image hG.norm).bddAbove
  have hBand : timeBand ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hMeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (fun z => (ℓ u z)⁻¹)
      (volume.restrict (Ι (0:ℝ) x)) :=
    Eventually.of_forall (fun u => (continuous_timeLamperti_inv hℓ hPos u).aestronglyMeasurable)
  have hInt : IntervalIntegrable (fun z => (ℓ t z)⁻¹) volume 0 x :=
    (continuous_timeLamperti_inv hℓ hPos t).intervalIntegrable 0 x
  have hMeasG : AEStronglyMeasurable (fun z => G (t,z)) (volume.restrict (Ι (0:ℝ) x)) :=
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDom : ∀ᵐ z ∂volume, z ∈ Ι (0:ℝ) x → ∀ u ∈ timeBand, ‖G (u,z)‖ ≤ B :=
    ae_of_all _ (fun z hz u hu => hB ⟨(u,z),⟨hu,uIoc_subset_uIcc hz⟩,rfl⟩)
  have hDeriv : ∀ᵐ z ∂volume, z ∈ Ι (0:ℝ) x → ∀ u ∈ timeBand,
      HasDerivAt (fun v => (ℓ v z)⁻¹) (G (u,z)) u :=
    ae_of_all _ (fun z _ u _ => (hDt u z).inv (hPos u z).ne')
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hBand hMeas hInt
    hMeasG hDom intervalIntegrable_const hDeriv).2

/-- The generator of the time-dependent Lamperti test is the explicit
time derivative plus the drift in (48.3), before invoking Itô. -/
theorem timeLampertiCoordinate_generator {ℓ ℓt ℓx : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hPos : ∀ t z, 0 < ℓ t z) (hDt : ∀ t z, HasDerivAt (fun s => ℓ s z) (ℓt t z) t)
    (hDx : ∀ t z, HasDerivAt (ℓ t) (ℓx t z) z) (t x Y : ℝ) :
    deriv (fun s => timeLampertiCoordinate ℓ s x) t +
      Y*(ℓ t x)^2/2*
        (deriv (deriv (timeLampertiCoordinate ℓ t)) x-deriv (timeLampertiCoordinate ℓ t) x) =
      (∫ z in (0:ℝ)..x, -(ℓt t z)/(ℓ t z)^2)-Y*(ℓ t x+ℓx t x)/2 := by
  rw [(hasDerivAt_timeLampertiCoordinate_time hℓ hℓt hPos hDt t x).deriv,
    timeLampertiCoordinate_eq_window ℓ hPos t]
  have he := varianceClockLamperti_generator (h := ℓ t) (h' := ℓx t) (hDx t) (hPos t) x Y
  dsimp only at he
  linarith only [he]

/-- The coordinate differs from the identity by a constant in each
wing on which the leverage has been extended to one. -/
theorem timeLampertiCoordinate_sub_eq_on_wings {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hPos : ∀ t z, 0 < ℓ t z)
    {t a b : ℝ} (hOne : ∀ x ∈ Set.uIcc a b, ℓ t x = 1) :
    timeLampertiCoordinate ℓ t b-b = timeLampertiCoordinate ℓ t a-a := by
  have hC := continuous_timeLamperti_inv hℓ hPos t
  have hIntegral : (∫ z in a..b, (ℓ t z)⁻¹) = b-a := by
    calc
      _ = ∫ z in a..b, (1:ℝ) := intervalIntegral.integral_congr (fun z hz => by rw [hOne z hz,inv_one])
      _ = _ := by simp
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable 0 a) (hC.intervalIntegrable a b)
  change timeLampertiCoordinate ℓ t a+(∫ z in a..b, (ℓ t z)⁻¹) =
    timeLampertiCoordinate ℓ t b at hAdd
  rw [hIntegral] at hAdd
  linarith only [hAdd]

/-- The time derivative of the coordinate, written as an integral
of the derivative of the inverse leverage. -/
noncomputable def timeLampertiVelocity (ℓ ℓt : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, -(ℓt t z) / (ℓ t z)^2

private theorem continuous_timeLampertiVelocity {ℓ ℓt : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hPos : ∀ t z, 0 < ℓ t z) :
    Continuous (Function.uncurry (timeLampertiVelocity ℓ ℓt)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (f := fun t z => -(ℓt t z) / (ℓ t z)^2)
    (hℓt.neg.div (hℓ.pow 2) (fun p => pow_ne_zero _ (hPos p.1 p.2).ne'))

private theorem abs_sub_timeLampertiVelocity_le {ℓ ℓt : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hPos : ∀ t z, 0 < ℓ t z) {t B : ℝ}
    (hBound : ∀ z, |-(ℓt t z) / (ℓ t z)^2| ≤ B) (x y : ℝ) :
    |timeLampertiVelocity ℓ ℓt t x - timeLampertiVelocity ℓ ℓt t y| ≤ B * |x-y| := by
  let g := fun z => -(ℓt t z) / (ℓ t z)^2
  have hG : Continuous g := (hℓt.neg.div (hℓ.pow 2)
    (fun p => pow_ne_zero _ (hPos p.1 p.2).ne')).comp (continuous_const.prodMk continuous_id)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hG.intervalIntegrable 0 y) (hG.intervalIntegrable y x)
  have hEq : timeLampertiVelocity ℓ ℓt t x - timeLampertiVelocity ℓ ℓt t y =
      ∫ z in y..x, g z := by
    unfold timeLampertiVelocity
    linarith only [hAdd]
  rw [hEq]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (f := g) (C := B)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hBound z)

/-- The exact additive drift after changing to the time-dependent
Lamperti coordinate. -/
noncomputable def timeLampertiDrift (ℓ ℓt ℓx : ℝ → ℝ → ℝ) (Y : ℝ → ℝ)
    (X : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ :=
  timeLampertiVelocity ℓ ℓt t (X t z) - Y t * (ℓ t (X t z) + ℓx t (X t z)) / 2

/-- Solve the additive integral equation in (48.3) for each prescribed
continuous input and factor. The space bounds are on the velocity
integrand and the derivative of the spatial drift profile. -/
theorem existsUnique_timeLampertiFlow {ℓ ℓt ℓx ℓxx : ℝ → ℝ → ℝ} {Y : ℝ → ℝ}
    {T upper B C M : ℝ} (hT : 0 ≤ T)
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hℓx : Continuous (Function.uncurry ℓx)) (hY : Continuous Y)
    (hPos : ∀ t x, 0 < ℓ t x) (hUpper : ∀ t x, ℓ t x ≤ upper)
    (hDx : ∀ t x, HasDerivAt (ℓ t) (ℓx t x) x)
    (hDxx : ∀ t x, HasDerivAt (ℓx t) (ℓxx t x) x)
    (hB : ∀ t ∈ Icc 0 T, ∀ x, |-(ℓt t x) / (ℓ t x)^2| ≤ B)
    (hC : ∀ t ∈ Icc 0 T, ∀ x, |ℓx t x + ℓxx t x| ≤ C)
    (hM : ∀ t ∈ Icc 0 T, |Y t| ≤ M) :
    ∃ F : ℝ → (ℝ ≃o ℝ),
      (∀ t, (F t : ℝ → ℝ) = timeLampertiCoordinate ℓ t) ∧
      Continuous (fun p : ℝ × ℝ => (F p.1).symm p.2) ∧
      ∀ input : C(Icc (0 : ℝ) T, ℝ),
        ∃! Z : C(Icc (0 : ℝ) T, ℝ), ∀ t : Icc (0 : ℝ) T,
          Z t = input t + ∫ s in (0 : ℝ)..(t : ℝ),
            timeLampertiDrift ℓ ℓt ℓx Y (fun r z => (F r).symm z)
              s (Z (projIcc 0 T hT s)) := by
  obtain ⟨F, hF, hX, hLip⟩ := exists_timeLampertiCoordinate_orderIso hℓ hPos hUpper
  let X := fun t z => (F t).symm z
  let drift := timeLampertiDrift ℓ ℓt ℓx Y X
  have hPair : Continuous (fun p : ℝ × ℝ => (p.1, X p.1 p.2)) :=
    continuous_fst.prodMk hX
  have hCont : Continuous (Function.uncurry drift) :=
    ((continuous_timeLampertiVelocity hℓ hℓt hPos).comp hPair).sub
      (((hY.comp continuous_fst).mul ((hℓ.add hℓx).comp hPair)).div_const 2)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hUpper₀ : 0 ≤ upper := (hPos 0 0).le.trans (hUpper 0 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 h0 0)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0 h0 0)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0)
  have hDrift (t : ℝ) (ht : t ∈ Icc 0 T) (x y : ℝ) :
      |drift t x - drift t y| ≤ (upper * (B + M * C / 2)) * |x-y| := by
    let profile := fun u => ℓ t u + ℓx t u
    have hD (u : ℝ) : HasDerivAt profile (ℓx t u + ℓxx t u) u :=
      (hDx t u).add (hDxx t u)
    have hProfile : |profile (X t x) - profile (X t y)| ≤ C * |X t x - X t y| := by
      simpa only [Real.norm_eq_abs] using
        (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun u _ => (hD u).differentiableAt)
          (fun u _ => by rw [(hD u).deriv, Real.norm_eq_abs]; exact hC t ht u)
          (mem_univ (X t y)) (mem_univ (X t x))
    have hYBound : |Y t| / 2 ≤ M / 2 := by linarith only [hM t ht]
    have hVelocity := abs_sub_timeLampertiVelocity_le hℓ hℓt hPos (hB t ht) (X t x) (X t y)
    have hAbs : |Y t / 2 * (profile (X t x) - profile (X t y))| ≤
        M / 2 * (C * |X t x - X t y|) := by
      rw [abs_mul, abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
      exact mul_le_mul hYBound hProfile (abs_nonneg _) (by positivity)
    change |timeLampertiVelocity ℓ ℓt t (X t x) - Y t * profile (X t x) / 2 -
      (timeLampertiVelocity ℓ ℓt t (X t y) - Y t * profile (X t y) / 2)| ≤ _
    calc
      _ = |(timeLampertiVelocity ℓ ℓt t (X t x) - timeLampertiVelocity ℓ ℓt t (X t y)) -
        Y t / 2 * (profile (X t x) - profile (X t y))| := by ring_nf
      _ ≤ |timeLampertiVelocity ℓ ℓt t (X t x) - timeLampertiVelocity ℓ ℓt t (X t y)| +
          |Y t / 2 * (profile (X t x) - profile (X t y))| := by
        rw [sub_eq_add_neg (_ - _) _, ← abs_neg (Y t / 2 * _)]
        exact abs_add_le _ _
      _ ≤ B * |X t x - X t y| + M / 2 * (C * |X t x - X t y|) := add_le_add hVelocity hAbs
      _ = (B + M * C / 2) * |X t x - X t y| := by ring
      _ ≤ (B + M * C / 2) * (upper * |x - y|) :=
        mul_le_mul_of_nonneg_left (hLip t x y) (by positivity)
      _ = _ := by ring
  exact ⟨F, hF, hX, fun input =>
    existsUnique_continuous_lampertiIntegralFlow hT (by positivity) input drift hCont hDrift⟩

/-- The inverse coordinate has derivative equal to the leverage,
evaluated at the physical position. -/
theorem hasDerivAt_timeLampertiCoordinate_inverse {ℓ : ℝ → ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hPos : ∀ t z, 0 < ℓ t z)
    {t : ℝ} (F : ℝ ≃o ℝ) (hF : (F : ℝ → ℝ) = timeLampertiCoordinate ℓ t) (z : ℝ) :
    HasDerivAt F.symm (ℓ t (F.symm z)) z := by
  have hSlice : Continuous (ℓ t) := hℓ.comp (continuous_const.prodMk continuous_id)
  have hDF : HasDerivAt (F : ℝ → ℝ) (ℓ t (F.symm z))⁻¹ (F.symm z) := by
    rw [hF, timeLampertiCoordinate_eq_window ℓ hPos t]
    exact hasDerivAt_varianceClockLamperti hSlice (hPos t) (F.symm z)
  simpa only [inv_inv] using hDF.of_local_left_inverse F.symm.continuous.continuousAt
    (inv_ne_zero (hPos _ _).ne') (Eventually.of_forall F.apply_symm_apply)

/-- The spatial derivative of the additive drift is the physical
derivative times the first derivative of the inverse coordinate. -/
theorem hasDerivAt_timeLampertiDrift {ℓ ℓt ℓx ℓxx : ℝ → ℝ → ℝ} {Y : ℝ → ℝ}
    (hℓ : Continuous (Function.uncurry ℓ)) (hℓt : Continuous (Function.uncurry ℓt))
    (hPos : ∀ t z, 0 < ℓ t z)
    (hDx : ∀ t x, HasDerivAt (ℓ t) (ℓx t x) x)
    (hDxx : ∀ t x, HasDerivAt (ℓx t) (ℓxx t x) x)
    (F : ℝ → (ℝ ≃o ℝ)) (hF : ∀ t, (F t : ℝ → ℝ) = timeLampertiCoordinate ℓ t)
    (t z : ℝ) :
    let x := (F t).symm z
    HasDerivAt (timeLampertiDrift ℓ ℓt ℓx Y (fun r u => (F r).symm u) t)
      (ℓ t x * (-(ℓt t x) / (ℓ t x)^2 - Y t * (ℓx t x + ℓxx t x) / 2)) z := by
  intro x
  have hX := hasDerivAt_timeLampertiCoordinate_inverse hℓ hPos (F t) (hF t) z
  let g := fun u => -(ℓt t u) / (ℓ t u)^2
  have hG : Continuous g := (hℓt.neg.div (hℓ.pow 2)
    (fun p => pow_ne_zero _ (hPos p.1 p.2).ne')).comp (continuous_const.prodMk continuous_id)
  have hV : HasDerivAt (timeLampertiVelocity ℓ ℓt t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hProfile := (((hDx t x).add (hDxx t x)).const_mul (Y t)).div_const 2
  have h := (hV.sub hProfile).comp z hX
  convert h using 1
  · rfl
  · exact mul_comm _ _

end DufetelleMath.MathematicalFinance
