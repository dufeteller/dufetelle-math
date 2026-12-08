import DufetelleMath.MathematicalFinance.RelativeCrossFlux
import DufetelleMath.MathematicalFinance.FibreBoundedMean
import Mathlib.MeasureTheory.Integral.Prod

/-! Lift the relative flux remainder bounds to the product of the price and factor spaces. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance.RelativeFlux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite ν]

private theorem flux_on_product_measurable {p w : X × Y → ℝ}
    (hp : AEStronglyMeasurable p (μ.prod ν)) (hw : AEStronglyMeasurable w (μ.prod ν)) :
    AEStronglyMeasurable (fun z : X × Y => flux ν (fun y => p (z.1, y))
      (fun y => w (z.1, y)) z.2) (μ.prod ν) :=
  ((hp.integral_prod_right'.div₀ hw.integral_prod_right').comp_fst).mul hw

private theorem lifted_mean_measurable {w g : X × Y → ℝ}
    (hw : AEStronglyMeasurable w (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν)) :
    AEStronglyMeasurable (fun z : X × Y => mean ν (fun y => w (z.1, y))
      (fun y => g (z.1, y))) (μ.prod ν) :=
  (((hw.mul hg).integral_prod_right').div₀ hw.integral_prod_right').comp_fst

variable [SFinite μ]

private theorem integral_of_fibre_bound {f p : X × Y → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hbound : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν ∧
      (∫ y, |f (x, y)| ∂ν) ≤ C * ∫ y, p (x, y) ∂ν) :
    Integrable f (μ.prod ν) ∧ (∫ z, |f z| ∂μ.prod ν) ≤ C * ∫ z, p z ∂μ.prod ν := by
  have hcontrol := hp.integral_prod_left.const_mul C
  have hm : AEStronglyMeasurable (fun x => ∫ y, |f (x, y)| ∂ν) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm.integral_prod_right'
  have hle : ∀ᵐ x ∂μ, (∫ y, |f (x, y)| ∂ν) ≤ C * ∫ y, p (x, y) ∂ν := hbound.mono fun _ hx => hx.2
  have hi := hcontrol.mono' hm (by
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact hx)
  have hfi : Integrable f (μ.prod ν) := (integrable_prod_iff hf).mpr
    ⟨hbound.mono fun _ hx => hx.1, by simpa only [Real.norm_eq_abs] using hi⟩
  refine ⟨hfi, ?_⟩
  rw [integral_prod (fun z => |f z|) hfi.abs, integral_prod p hp, ← integral_const_mul]
  exact integral_mono_ae hi hcontrol hle

/-- The diagonal and mixed remainders have uniform integrated quadratic bounds
on a product space. The weighted density only needs to be integrable on almost
every fibre, and its moment must be positive wherever the price marginal is
positive. Fibres of zero price mass contribute zero to both remainders. -/
theorem integral_product_remainders {p w u j : X × Y → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hsmall : e ≤ 1 / 16) (hp : Integrable p (μ.prod ν))
    (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν)
    (hpn : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z) (hwn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (hactive : ∀ᵐ x ∂μ, (0 < ∫ y, p (x, y) ∂ν) → 0 < ∫ y, w (x, y) ∂ν)
    (hu : AEStronglyMeasurable u (μ.prod ν)) (hj : AEStronglyMeasurable j (μ.prod ν))
    (huB : ∀ᵐ z ∂μ.prod ν, |u z| ≤ e) (hjB : ∀ᵐ z ∂μ.prod ν, |j z| ≤ e) :
    let R := fun z : X × Y => relativeRemainder ν (fun y => p (z.1, y)) (fun y => w (z.1, y))
      (fun y => u (z.1, y)) (fun y => j (z.1, y)) z.2
    let S := fun z : X × Y => crossRemainder ν (fun y => p (z.1, y)) (fun y => w (z.1, y))
      (fun y => u (z.1, y)) (fun y => j (z.1, y)) z.2
    (Integrable R (μ.prod ν) ∧ (∫ z, |R z| ∂μ.prod ν) ≤ 32 * e ^ 2 * ∫ z, p z ∂μ.prod ν) ∧
      (Integrable S (μ.prod ν) ∧ (∫ z, |S z| ∂μ.prod ν) ≤ 40 * e ^ 2 * ∫ z, p z ∂μ.prod ν) := by
  dsimp only
  have huf : AEStronglyMeasurable (fun z => 1 + u z) (μ.prod ν) := aestronglyMeasurable_const.add hu
  have hjf : AEStronglyMeasurable (fun z => 1 + j z) (μ.prod ν) := aestronglyMeasurable_const.add hj
  have hpu := hp.aestronglyMeasurable.mul huf
  have hwuj := hw.mul (huf.mul hjf)
  have hF := flux_on_product_measurable hp.aestronglyMeasurable hw
  have hG := flux_on_product_measurable hpu hwuj
  have ha := lifted_mean_measurable hp.aestronglyMeasurable hu
  have hb := lifted_mean_measurable hw (hu.add hj)
  have hlinear := ((ha.add hu).add hj).sub hb
  have hcross := hu.add (((ha.add hj).sub hb).mul_const (2 : ℝ)⁻¹)
  have hone : AEStronglyMeasurable (fun _ : X × Y => (1 : ℝ)) (μ.prod ν) :=
    aestronglyMeasurable_const
  have hR := hG.sub (hF.mul (hone.add hlinear))
  have hS := (Real.continuous_sqrt.comp_aestronglyMeasurable (hG.mul hpu)).sub
    ((Real.continuous_sqrt.comp_aestronglyMeasurable (hF.mul hp.aestronglyMeasurable)).mul
      (hone.add hcross))
  suffices h : ∀ᵐ x ∂μ,
      (Integrable (relativeRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
          (fun y => u (x, y)) (fun y => j (x, y))) ν ∧
        (∫ y, |relativeRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
          (fun y => u (x, y)) (fun y => j (x, y)) y| ∂ν) ≤ 32 * e ^ 2 * ∫ y, p (x, y) ∂ν) ∧
      (Integrable (crossRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
          (fun y => u (x, y)) (fun y => j (x, y))) ν ∧
        (∫ y, |crossRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
          (fun y => u (x, y)) (fun y => j (x, y)) y| ∂ν) ≤ 40 * e ^ 2 * ∫ y, p (x, y) ∂ν) from
    ⟨integral_of_fibre_bound hR hp (h.mono fun _ hx => hx.1),
      integral_of_fibre_bound hS hp (h.mono fun _ hx => hx.2)⟩
  filter_upwards [hp.prod_right_ae, hwInt, Measure.ae_ae_of_ae_prod hpn, Measure.ae_ae_of_ae_prod hwn, hactive,
    hu.prodMk_left, hj.prodMk_left, Measure.ae_ae_of_ae_prod huB, Measure.ae_ae_of_ae_prod hjB] with
      x hpx hwx hpnx hwnx hax hux hjx huBx hjBx
  by_cases hq : 0 < ∫ y, p (x, y) ∂ν
  · exact ⟨integral_relativeRemainder ν he hsmall hpx hwx hpnx hwnx hq (hax hq) hux hjx huBx hjBx,
      integral_crossRemainder ν he hsmall hpx hwx hpnx hwnx hq (hax hq) hux hjx huBx hjBx⟩
  · have hq0 := le_antisymm (not_lt.mp hq) (integral_nonneg_of_ae hpnx)
    have hp0 := (integral_eq_zero_iff_of_nonneg_ae hpnx hpx).mp hq0
    have hq' : (∫ y, p (x, y) * (1 + u (x, y)) ∂ν) = 0 := by
      rw [← integral_zero Y ℝ]
      apply integral_congr_ae
      filter_upwards [hp0] with y hy
      simp [hy]
    have hR0 : relativeRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
        (fun y => u (x, y)) (fun y => j (x, y)) = 0 := by
      funext y
      simp [relativeRemainder, flux, hq0, hq']
    have hS0 : crossRemainder ν (fun y => p (x, y)) (fun y => w (x, y))
        (fun y => u (x, y)) (fun y => j (x, y)) = 0 := by
      funext y
      simp [crossRemainder, crossFlux, flux, hq0, hq']
    simp [hR0, hS0, hq0]

/-- The diagonal flux evaluated at a price-factor point in the product. -/
noncomputable def productFlux (ν : Measure Y) (p w : X × Y → ℝ) (z : X × Y) : ℝ :=
  flux ν (fun y => p (z.1, y)) (fun y => w (z.1, y)) z.2

/-- The off-diagonal flux on the product. -/
noncomputable def productCrossFlux (ν : Measure Y) (p w : X × Y → ℝ) (z : X × Y) : ℝ :=
  √(productFlux ν p w z * p z)

/-- Both fluxes are integrable, even if the weighted moment is only integrable
fibre by fibre. -/
theorem integrable_productFluxes {p w : X × Y → ℝ} (hp : Integrable p (μ.prod ν))
    (hw : AEStronglyMeasurable w (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν)
    (hpn : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z) (hwn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (hactive : ∀ᵐ x ∂μ, (0 < ∫ y, p (x, y) ∂ν) → 0 < ∫ y, w (x, y) ∂ν) :
    Integrable (productFlux ν p w) (μ.prod ν) ∧ Integrable (productCrossFlux ν p w) (μ.prod ν) := by
  have hF : AEStronglyMeasurable (productFlux ν p w) (μ.prod ν) :=
    flux_on_product_measurable hp.aestronglyMeasurable hw
  have hG : AEStronglyMeasurable (productCrossFlux ν p w) (μ.prod ν) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hF.mul hp.aestronglyMeasurable)
  suffices h : ∀ᵐ x ∂μ,
      (Integrable (fun y => productFlux ν p w (x, y)) ν ∧
        (∫ y, |productFlux ν p w (x, y)| ∂ν) ≤ 1 * ∫ y, p (x, y) ∂ν) ∧
      (Integrable (fun y => productCrossFlux ν p w (x, y)) ν ∧
        (∫ y, |productCrossFlux ν p w (x, y)| ∂ν) ≤ 1 * ∫ y, p (x, y) ∂ν) from
    ⟨(integral_of_fibre_bound hF hp (h.mono fun _ hx => hx.1)).1,
      (integral_of_fibre_bound hG hp (h.mono fun _ hx => hx.2)).1⟩
  filter_upwards [hp.prod_right_ae, hwInt, Measure.ae_ae_of_ae_prod hpn, Measure.ae_ae_of_ae_prod hwn, hactive]
    with x hpx hwx hpnx hwnx hax
  have hq : 0 ≤ ∫ y, p (x, y) ∂ν := integral_nonneg_of_ae hpnx
  by_cases hqpos : 0 < ∫ y, p (x, y) ∂ν
  · have hA := hax hqpos
    have hi : Integrable (fun y => productFlux ν p w (x, y)) ν :=
      hwx.const_mul ((∫ y, p (x, y) ∂ν) / ∫ y, w (x, y) ∂ν)
    have hpos : ∀ᵐ y ∂ν, 0 ≤ productFlux ν p w (x, y) :=
      hwnx.mono fun _ h => mul_nonneg (div_nonneg hq hA.le) h
    have hmass : (∫ y, |productFlux ν p w (x, y)| ∂ν) = ∫ y, p (x, y) ∂ν := by
      refine (integral_congr_ae (hpos.mono fun _ h => abs_of_nonneg h)).trans ?_
      simpa only [productFlux] using integral_flux ν (fun y => p (x, y)) (fun y => w (x, y)) hA.ne'
    obtain ⟨hj, hmix⟩ := integral_crossFlux_le_mass ν hpx hwx hpnx hwnx hq hA
    refine ⟨⟨hi, by rw [hmass, one_mul]⟩, hj, ?_⟩
    rw [one_mul]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y =>
      abs_of_nonneg (Real.sqrt_nonneg (productFlux ν p w (x, y) * p (x, y))))).trans_le hmix
  · have hq0 := le_antisymm (not_lt.mp hqpos) hq
    have hF0 : (fun y => productFlux ν p w (x, y)) = 0 := by
      funext y
      simp [productFlux, flux, hq0]
    have hG0 : (fun y => productCrossFlux ν p w (x, y)) = 0 := by
      funext y
      simp [productCrossFlux, productFlux, flux, hq0]
    refine ⟨⟨by rw [hF0]; exact integrable_zero _ _ _, ?_⟩,
      by rw [hG0]; exact integrable_zero _ _ _, ?_⟩
    · simp [productFlux, flux, hq0]
    · simp [productCrossFlux, productFlux, flux, hq0]

/-- The exact diagonal and mixed formulae on the product. On null fibres the
new and reference fluxes both vanish. -/
theorem productFlux_relative_eq {p w u j : X × Y → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hsmall : e ≤ 1 / 16) (hp : Integrable p (μ.prod ν))
    (hwInt : ∀ᵐ x ∂μ, Integrable (fun y => w (x, y)) ν)
    (hpn : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z) (hwn : ∀ᵐ z ∂μ.prod ν, 0 ≤ w z)
    (hactive : ∀ᵐ x ∂μ, (0 < ∫ y, p (x, y) ∂ν) → 0 < ∫ y, w (x, y) ∂ν)
    (hu : AEStronglyMeasurable u (μ.prod ν)) (hj : AEStronglyMeasurable j (μ.prod ν))
    (huB : ∀ᵐ z ∂μ.prod ν, |u z| ≤ e) (hjB : ∀ᵐ z ∂μ.prod ν, |j z| ≤ e) :
    ∀ᵐ z ∂μ.prod ν,
      let q := (1 + liftedMean (ν := ν) p u z) * (1 + j z) /
        (1 + liftedMean (ν := ν) w (u + j) z + liftedMean (ν := ν) w (u * j) z)
      let p' := fun t => p t * (1 + u t)
      let w' := fun t => w t * ((1 + u t) * (1 + j t))
      productFlux ν p' w' z = productFlux ν p w z * ((1 + u z) * q) ∧
        productCrossFlux ν p' w' z = productCrossFlux ν p w z * ((1 + u z) * √q) := by
  let p' := fun t => p t * (1 + u t)
  let w' := fun t => w t * ((1 + u t) * (1 + j t))
  let q : X × Y → ℝ := fun z => (1 + liftedMean (ν := ν) p u z) * (1 + j z) /
    (1 + liftedMean (ν := ν) w (u + j) z + liftedMean (ν := ν) w (u * j) z)
  have hfibre : ∀ᵐ x ∂μ, ∀ y, productFlux ν p' w' (x, y) =
      productFlux ν p w (x, y) * ((1 + u (x, y)) * q (x, y)) := by
    filter_upwards [hp.prod_right_ae, hwInt, Measure.ae_ae_of_ae_prod hpn, Measure.ae_ae_of_ae_prod hwn,
      hactive, hu.prodMk_left, hj.prodMk_left, Measure.ae_ae_of_ae_prod huB,
      Measure.ae_ae_of_ae_prod hjB] with x hpx hwx hpnx hwnx hax hux hjx huBx hjBx
    by_cases hq : 0 < ∫ y, p (x, y) ∂ν
    · obtain ⟨_, _, _, h⟩ :=
        flux_relative_eq_and_bounds ν he hsmall hpx hwx hpnx hwnx hq (hax hq) hux hjx huBx hjBx
      intro y
      let a := liftedMean (ν := ν) p u (x, y)
      let b := liftedMean (ν := ν) w (u + j) (x, y)
      let c := liftedMean (ν := ν) w (u * j) (x, y)
      have hf : productFlux ν p' w' (x, y) = productFlux ν p w (x, y) *
          ((1 + a) * (1 + u (x, y)) * (1 + j (x, y)) / (1 + b + c)) := h y
      change productFlux ν p' w' (x, y) = productFlux ν p w (x, y) *
        ((1 + u (x, y)) * ((1 + a) * (1 + j (x, y)) / (1 + b + c)))
      rw [hf]
      ring
    · have hq0 := le_antisymm (not_lt.mp hq) (integral_nonneg_of_ae hpnx)
      have hp0 := (integral_eq_zero_iff_of_nonneg_ae hpnx hpx).mp hq0
      have hp' : (∫ y, p' (x, y) ∂ν) = 0 := by
        rw [← integral_zero Y ℝ]
        apply integral_congr_ae
        filter_upwards [hp0] with y hy
        simp [p', hy]
      intro y
      simp [productFlux, flux, hq0, hp']
  have hmass : ∀ᵐ x ∂μ, 0 ≤ (∫ y, p (x, y) ∂ν) / ∫ y, w (x, y) ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hpn, Measure.ae_ae_of_ae_prod hwn] with _ hpx hwx
    exact div_nonneg (integral_nonneg_of_ae hpx) (integral_nonneg_of_ae hwx)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfibre, Measure.quasiMeasurePreserving_fst.ae hmass,
    huB, hpn, hwn] with z hz hm hbu hpz hwz
  have hf := hz z.2
  change productFlux ν p' w' z = productFlux ν p w z * ((1 + u z) * q z) ∧ _
  refine ⟨hf, ?_⟩
  have hf0 : 0 ≤ productFlux ν p w z := mul_nonneg hm hwz
  have hu0 : 0 ≤ 1 + u z := by linarith [(abs_le.mp hbu).1]
  unfold productCrossFlux
  rw [hf, show productFlux ν p w z * ((1 + u z) * q z) * p' z =
    (productFlux ν p w z * p z) * ((1 + u z) ^ 2 * q z) by unfold p'; ring]
  rw [Real.sqrt_mul (mul_nonneg hf0 hpz), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu0]

end DufetelleMath.MathematicalFinance.RelativeFlux
