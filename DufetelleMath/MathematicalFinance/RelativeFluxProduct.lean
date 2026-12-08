import DufetelleMath.MathematicalFinance.RelativeCrossFlux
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

end DufetelleMath.MathematicalFinance.RelativeFlux
