/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CalibratedFluxBridge
import LSV.PositiveFactor.Scaffold.RegularizedPointwise
import Foundations.MeasureTheory.MixedDensityConvergence

/-! covariance and drift fluxes in physical coordinates, still
integrated in the log cylinder. Correlation is a bounded Borel multiplier. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston OriginalLSVCoefficientValues

/-- Congruence of strong flux limits on the reference cylinder. -/
theorem positive_flux_congr {T : ℝ} {f g : PositiveSpaceTime → ℝ}
    {fn gn : ℕ → PositiveSpaceTime → ℝ} (h : FluxConvergesL1 T fn f)
    (he : f =ᵐ[positiveCylinder T] g)
    (hen : ∀ n, fn n =ᵐ[positiveCylinder T] gn n) :
    FluxConvergesL1 T gn g := by
  refine ⟨h.integrable.congr he, fun n => (h.approximants_integrable n).congr (hen n), ?_⟩
  apply h.tendsto.congr'
  exact Eventually.of_forall (fun n => integral_congr_ae (by
    filter_upwards [he,hen n] with w hw hn
    rw [hw,hn]))

/-- The actual price variance times the density; the scalar local variance
is fixed across the approximants. -/
theorem positive_price_flux_L1 (T : ℝ)
    (dn : ℕ → OriginalLSVCoefficientValues) (d : OriginalLSVCoefficientValues)
    (pn : ℕ → PositiveSpaceTime → ℝ) (p : PositiveSpaceTime → ℝ)
    (ha : ∀ n, (dn n).a = d.a) (B : ℝ)
    (hB : ∀ᵐ w ∂positiveCylinder T, |d.a (w.1,w.2.1)| ≤ B)
    (h : FluxConvergesL1 T (fun n => (dn n).wholeSpaceCompletedFlux (pn n))
      (d.wholeSpaceCompletedFlux p)) :
    FluxConvergesL1 T (fun n w => (dn n).wholeSpaceEffectiveVariance (pn n) w*pn n w)
      (fun w => d.wholeSpaceEffectiveVariance p w*p w) := by
  let a := fun w : PositiveSpaceTime => d.a (w.1,w.2.1)
  have hm : Measurable a := d.a_measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have hx := h.mul_bounded (fun _ => a) a B (fun _ => hm) hm (fun _ => hB)
    (ae_of_all _ (fun _ => tendsto_const_nhds))
  apply positive_flux_congr hx
  · exact ae_of_all _ (fun w => d.wholeSpacePriceFlux_eq_density p w)
  · intro n
    exact ae_of_all _ (fun w => by
      change d.a (w.1,w.2.1)*(dn n).wholeSpaceCompletedFlux (pn n) w = _
      rw [← ha n]
      exact (dn n).wholeSpacePriceFlux_eq_density (pn n) w)

/-- Mixed covariance from strong convergence of the two diagonal fluxes.
The multiplier is rho(t,x,y), not a constant and not a derivative. -/
theorem positive_mixed_flux_L1 (T : ℝ)
    (pn An Bn rn : ℕ → PositiveSpaceTime → ℝ) (p A B r : PositiveSpaceTime → ℝ)
    (hp0 : ∀ w, 0 ≤ p w) (hpn0 : ∀ n w, 0 ≤ pn n w)
    (hAn : ∀ n, ∀ᵐ w ∂positiveCylinder T, 0 ≤ An n w)
    (hBn : ∀ n, ∀ᵐ w ∂positiveCylinder T, 0 ≤ Bn n w)
    (hA : ∀ᵐ w ∂positiveCylinder T, 0 ≤ A w)
    (hB : ∀ᵐ w ∂positiveCylinder T, 0 ≤ B w)
    (ha : FluxConvergesL1 T (fun n w => An n w*pn n w) (fun w => A w*p w))
    (hb : FluxConvergesL1 T (fun n w => Bn n w*pn n w) (fun w => B w*p w))
    (hrn : ∀ n, Measurable (rn n)) (hr : Measurable r)
    (hrB : ∀ n, ∀ᵐ w ∂positiveCylinder T, |rn n w| ≤ 1)
    (hrt : ∀ᵐ w ∂positiveCylinder T, Tendsto (fun n => rn n w) atTop (𝓝 (r w))) :
    FluxConvergesL1 T (fun n w => rn n w*Real.sqrt (An n w)*Real.sqrt (Bn n w)*pn n w)
      (fun w => r w*Real.sqrt (A w)*Real.sqrt (B w)*p w) := by
  obtain ⟨hi,hin,hconv⟩ := sqrt_product_L1_tendsto
    (fun n w => An n w*pn n w) (fun n w => Bn n w*pn n w)
    (fun w => A w*p w) (fun w => B w*p w)
    ha.approximants_integrable hb.approximants_integrable ha.integrable hb.integrable
    (fun n => (hAn n).mono (fun w hw => mul_nonneg hw (hpn0 n w)))
    (fun n => (hBn n).mono (fun w hw => mul_nonneg hw (hpn0 n w)))
    (hA.mono (fun w hw => mul_nonneg hw (hp0 w)))
    (hB.mono (fun w hw => mul_nonneg hw (hp0 w))) ha.tendsto hb.tendsto
  have hx : FluxConvergesL1 T
      (fun n w => Real.sqrt (An n w*pn n w)*Real.sqrt (Bn n w*pn n w))
      (fun w => Real.sqrt (A w*p w)*Real.sqrt (B w*p w)) := ⟨hi,hin,hconv⟩
  have hc := hx.mul_bounded rn r 1 hrn hr hrB hrt
  have he (c a b v : ℝ) (hv : 0 ≤ v) :
      c*(Real.sqrt (a*v)*Real.sqrt (b*v)) = c*Real.sqrt a*Real.sqrt b*v := by
    rw [Real.sqrt_mul' _ hv,Real.sqrt_mul' _ hv]
    calc
      _ = c*Real.sqrt a*Real.sqrt b*(Real.sqrt v)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hv]
  exact positive_flux_congr hc (ae_of_all _ (fun w => he _ _ _ _ (hp0 w)))
    (fun n => ae_of_all _ (fun w => he _ _ _ _ (hpn0 n w)))

/-- Physical diffusion after the inverse logarithmic transformation. -/
def positivePhysicalVariance (s ε y : ℝ) : ℝ := s^2*y^2/(y+ε)

theorem positive_physical_variance_bound (s S ε y : ℝ)
    (hs : 0 ≤ s) (hS : s ≤ S) (hy : 0 < y) (he : 0 ≤ ε) :
    0 ≤ positivePhysicalVariance s ε y ∧ positivePhysicalVariance s ε y ≤ S^2*y := by
  have hd : 0 < y+ε := add_pos_of_pos_of_nonneg hy he
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd.le,?_⟩
  have hs2 : s^2 ≤ S^2 := (sq_le_sq₀ hs (hs.trans hS)).2 hS
  unfold positivePhysicalVariance
  apply (div_le_iff₀ hd).2
  calc
    s^2*y^2 ≤ S^2*y^2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
    _ ≤ S^2*y*(y+ε) := by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg S) hy.le) he]

theorem positive_physical_variance_tendsto (s y : ℝ) (hy : 0 < y)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => positivePhysicalVariance s (ε n) y) atTop (𝓝 (s^2*y)) := by
  have hn : Tendsto (fun _ : ℕ => s^2*y^2) atTop (𝓝 (s^2*y^2)) := tendsto_const_nhds
  have hd := he.const_add y
  rw [add_zero] at hd
  have h := hn.div hd hy.ne'
  have heq : s^2*y^2/y = s^2*y := by field_simp [hy.ne'] <;> ring
  rw [heq] at h
  exact h

/-- The inverse log diffusion converges to the target coefficient. The
positive-moment envelope comes from P2, and is not an inverse-y moment. -/
theorem positive_inverse_log_diffusion_tendsto (s y : ℝ) (hs : 0 < s) (hy : 0 < y)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (he0 : ∀ n, 0 ≤ ε n) :
    Tendsto (fun n => ((positiveLogEta s (ε n) y)^2)⁻¹) atTop (𝓝 (y/s^2)) := by
  have ht := (he.const_add y).div_const (s^2)
  rw [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n => by
    change (y + ε n) / s ^ 2 = ((positiveLogEta s (ε n) y) ^ 2)⁻¹
    rw [positiveLogEta_sq s (ε n) y hy (he0 n), inv_div])

end
end LSV.PositiveFactor.Scaffold
