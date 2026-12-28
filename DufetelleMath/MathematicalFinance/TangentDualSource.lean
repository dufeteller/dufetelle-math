/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyNegativeSobolev
import LSV.SpatialSmoothCutoffApproximation

/-! The periodic Sobolev source estimate and absorption in the tangent energy. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem smoothJet_eLpNorm_ne_top (Lx Ly : ℝ) (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u) :
    eLpNorm u 2 ((cellMeasure Lx).prod (cellMeasure Ly)) ≠ ⊤ := by
  let U := (smoothPeriodicSobolevJet Lx Ly u hu).1
  have hU : (U : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)] u := by
    simp only [U, smoothPeriodicSobolevJet]
    exact MemLp.coeFn_toLp _
  rw [← eLpNorm_congr_ae hU]
  exact Lp.eLpNorm_ne_top U

/-- Multiplication by a bounded smooth weight with bounded first derivatives
is controlled in the periodic H¹ graph norm used for the tangent source. -/
theorem norm_weighted_smoothPeriodicSobolevTest_le (Lx Ly : ℝ) (g u : ℝ × ℝ → ℝ)
    (cg : ContDiff ℝ ∞ g) (cu : ContDiff ℝ ∞ u)
    (pg : PeriodicXY g Lx Ly) (pu : PeriodicXY u Lx Ly) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖g z‖ ≤ B)
    (hgx : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖partialX g z‖ ≤ B)
    (hgy : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖partialY g z‖ ≤ B) :
    ‖smoothPeriodicSobolevTest (fun z => g z * u z) (cg.mul cu) (pg.mul pu)‖ ≤
      (2 * B) * ‖smoothPeriodicSobolevTest u cu pu‖ := by
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let U := eLpNorm u 2 ν
  let X := eLpNorm (partialX u) 2 ν
  let Y := eLpNorm (partialY u) 2 ν
  let M := max U.toReal (max X.toReal Y.toReal)
  have finiteU : U ≠ ⊤ := smoothJet_eLpNorm_ne_top Lx Ly u cu
  have finiteX : X ≠ ⊤ := smoothJet_eLpNorm_ne_top Lx Ly _ (smooth_partialX u cu)
  have finiteY : Y ≠ ⊤ := smoothJet_eLpNorm_ne_top Lx Ly _ (smooth_partialY u cu)
  have hmul {f h : ℝ × ℝ → ℝ} (cf : Continuous f) (ch : Continuous h)
      (hf : ∀ᵐ z ∂ν, ‖f z‖ ≤ B) : eLpNorm (fun z => f z * h z) 2 ν ≤ ENNReal.ofReal B * eLpNorm h 2 ν := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (cf.mul ch).aestronglyMeasurable _ 2
    filter_upwards [hf] with z hz
    change ‖f z * h z‖ ≤ B * ‖h z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hU := hmul cg.continuous cu.continuous hg
  have hnormU : (eLpNorm (fun z => g z * u z) 2 ν).toReal ≤ B * U.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteU) hU
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using h
  have hreal {f v : ℝ × ℝ → ℝ} {D : ℝ≥0∞}
      (hf : eLpNorm f 2 ν ≤ ENNReal.ofReal B * U)
      (hv : eLpNorm v 2 ν ≤ ENNReal.ofReal B * D) (hD : D ≠ ⊤) :
      (eLpNorm (fun z => f z + v z) 2 ν).toReal ≤ B * U.toReal + B * D.toReal := by
    have h := (eLpNorm_add_le (f := f) (g := v) (p := 2) (μ := ν) (by norm_num)).trans (add_le_add hf hv)
    have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteU, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD⟩) h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteU)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hB] at he
    exact he
  have hnormX : (eLpNorm (partialX (fun z => g z * u z)) 2 ν).toReal ≤ B * U.toReal + B * X.toReal := by
    rw [partialX_smooth_mul g u cg cu]
    exact hreal (hmul (smooth_partialX g cg).continuous cu.continuous hgx)
      (hmul cg.continuous (smooth_partialX u cu).continuous hg) finiteX
  have hnormY : (eLpNorm (partialY (fun z => g z * u z)) 2 ν).toReal ≤ B * U.toReal + B * Y.toReal := by
    rw [partialY_smooth_mul g u cg cu]
    exact hreal (hmul (smooth_partialY g cg).continuous cu.continuous hgy)
      (hmul cg.continuous (smooth_partialY u cu).continuous hg) finiteY
  have hUm : U.toReal ≤ M := le_max_left ..
  have hXm : X.toReal ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hYm : Y.toReal ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hUm
  change ‖smoothPeriodicSobolevJet Lx Ly (fun z => g z * u z) (cg.mul cu)‖ ≤
    (2 * B) * ‖smoothPeriodicSobolevJet Lx Ly u cu‖
  simp only [smoothPeriodicSobolevJet, Prod.norm_def, Lp.norm_toLp]
  change max (eLpNorm (fun z => g z * u z) 2 ν).toReal (max _ _) ≤ (2 * B) * M
  refine max_le (hnormU.trans ?_) (max_le (hnormX.trans ?_) (hnormY.trans ?_))
  · nlinarith only [mul_nonneg hB hM, mul_le_mul_of_nonneg_left hUm hB]
  · nlinarith only [mul_le_mul_of_nonneg_left hUm hB, mul_le_mul_of_nonneg_left hXm hB]
  · nlinarith only [mul_le_mul_of_nonneg_left hUm hB, mul_le_mul_of_nonneg_left hYm hB]

/-- The actual periodic H⁻¹ norm controls the source tested against the
perturbation multiplied by the inverse reference density. -/
theorem tangent_dual_source_le (Lx Ly : ℝ) (g u : ℝ × ℝ → ℝ)
    (cg : ContDiff ℝ ∞ g) (cu : ContDiff ℝ ∞ u)
    (pg : PeriodicXY g Lx Ly) (pu : PeriodicXY u Lx Ly) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖g z‖ ≤ B)
    (hgx : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖partialX g z‖ ≤ B)
    (hgy : ∀ᵐ z ∂(cellMeasure Lx).prod (cellMeasure Ly), ‖partialY g z‖ ≤ B)
    (f : periodicSobolevHminusOne Lx Ly) :
    |f (smoothPeriodicSobolevTest (fun z => g z * u z) (cg.mul cu) (pg.mul pu))| ≤
      ‖f‖ * ((2 * B) * ‖smoothPeriodicSobolevTest u cu pu‖) := by
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_weighted_smoothPeriodicSobolevTest_le Lx Ly g u cg cu pg pu B hB hg hgx hgy) (norm_nonneg f))

/-- Absorb the mixed lower-order and source terms of the weighted quadratic
balance, retaining a positive gradient coefficient. `U`, `G` and `F` are the
perturbation, gradient and dual source norms, respectively. -/
theorem tangent_energy_of_test_balance {γ U G F E P R S V B K A H : ℝ}
    (hγ : 0 < γ)
    (hA : 0 ≤ A) (hprincipal : γ * G^2 ≤ P + B * U^2)
    (hremainder : -K * (U^2 + U * G) ≤ R)
    (hsource : S ≤ A * F * (U + G)) (hweight : V ≤ H * U^2)
    (he : E = 2 * S - 2 * (P + R) + V) :
    E + γ * G^2 ≤ (H + 2 * B + 2 * K + 2 * K^2 / γ + A) * U^2 +
      (A + 2 * A^2 / γ) * F^2 := by
  have hyoung (v : ℝ) : 2 * v * G ≤ γ / 2 * G^2 + 2 * v^2 / γ := by
    apply (mul_le_mul_iff_left₀ hγ).mp
    rw [add_mul, div_mul_cancel₀ _ hγ.ne']
    nlinarith only [sq_nonneg (γ * G - 2 * v)]
  have hr := hyoung (K * U)
  have hs := hyoung (A * F)
  have hx : 2 * A * F * U ≤ A * (U^2 + F^2) := by
    nlinarith only [mul_nonneg hA (sq_nonneg (U - F))]
  rw [he]
  nlinarith only [hprincipal, hremainder, hsource, hweight, hr, hs, hx,
    show 2 * (K * U)^2 / γ = (2 * K^2 / γ) * U^2 by ring,
    show 2 * (A * F)^2 / γ = (2 * A^2 / γ) * F^2 by ring]

end DufetelleMath.MathematicalFinance
