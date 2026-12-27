/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicTangentSpatialAdjoint
import DufetelleMath.MathematicalFinance.PeriodicHigherSobolev
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import Foundations.Analysis.BoundedZeroTrace
import Foundations.Analysis.LpBoundedMultiplier
import Foundations.MeasureTheory.L2FibreIntegral

/-! The variance risk density is bounded on the second Sobolev jet. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev μ := cellMeasure 1
private abbrev ν := μ.prod μ
private abbrev E := PeriodicRectangleL2 1 1
private abbrev H := periodicSobolevHn 1 1 2
private abbrev P := ↥(Lp ℝ 2 μ)
private abbrev Coeff := BoundedContinuousFunction (ℝ × ℝ) ℝ

local instance : IsProbabilityMeasure μ := ⟨by simp [μ, cellMeasure]⟩

private def coord (i : PeriodicDerivativeIndex 2) : H →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp H.subtypeL

private def dx : PeriodicDerivativeIndex 2 := ⟨(1, 0), by decide⟩
private def dxx : PeriodicDerivativeIndex 2 := ⟨(2, 0), by decide⟩
private def dxy : PeriodicDerivativeIndex 2 := ⟨(1, 1), by decide⟩

private def weighted (a : Coeff) : E →L[ℝ] E := Analysis.lpBoundedMultiplier a

private theorem norm_weighted_le (a : Coeff) : ‖weighted a‖ ≤ ‖a‖ := by
  have h0 : weighted 0 = 0 := by
    ext u : 1
    apply Lp.ext
    filter_upwards [Analysis.lpBoundedMultiplier_coe (0 : Coeff) u,
      Lp.coeFn_zero ℝ (2 : ℝ≥0∞) ν] with z h hz
    change weighted (0 : Coeff) u z = (0 : E) z
    change weighted (0 : Coeff) u z = _ at h
    rw [h]
    simp
  have h := Analysis.norm_lpBoundedMultiplier_sub_le (μ := ν) (p := 2) a 0
  change ‖weighted a - weighted 0‖ ≤ ‖a - 0‖ at h
  simpa only [h0, sub_zero] using h

/-- On the unit torus, bounded coefficients `a = p m` and `b = p C/(2 a_local)`
act by multiplication of the second Sobolev jet and integration in the factor. -/
def periodicVarianceRiskOperator (a b : Coeff) : H →L[ℝ] P :=
  Analysis.l2FibreIntegral.comp ((weighted a).comp ((1/2 : ℝ) • (coord dxx - coord dx)) +
    (weighted b).comp (coord dxy))

private theorem norm_coord_apply_le (i : PeriodicDerivativeIndex 2) (u : H) : ‖coord i u‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val i

/-- The price-only L² risk is controlled by the two coefficient sup norms. -/
theorem norm_periodicVarianceRiskOperator_le (a b : Coeff) :
    ‖periodicVarianceRiskOperator a b‖ ≤ ‖a‖ + ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hD : ‖(1/2 : ℝ) • (coord dxx u - coord dx u)‖ ≤ ‖u‖ := by
    rw [norm_smul]
    have he : (‖(1/2 : ℝ)‖ : ℝ) = 1/2 := by norm_num
    rw [he]
    linarith [norm_sub_le (coord dxx u) (coord dx u), norm_coord_apply_le dxx u,
      norm_coord_apply_le dx u]
  let U := weighted a ((1/2 : ℝ) • (coord dxx u - coord dx u))
  let V := weighted b (coord dxy u)
  have hW (c : Coeff) (w : E) : ‖weighted c w‖ ≤ ‖c‖ * ‖w‖ :=
    (weighted c).le_of_opNorm_le (norm_weighted_le c) w
  change ‖Analysis.l2FibreIntegral (U + V)‖ ≤ _
  calc
    _ ≤ ‖U + V‖ := by
      simpa only [one_mul] using (Analysis.l2FibreIntegral (μ := μ) (ν := μ)).le_of_opNorm_le
        Analysis.norm_l2FibreIntegral_le_one (U + V)
    _ ≤ ‖U‖ + ‖V‖ := norm_add_le _ _
    _ ≤ ‖a‖ * ‖u‖ + ‖b‖ * ‖u‖ := add_le_add
      ((hW a _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _)))
      ((hW b _).trans (mul_le_mul_of_nonneg_left (norm_coord_apply_le dxy u) (norm_nonneg _)))
    _ = _ := (add_mul _ _ _).symm

theorem continuous_periodicVarianceRiskOperator :
    Continuous (fun p : Coeff × Coeff => periodicVarianceRiskOperator p.1 p.2) := by
  have h : Continuous (weighted : Coeff → E →L[ℝ] E) :=
    (Analysis.lipschitz_lpBoundedMultiplier (μ := ν) (p := 2)).continuous
  exact continuous_const.clm_comp
    (((h.comp continuous_fst).clm_comp continuous_const).add
      ((h.comp continuous_snd).clm_comp continuous_const))

set_option maxHeartbeats 1400000 in
/-- On smooth tests the bounded operator agrees with equation (7). -/
theorem periodicVarianceRiskOperator_on_smooth (a b : Coeff) (d : TorusLSVData)
    (hy : d.Ly = 1) (φ : smoothPeriodicFunctions 1 1)
    (ha : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a z = d.p z * d.w z)
    (hb : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      b z = d.p z * (tangentMixedMultiplier d z / (2*d.a z.1))) :
    periodicVarianceRiskOperator a b (smoothPeriodicHigherSobolevLinearMap 1 1 2 φ) =ᵐ[μ]
      tangentLocalVarianceRiskDensity d φ.val := by
  let u := smoothPeriodicHigherSobolevLinearMap 1 1 2 φ
  have hx : coord dx u =ᵐ[ν] partialX φ.val :=
    smoothPeriodicHigherSobolevJet_coe 1 1 2 φ dx
  have hxx : coord dxx u =ᵐ[ν] partialX (partialX φ.val) :=
    smoothPeriodicHigherSobolevJet_coe 1 1 2 φ dxx
  have hxy : coord dxy u =ᵐ[ν] partialY (partialX φ.val) := by
    rw [← smooth_partialX_partialY_commute φ.val φ.prop.1]
    exact smoothPeriodicHigherSobolevJet_coe 1 1 2 φ dxy
  let R := (1/2 : ℝ) • (coord dxx u - coord dx u)
  let U := weighted a R
  let V := weighted b (coord dxy u)
  have hR : R =ᵐ[ν] fun z => (partialX (partialX φ.val) z - partialX φ.val z)/2 := by
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (coord dxx u - coord dx u),
      Lp.coeFn_sub (coord dxx u) (coord dx u), hxx, hx] with z hr hs hxx' hx'
    change R z = _ at hr
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hs, hxx', hx'] at hr
    rw [hr]
    ring
  have hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    simp only [μ, cellMeasure, inv_one, ENNReal.ofReal_one, one_smul]
    exact ae_restrict_mem measurableSet_Icc
  have hν : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      (hμ.mono fun x hx => hμ.mono fun y hy' => ⟨hx, hy'⟩)
  have hf : (U + V : E) =ᵐ[ν] fun z => d.p z *
      (d.w z * ((partialX (partialX φ.val) z - partialX φ.val z)/2) +
        tangentMixedMultiplier d z / (2*d.a z.1) * partialY (partialX φ.val) z) := by
    filter_upwards [Lp.coeFn_add U V, Analysis.lpBoundedMultiplier_coe a R,
      Analysis.lpBoundedMultiplier_coe b (coord dxy u), hR, hxy, hν]
        with z hsum hU hV hr hdy hz
    change U z = _ at hU
    change V z = _ at hV
    rw [hsum]
    simp only [Pi.add_apply, hU, hV, ha z hz, hb z hz, hr, hdy]
    ring
  change (Analysis.l2FibreIntegral (U + V)) =ᵐ[μ] _
  refine (Analysis.l2FibreIntegral_coe (U + V)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with x hx'
  rw [integral_congr_ae hx']
  simp [tangentLocalVarianceRiskDensity, marginal, hy, μ, cellMeasure]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency false in
/-- Strong measurability and bounds of the two coefficient fields induce the
Bochner risk-density map in the order-two Sobolev norm. -/
def periodicBochnerVarianceRiskOperator {T : ℝ} (a b : ℝ → Coeff)
    (ha : AEStronglyMeasurable a (volume.restrict (Ioc 0 T)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ioc 0 T))) (C : ℝ≥0)
    (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖a t‖ + ‖b t‖ ≤ C) :
    Lp H 2 (volume.restrict (Ioc 0 T)) →L[ℝ] Lp P 2 (volume.restrict (Ioc 0 T)) := by
  let time := volume.restrict (Ioc (0 : ℝ) T)
  let B (t : ℝ) : Coeff × Coeff := (a t, b t)
  let A := (fun k : Coeff × Coeff => periodicVarianceRiskOperator k.1 k.2) ∘ B
  have hB : AEStronglyMeasurable B time := ha.prodMk hb
  have hA := continuous_periodicVarianceRiskOperator.comp_aestronglyMeasurable hB
  have hAb : ∀ᵐ t ∂time, ‖A t‖ ≤ C := hC.mono fun t ht =>
    (norm_periodicVarianceRiskOperator_le (a t) (b t)).trans ht
  exact @Analysis.lpOperatorFamily ℝ ↥H P _ time
    (inferInstanceAs (NormedAddCommGroup ↥H)) (inferInstanceAs (NormedSpace ℝ ↥H))
    (inferInstanceAs (NormedAddCommGroup P)) (inferInstanceAs (NormedSpace ℝ P)) 2 inferInstance A hA C hAb

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem norm_periodicBochnerVarianceRiskOperator_le {T : ℝ} (a b : ℝ → Coeff)
    (ha : AEStronglyMeasurable a (volume.restrict (Ioc 0 T)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ioc 0 T))) (C : ℝ≥0)
    (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖a t‖ + ‖b t‖ ≤ C) :
    ‖periodicBochnerVarianceRiskOperator a b ha hb C hC‖ ≤ C := by
  unfold periodicBochnerVarianceRiskOperator Analysis.lpOperatorFamily
  exact LinearMap.mkContinuous_norm_le _ C.coe_nonneg _

set_option maxHeartbeats 1200000 in
/-- The duality against a square-integrable local-variance direction is
bounded by the same coefficient budget. -/
theorem abs_periodicBochnerVarianceRisk_pair_le {T : ℝ} (a b : ℝ → Coeff)
    (ha : AEStronglyMeasurable a (volume.restrict (Ioc 0 T)))
    (hb : AEStronglyMeasurable b (volume.restrict (Ioc 0 T))) (C : ℝ≥0)
    (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖a t‖ + ‖b t‖ ≤ C)
    (h : Lp P 2 (volume.restrict (Ioc 0 T))) (u : Lp H 2 (volume.restrict (Ioc 0 T))) :
    |∫ t in Ioc 0 T, ∫ x, h t x * periodicBochnerVarianceRiskOperator a b ha hb C hC u t x ∂μ| ≤
      ‖h‖ * (C * ‖u‖) := by
  let R := periodicBochnerVarianceRiskOperator a b ha hb C hC
  have hEq : (∫ t in Ioc 0 T, ∫ x, h t x * R u t x ∂μ) = ⟪h, R u⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards with t
    rw [MeasureTheory.L2.inner_def]
    simp only [Real.inner_apply]
  rw [hEq, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (R.le_of_opNorm_le (norm_periodicBochnerVarianceRiskOperator_le a b ha hb C hC) u) (norm_nonneg _))

private abbrev Time (T : ℝ) := ↥(Icc 0 T)
private abbrev Rectangle := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
private abbrev τ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev pa (d : TorusLSVData) (z : ℝ × ℝ) := d.p z * d.w z
private abbrev pb (d : TorusLSVData) (z : ℝ × ℝ) :=
  d.p z * (tangentMixedMultiplier d z / (2 * d.a z.1))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The smooth periodic coefficient path gives a bounded Bochner risk-density
operator, agreeing with the physical fibre formula whenever the spatial
adjoint is represented by its smooth jet. -/
theorem exists_periodicPhysicalBochnerVarianceRiskOperator {T : ℝ} (hT : 0 ≤ T)
    (d : Time T → TorusLSVData) (hy : ∀ t, (d t).Ly = 1)
    (ha : Continuous (fun w : Time T × Rectangle => pa (d w.1) w.2.val))
    (hb : Continuous (fun w : Time T × Rectangle => pb (d w.1) w.2.val)) :
    ∃ C : ℝ≥0, ∃ R : Lp H 2 (τ T) →L[ℝ] Lp P 2 (τ T), ‖R‖ ≤ C ∧
      ∀ (u : Lp H 2 (τ T)) (φ : ℝ → smoothPeriodicFunctions 1 1),
        (u =ᵐ[τ T] fun t => smoothPeriodicHigherSobolevLinearMap 1 1 2 (φ t)) →
          ∀ᵐ t ∂τ T, (R u t : ℝ → ℝ) =ᵐ[μ]
            tangentLocalVarianceRiskDensity (d (Analysis.clampTimeInterval hT t)) (φ t).val := by
  obtain ⟨a, ac, ae⟩ := exists_continuous_unitRectangleExtension
    (⟨_, ha⟩ : C(Time T × Rectangle, ℝ))
  obtain ⟨b, bc, be⟩ := exists_continuous_unitRectangleExtension
    (⟨_, hb⟩ : C(Time T × Rectangle, ℝ))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (ac.norm.add bc.norm).continuousOn
  let C := Real.toNNReal B
  let e := Analysis.clampTimeInterval hT
  let a' := a ∘ e
  let b' := b ∘ e
  have he : Continuous e := e.continuous
  have ha' : AEStronglyMeasurable a' (τ T) := (ac.comp he).aestronglyMeasurable
  have hb' : AEStronglyMeasurable b' (τ T) := (bc.comp he).aestronglyMeasurable
  have hC : ∀ᵐ t ∂τ T, ‖a' t‖ + ‖b' t‖ ≤ C := by
    refine ae_of_all _ fun t => ?_
    have h : ‖‖a (e t)‖ + ‖b (e t)‖‖ ≤ B := hB (e t) (mem_univ _)
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
    exact h.trans (Real.le_coe_toNNReal _)
  let R := periodicBochnerVarianceRiskOperator a' b' ha' hb' C hC
  refine ⟨C, R, norm_periodicBochnerVarianceRiskOperator_le a' b' ha' hb' C hC, ?_⟩
  intro u φ hu
  have hR : R u =ᵐ[τ T] fun t => periodicVarianceRiskOperator (a' t) (b' t) (u t) := by
    unfold R periodicBochnerVarianceRiskOperator
    exact Analysis.lpOperatorFamily_coe _ _ _ _ u
  filter_upwards [hu, hR] with t ht hr
  rw [hr, ht]
  exact periodicVarianceRiskOperator_on_smooth (a' t) (b' t) (d (e t)) (hy _) (φ t)
    (ae (e t)) (be (e t))

end
end DufetelleMath.MathematicalFinance
