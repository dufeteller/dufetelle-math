/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.RectangleTranslationCoefficientCovariance
import DufetelleMath.MathematicalFinance.PeriodicWeakEnergyTranslation
import DufetelleMath.MathematicalFinance.TangentSobolevCurrents
import Foundations.Analysis.LpBoundedMultiplier
import Foundations.MeasureTheory.L2FibreIntegral
import Mathlib.Topology.ContinuousMap.Compact

/-! Supremum norm dependence of the unit-periodic tangent currents. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace BoundedContinuousFunction NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev State := PeriodicRectangleL2 1 1
private abbrev Sobolev := periodicSobolevH1 1 1
private abbrev Coefficients := Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ

private def valueCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL

private def priceGradientCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State State).comp
    ((ContinuousLinearMap.snd ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL)

private def factorGradientCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.snd ℝ State State).comp
    ((ContinuousLinearMap.snd ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL)

local instance unitCellProbability : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private def averageFibre : State →L[ℝ] State := Analysis.l2FibreProjection

private def multiplyCoefficient (c : Coefficients) (i : Fin 9) : State →L[ℝ] State := Analysis.lpBoundedMultiplier (c i)

private def separatedCurrentKernel (c : Coefficients) (i j : Fin 9) : State →L[ℝ] State := (multiplyCoefficient c i).comp (averageFibre.comp (multiplyCoefficient c j))

private def priceCurrent (c : Coefficients) : Sobolev →L[ℝ] State :=
  (multiplyCoefficient c 0).comp priceGradientCoordinate + (multiplyCoefficient c 1).comp factorGradientCoordinate -
    (separatedCurrentKernel c 2 3).comp priceGradientCoordinate + (multiplyCoefficient c 5).comp valueCoordinate -
    (separatedCurrentKernel c 6 3).comp valueCoordinate - (separatedCurrentKernel c 2 4).comp valueCoordinate

private def factorCurrent (c : Coefficients) : Sobolev →L[ℝ] State :=
  (multiplyCoefficient c 7).comp factorGradientCoordinate + (multiplyCoefficient c 8).comp valueCoordinate

/-- The current with assigned bounded coefficient fields, assembled from
multiplications, fibre averaging and the two Sobolev gradient coordinates. -/
def tangentCurrentsFromCoefficients (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    periodicSobolevH1 1 1 →L[ℝ] PeriodicRectangleL2 1 1 × PeriodicRectangleL2 1 1 :=
  (ContinuousLinearMap.inl ℝ State State).comp (priceCurrent c) +
    (ContinuousLinearMap.inr ℝ State State).comp (factorCurrent c)

/-- The assembled current is continuous in operator norm for uniform
convergence of the nine spatial coefficients. -/
theorem continuous_tangentCurrentsFromCoefficients : Continuous tangentCurrentsFromCoefficients := by
  have cM (i : Fin 9) : Continuous (fun c : Coefficients => multiplyCoefficient c i) :=
    (Analysis.lipschitz_lpBoundedMultiplier (p := 2) (μ := (cellMeasure 1).prod (cellMeasure 1))).continuous.comp
      (continuous_apply i)
  have cK (i j : Fin 9) : Continuous (fun c : Coefficients => separatedCurrentKernel c i j) :=
    (cM i).clm_comp (continuous_const.clm_comp (cM j))
  have cX : Continuous priceCurrent :=
    (((((cM 0).clm_comp continuous_const).add ((cM 1).clm_comp continuous_const)).sub
      ((cK 2 3).clm_comp continuous_const)).add ((cM 5).clm_comp continuous_const)).sub
      ((cK 6 3).clm_comp continuous_const) |>.sub ((cK 2 4).clm_comp continuous_const)
  have cY : Continuous factorCurrent :=
    ((cM 7).clm_comp continuous_const).add ((cM 8).clm_comp continuous_const)
  exact (continuous_const.clm_comp cX).add (continuous_const.clm_comp cY)

private abbrev unitRectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private abbrev unitMeasure := (cellMeasure 1).prod (cellMeasure 1)

private theorem ae_unitRectangle : ∀ᵐ z ∂unitMeasure, z ∈ unitRectangle := by
  have hy : ∀ᵐ y ∂cellMeasure 1, y ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ y ∂(ENNReal.ofReal (1 : ℝ)⁻¹ • volume.restrict (Icc 0 1)), y ∈ Icc (0 : ℝ) 1
    simp only [inv_one, ENNReal.ofReal_one, one_smul]
    exact ae_restrict_mem measurableSet_Icc
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    (hy.mono (fun x hx => hy.mono (fun y hy' => ⟨hx,hy'⟩)))

private theorem m_eval (c : Coefficients) (d : TorusLSVData)
    (hc : ∀ i z, z ∈ unitRectangle → c i z = tangentCurrentCoefficientVector d z i)
    (i : Fin 9) (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    multiplyCoefficient c i w =ᵐ[unitMeasure] fun z => tangentCurrentCoefficientVector d z i * f z := by
  filter_upwards [Analysis.lpBoundedMultiplier_coe (c i) w, hw, ae_unitRectangle] with z h₁ h₂ hz
  change (Analysis.lpBoundedMultiplier (c i) w) z = _
  rw [h₁,h₂,hc i z hz]

private theorem avg_eval (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    averageFibre w =ᵐ[unitMeasure] fun z => marginal 1 f z.1 := by
  have h : (fun x => ∫ y, w (x,y) ∂cellMeasure 1) =ᵐ[cellMeasure 1] fun x => marginal 1 f x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hw] with x hx
    rw [integral_congr_ae hx]
    simp [cellMeasure, marginal]
  have hh := (measurePreserving_fst (μ := cellMeasure 1) (ν := cellMeasure 1)).quasiMeasurePreserving.ae_eq_comp h
  exact (Analysis.l2FibreProjection_coe w).trans hh

private theorem k_eval (c : Coefficients) (d : TorusLSVData)
    (hc : ∀ i z, z ∈ unitRectangle → c i z = tangentCurrentCoefficientVector d z i)
    (i j : Fin 9) (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    separatedCurrentKernel c i j w =ᵐ[unitMeasure] fun z => tangentCurrentCoefficientVector d z i *
      marginal 1 (fun w => tangentCurrentCoefficientVector d w j * f w) z.1 :=
  m_eval c d hc i _ _ (avg_eval _ _ (m_eval c d hc j w f hw))

private theorem add_eval {u v : State} {f g : ℝ × ℝ → ℝ} (hu : u =ᵐ[unitMeasure] f) (hv : v =ᵐ[unitMeasure] g) :
    (u + v : State) =ᵐ[unitMeasure] fun z => f z + g z :=
  (Lp.coeFn_add u v).trans (hu.add hv)

private theorem sub_eval {u v : State} {f g : ℝ × ℝ → ℝ} (hu : u =ᵐ[unitMeasure] f) (hv : v =ᵐ[unitMeasure] g) :
    (u - v : State) =ᵐ[unitMeasure] fun z => f z - g z :=
  (Lp.coeFn_sub u v).trans (hu.sub hv)

set_option maxHeartbeats 1500000 in
/-- The assembled operator is exactly the physical pair of currents on the
smooth core when its nine coefficient fields agree on the unit rectangle. -/
theorem tangentCurrentsFromCoefficients_on_smooth
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1) :
    let F := tangentCurrentsFromCoefficients c (smoothPeriodicSobolevTest u su pu)
    (F.1 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] tangentPriceCurrent d u ∧
      (F.2 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] tangentFactorCurrent d u := by
  let w := smoothPeriodicSobolevTest u su pu
  have v0 : valueCoordinate w =ᵐ[unitMeasure] u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 su.continuous)
  have vx : priceGradientCoordinate w =ᵐ[unitMeasure] partialX u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialX u su).continuous)
  have vy : factorGradientCoordinate w =ᵐ[unitMeasure] partialY u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialY u su).continuous)
  have x0 := m_eval c d hc 0 _ _ vx
  have x1 := m_eval c d hc 1 _ _ vy
  have x23 := k_eval c d hc 2 3 _ _ vx
  have x5 := m_eval c d hc 5 _ _ v0
  have x63 := k_eval c d hc 6 3 _ _ v0
  have x24 := k_eval c d hc 2 4 _ _ v0
  have xa := sub_eval (sub_eval (add_eval (sub_eval (add_eval x0 x1) x23) x5) x63) x24
  have ya := add_eval (m_eval c d hc 7 _ _ vy) (m_eval c d hc 8 _ _ v0)
  have ex : (tangentCurrentsFromCoefficients c w).1 = priceCurrent c w := by
    change priceCurrent c w + 0 = priceCurrent c w
    rw [add_zero]
  have ey : (tangentCurrentsFromCoefficients c w).2 = factorCurrent c w := by
    change 0 + factorCurrent c w = factorCurrent c w
    rw [zero_add]
  change ((tangentCurrentsFromCoefficients c w).1 : ℝ × ℝ → ℝ) =ᵐ[unitMeasure] tangentPriceCurrent d u ∧
    ((tangentCurrentsFromCoefficients c w).2 : ℝ × ℝ → ℝ) =ᵐ[unitMeasure] tangentFactorCurrent d u
  rw [ex,ey]
  constructor
  · refine xa.trans (ae_of_all _ fun z => ?_)
    let k := tangentMomentKernel d.Ly d.p d.V
    let cross := tangentMixedMultiplier d
    have sk : ContDiff ℝ ∞ k := (tangent_torus_current_regularity d u su (by rwa [hx,hy])).1.1
    have sc : ContDiff ℝ ∞ cross :=
      (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
    change d.aw z / 2 * partialX u z + cross z * partialY u z -
      d.P z / 2 * marginal 1 (fun s => k s * partialX u s) z.1 + tangentPriceRemainderMultiplier d z * u z -
      tangentPriceRemainderMeanMultiplier d z * marginal 1 (fun s => k s * u s) z.1 -
      d.P z / 2 * marginal 1 (fun s => partialX k s * u s) z.1 = tangentPriceCurrent d u z
    have he := tangent_horizontal_current_decomposition d.Ly d.aw cross d.p k u
      (d.smooth_aw.of_le (by simp)) (sc.of_le (by simp)) (d.sp.of_le (by simp))
      (sk.of_le (by simp)) (su.of_le (by simp)) z.1 z.2
    rw [← hy]
    change _ = (partialX (tangentDiagonalProfile d.Ly d.aw d.p k u) z + tangentDiagonalProfile d.Ly d.aw d.p k u z) / 2 +
      partialY (tangentCrossedProfile d.Ly cross d.p k u) z
    dsimp only at he
    rw [he]
    unfold tangentPriceRemainderMultiplier tangentPriceRemainderMeanMultiplier tangentMomentDirection TorusLSVData.P
    ring
  · refine ya.trans (ae_of_all _ fun z => ?_)
    exact (tangent_vertical_current_decomposition (fun z => d.eta z.2 ^ 2) (fun z => d.b z.2) u
      (((d.seta.comp contDiff_snd).pow 2).of_le (by simp)) (su.of_le (by simp)) z.1 z.2).symm

/-- The spatial form associated with the assembled tangent currents, with the
negative distributional divergence convention of the energy operator. -/
def tangentSpatialOperatorFromCoefficients
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1 :=
  (periodicCurrentsNegativeDivergence 1 1).comp (tangentCurrentsFromCoefficients c)

local instance spatialFormNorm : NormedAddCommGroup
    (periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevH1 1 1) (periodicSobolevH1 1 1 →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The spatial form is operator-norm continuous in the uniform norms of the
nine coefficient fields. -/
theorem continuous_tangentSpatialOperatorFromCoefficients :
    Continuous tangentSpatialOperatorFromCoefficients :=
  continuous_const.clm_comp continuous_tangentCurrentsFromCoefficients

section
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_simple_current_sub_le (A B : E →L[ℝ] E) (Q : H →L[ℝ] E)
    (hQ : ‖Q‖ ≤ 1) {ε : ℝ} (he : ‖A-B‖ ≤ ε) (hε : 0 ≤ ε) :
    ‖A.comp Q - B.comp Q‖ ≤ ε := by
  rw [← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul he hQ (norm_nonneg Q) hε)

private theorem norm_fibre_current_sub_le (A A' B B' P : E →L[ℝ] E) (Q : H →L[ℝ] E)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    {C ε : ℝ} (hB : ‖B‖ ≤ C) (hA' : ‖A'‖ ≤ C)
    (hA : ‖A-A'‖ ≤ ε) (hB' : ‖B-B'‖ ≤ ε) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    ‖A.comp (P.comp (B.comp Q))-A'.comp (P.comp (B'.comp Q))‖ ≤ 2*C*ε := by
  have e : A.comp (P.comp (B.comp Q))-A'.comp (P.comp (B'.comp Q)) =
      (A-A').comp (P.comp (B.comp Q))+A'.comp (P.comp ((B-B').comp Q)) := by
    ext u
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
    abel
  rw [e]
  have hb : ‖P.comp (B.comp Q)‖ ≤ C := calc
    _ ≤ ‖P‖ * (‖B‖ * ‖Q‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (C*1) := mul_le_mul hP (mul_le_mul hB hQ (norm_nonneg _) hC) (by positivity) zero_le_one
    _ = C := by ring
  have hb' : ‖P.comp ((B-B').comp Q)‖ ≤ ε := calc
    _ ≤ ‖P‖ * (‖B-B'‖ * ‖Q‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (ε*1) := mul_le_mul hP (mul_le_mul hB' hQ (norm_nonneg _) hε) (by positivity) zero_le_one
    _ = ε := by ring
  calc
    _ ≤ ‖(A-A').comp (P.comp (B.comp Q))‖ + ‖A'.comp (P.comp ((B-B').comp Q))‖ := norm_add_le _ _
    _ ≤ ε*C+C*ε := add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA hb (norm_nonneg _) hε))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA' hb' (norm_nonneg _) hC))
    _ = _ := by ring

end

private theorem norm_valueCoordinate_le : ‖valueCoordinate‖ ≤ 1 :=
  valueCoordinate.opNorm_le_bound zero_le_one fun v => by
    simpa [valueCoordinate] using norm_fst_le v.val

private theorem norm_priceGradientCoordinate_le : ‖priceGradientCoordinate‖ ≤ 1 :=
  priceGradientCoordinate.opNorm_le_bound zero_le_one fun v => by
    simpa [priceGradientCoordinate] using (norm_fst_le v.val.2).trans (norm_snd_le v.val)

private theorem norm_factorGradientCoordinate_le : ‖factorGradientCoordinate‖ ≤ 1 :=
  factorGradientCoordinate.opNorm_le_bound zero_le_one fun v => by
    simpa [factorGradientCoordinate] using (norm_snd_le v.val.2).trans (norm_snd_le v.val)

private theorem norm_multiplyCoefficient_le (a : Coefficients) (i : Fin 9) :
    ‖multiplyCoefficient a i‖ ≤ ‖a i‖ := by
  have h := Analysis.norm_lpBoundedMultiplier_sub_le (μ := unitMeasure) (p := 2) (a i) 0
  have hz : Analysis.lpBoundedMultiplier (μ := unitMeasure) (p := 2)
      (0 : BoundedContinuousFunction (ℝ × ℝ) ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [Analysis.lpBoundedMultiplier_coe (μ := unitMeasure) (p := 2) 0 u] with z hz
    simp [hz]
  simpa only [multiplyCoefficient,hz,sub_zero] using h

private def coefficientIncrement (a b : Coefficients) (i : Fin 9) (Q : Sobolev →L[ℝ] State) :=
  (multiplyCoefficient a i).comp Q - (multiplyCoefficient b i).comp Q

private def fibreIncrement (a b : Coefficients) (i j : Fin 9) (Q : Sobolev →L[ℝ] State) :=
  (separatedCurrentKernel a i j).comp Q - (separatedCurrentKernel b i j).comp Q

set_option maxHeartbeats 1000000 in
/-- A uniform perturbation of the nine scalar fields controls the two
current operators in the product of their original L² norms. -/
theorem norm_tangentCurrentsFromCoefficients_sub_le
    (a b : Coefficients) {C ε : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ C) (hb : ∀ i, ‖b i‖ ≤ C) (he : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖tangentCurrentsFromCoefficients a - tangentCurrentsFromCoefficients b‖ ≤ (3 + 6 * C) * ε := by
  have hC : 0 ≤ C := (norm_nonneg (a 0)).trans (ha 0)
  have hε : 0 ≤ ε := (norm_nonneg (a 0 - b 0)).trans (he 0)
  have hm (i : Fin 9) : ‖multiplyCoefficient a i - multiplyCoefficient b i‖ ≤ ε :=
    (Analysis.norm_lpBoundedMultiplier_sub_le (μ := unitMeasure) (p := 2) (a i) (b i)).trans (he i)
  have hsimple (i : Fin 9) (Q : Sobolev →L[ℝ] State) (hQ : ‖Q‖ ≤ 1) :
      ‖coefficientIncrement a b i Q‖ ≤ ε :=
    norm_simple_current_sub_le _ _ Q hQ (hm i) hε
  have hfibre (i j : Fin 9) (Q : Sobolev →L[ℝ] State) (hQ : ‖Q‖ ≤ 1) :
      ‖fibreIncrement a b i j Q‖ ≤ 2 * C * ε := by
    unfold fibreIncrement separatedCurrentKernel
    simp only [ContinuousLinearMap.comp_assoc]
    exact norm_fibre_current_sub_le _ _ _ _ averageFibre Q
      Analysis.norm_l2FibreProjection_le_one hQ
      ((norm_multiplyCoefficient_le a j).trans (ha j))
      ((norm_multiplyCoefficient_le b i).trans (hb i)) (hm i) (hm j) hC hε
  have hPrice : ‖priceCurrent a - priceCurrent b‖ ≤ (3 + 6 * C) * ε := by
    have e : priceCurrent a - priceCurrent b =
        coefficientIncrement a b 0 priceGradientCoordinate + coefficientIncrement a b 1 factorGradientCoordinate +
          coefficientIncrement a b 5 valueCoordinate - fibreIncrement a b 2 3 priceGradientCoordinate -
          fibreIncrement a b 6 3 valueCoordinate - fibreIncrement a b 2 4 valueCoordinate := by
      unfold priceCurrent coefficientIncrement fibreIncrement
      abel
    rw [e]
    have h₁ := hsimple 0 _ norm_priceGradientCoordinate_le
    have h₂ := hsimple 1 _ norm_factorGradientCoordinate_le
    have h₃ := hsimple 5 _ norm_valueCoordinate_le
    have h₄ := hfibre 2 3 _ norm_priceGradientCoordinate_le
    have h₅ := hfibre 6 3 _ norm_valueCoordinate_le
    have h₆ := hfibre 2 4 _ norm_valueCoordinate_le
    let X := coefficientIncrement a b 0 priceGradientCoordinate
    let Y := coefficientIncrement a b 1 factorGradientCoordinate
    let U := coefficientIncrement a b 5 valueCoordinate
    let M := fibreIncrement a b 2 3 priceGradientCoordinate
    let N := fibreIncrement a b 6 3 valueCoordinate
    let K := fibreIncrement a b 2 4 valueCoordinate
    change ‖X + Y + U - M - N - K‖ ≤ _
    have hXY : ‖X + Y‖ ≤ ε + ε := (norm_add_le X Y).trans (add_le_add h₁ h₂)
    have hU : ‖X + Y + U‖ ≤ ε + ε + ε := (norm_add_le (X + Y) U).trans (add_le_add hXY h₃)
    have hM : ‖X + Y + U - M‖ ≤ ε + ε + ε + 2 * C * ε :=
      (norm_sub_le (X + Y + U) M).trans (add_le_add hU h₄)
    have hN : ‖X + Y + U - M - N‖ ≤ ε + ε + ε + 2 * C * ε + 2 * C * ε :=
      (norm_sub_le (X + Y + U - M) N).trans (add_le_add hM h₅)
    calc
      _ ≤ ε + ε + ε + 2 * C * ε + 2 * C * ε + 2 * C * ε :=
        (norm_sub_le (X + Y + U - M - N) K).trans (add_le_add hN h₆)
      _ = (3 + 6 * C) * ε := by ring
  have hFactor : ‖factorCurrent a - factorCurrent b‖ ≤ 2 * ε := by
    have e : factorCurrent a - factorCurrent b =
        coefficientIncrement a b 7 factorGradientCoordinate + coefficientIncrement a b 8 valueCoordinate := by
      unfold factorCurrent coefficientIncrement
      abel
    rw [e,two_mul]
    exact (norm_add_le (coefficientIncrement a b 7 factorGradientCoordinate)
      (coefficientIncrement a b 8 valueCoordinate)).trans (add_le_add
      (hsimple 7 _ norm_factorGradientCoordinate_le) (hsimple 8 _ norm_valueCoordinate_le))
  let P := tangentCurrentsFromCoefficients a - tangentCurrentsFromCoefficients b
  apply ContinuousLinearMap.opNorm_le_bound P (by positivity)
  intro v
  have eval : P v = ((priceCurrent a - priceCurrent b) v, (factorCurrent a - factorCurrent b) v) := by
    ext <;> simp [P,tangentCurrentsFromCoefficients]
  rw [eval]
  exact max_le ((ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right hPrice (norm_nonneg v)))
    ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hFactor.trans (by nlinarith)) (norm_nonneg v)))

noncomputable local instance unitSobolevDualNorm : NormedAddCommGroup (Sobolev →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ Sobolev ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

noncomputable local instance unitSobolevDualNormedSpace : NormedSpace ℝ (Sobolev →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem norm_composed_difference_le {H E F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) (A B : H →L[ℝ] E) {C : ℝ} (h : ‖A - B‖ ≤ C) :
    ‖D.comp A - D.comp B‖ ≤ ‖D‖ * C := by
  rw [← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le D (A - B)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg D))

private def unitNegativeDivergence : (State × State) →L[ℝ] (Sobolev →L[ℝ] ℝ) :=
  periodicCurrentsNegativeDivergence 1 1

private theorem norm_unitNegativeDivergence_le : ‖unitNegativeDivergence‖ ≤ 2 := by
  apply unitNegativeDivergence.opNorm_le_bound (by norm_num)
  intro J
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖periodicCurrentsNegativeDivergence 1 1 J v‖ ≤ _
  rw [periodicCurrentsNegativeDivergence_apply]
  have hx : ‖v.val.2.1‖ ≤ ‖v‖ := (norm_fst_le v.val.2).trans (norm_snd_le v.val)
  have hy : ‖v.val.2.2‖ ≤ ‖v‖ := (norm_snd_le v.val.2).trans (norm_snd_le v.val)
  calc
    _ ≤ ‖⟪J.1,v.val.2.1⟫_ℝ‖ + ‖⟪J.2,v.val.2.2⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ‖J‖ * ‖v‖ + ‖J‖ * ‖v‖ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le J) hx (norm_nonneg _) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le J) hy (norm_nonneg _) (norm_nonneg _)))
    _ = (2 * ‖J‖) * ‖v‖ := by ring

set_option synthInstance.maxHeartbeats 32000 in
/-- Uniform coefficient increments control the weak spatial generator
with an explicit factor for the negative divergence and both currents. -/
theorem norm_tangentSpatialOperatorFromCoefficients_sub_le
    (a b : Coefficients) {C ε : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ C) (hb : ∀ i, ‖b i‖ ≤ C) (he : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖tangentSpatialOperatorFromCoefficients a - tangentSpatialOperatorFromCoefficients b‖ ≤
      2 * ((3 + 6 * C) * ε) := by
  have h := norm_tangentCurrentsFromCoefficients_sub_le a b ha hb he
  have hC : 0 ≤ C := (norm_nonneg (a 0)).trans (ha 0)
  have hε : 0 ≤ ε := (norm_nonneg (a 0 - b 0)).trans (he 0)
  have hc : 0 ≤ (3 + 6 * C) * ε := by positivity
  have e := @norm_composed_difference_le Sobolev (State × State) (Sobolev →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    unitNegativeDivergence (tangentCurrentsFromCoefficients a) (tangentCurrentsFromCoefficients b) _ h
  exact e.trans (mul_le_mul_of_nonneg_right norm_unitNegativeDivergence_le hc)

/-- The continuous coefficient construction extends the exact physical
negative tangent generator from the smooth periodic core. -/
theorem tangentSpatialOperatorFromCoefficients_on_smooth
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    tangentSpatialOperatorFromCoefficients c (smoothPeriodicSobolevTest u su pu)
      (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent d u) z + partialY (tangentFactorCurrent d u) z)
        ∂rectangleMeasure 1 1) :=
  tangent_spatial_operator_core d hx hy (tangentCurrentsFromCoefficients c)
    (tangentCurrentsFromCoefficients_on_smooth c d hx hy hc) u v su sv pu pv

local instance compactUnitRectangle : CompactSpace (↥unitRectangle) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

private def rectangleClamp : C(ℝ × ℝ, ↥unitRectangle) := by
  let clamp (x : ℝ) := max 0 (min x 1)
  have continuousClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have inside (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact ⟨fun z => ⟨(clamp z.1,clamp z.2),inside z.1,inside z.2⟩,
    ((continuousClamp.comp continuous_fst).prodMk (continuousClamp.comp continuous_snd)).subtype_mk _⟩

private def extendCoefficient : C(↥unitRectangle, ℝ) →L[ℝ] BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ rectangleClamp).comp
    (ContinuousMap.linearIsometryBoundedOfCompact (↥unitRectangle) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem rectangleClamp_val (z : ℝ × ℝ) (hz : z ∈ unitRectangle) :
    (rectangleClamp z).val = z := by
  change (max 0 (min z.1 1), max 0 (min z.2 1)) = z
  rw [min_eq_left hz.1.2, min_eq_left hz.2.2, max_eq_right hz.1.1, max_eq_right hz.2.1]

/-- Extend a continuous field on the closed unit rectangle by clamping
each coordinate. This gives a bounded continuous field on the plane. -/
def unitRectangleExtension : C(↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ) →L[ℝ]
    BoundedContinuousFunction (ℝ × ℝ) ℝ := extendCoefficient

/-- The clamped extension equals the original field on the rectangle. -/
theorem unitRectangleExtension_apply (f : C(↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ))
    (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    unitRectangleExtension f z = f ⟨z,hz⟩ := by
  change f (rectangleClamp z) = f ⟨z,hz⟩
  rw [show rectangleClamp z = ⟨z,hz⟩ from Subtype.ext (rectangleClamp_val z hz)]

/-- Clamping preserves the supremum norm of the coefficient on the cell. -/
theorem norm_unitRectangleExtension (f : C(↥unitRectangle, ℝ)) :
    ‖unitRectangleExtension f‖ = ‖f‖ := by
  let B := ContinuousMap.linearIsometryBoundedOfCompact (↥unitRectangle) ℝ ℝ
  have he : unitRectangleExtension f = (B f).compContinuous rectangleClamp := rfl
  refine le_antisymm ?_ ((ContinuousMap.norm_le f (norm_nonneg _)).mpr fun z => ?_)
  · rw [he]
    exact (BoundedContinuousFunction.norm_compContinuous_le (B f) rectangleClamp).trans_eq (B.norm_map f)
  · have h := (unitRectangleExtension f).norm_coe_le_norm z.val
    rwa [unitRectangleExtension_apply f z.val z.prop] at h

/-- Jointly continuous real fields on the unit rectangle extend by
clamping to a family of bounded continuous coefficients. The family is
continuous in the supremum norm. -/
theorem exists_continuous_unitRectangleExtension {P : Type*} [TopologicalSpace P]
    (f : C(P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ)) :
    ∃ a : P → BoundedContinuousFunction (ℝ × ℝ) ℝ, Continuous a ∧
      ∀ p z (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), a p z = f (p, ⟨z, hz⟩) := by
  refine ⟨fun p => extendCoefficient (f.curry p), extendCoefficient.continuous.comp f.curry.continuous, ?_⟩
  intro p z hz
  change f (p, rectangleClamp z) = f (p, ⟨z, hz⟩)
  rw [show rectangleClamp z = ⟨z, hz⟩ from Subtype.ext (rectangleClamp_val z hz)]

private def coefficientOnUnitRectangle {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥unitRectangle => tangentCurrentCoefficientVector (d w.1) w.2.val)) (i : Fin 9) :
    C(P × ↥unitRectangle, ℝ) :=
  ⟨fun w => tangentCurrentCoefficientVector (d w.1) w.2.val i, (continuous_apply i).comp hc⟩

/-- Extend the nine physical coefficient paths from the compact rectangle
by clamping. The paths retain their original values on the rectangle. -/
def tangentCoefficientPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    P → Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  fun p i => extendCoefficient ((coefficientOnUnitRectangle d hc i).curry p)

/-- Joint continuity on the compact spatial rectangle gives continuity of
the extended paths in the supremum norms of their coefficients. -/
theorem continuous_tangentCoefficientPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) : Continuous (tangentCoefficientPath d hc) :=
  continuous_pi fun i => extendCoefficient.continuous.comp (coefficientOnUnitRectangle d hc i).curry.continuous

/-- Clamping is the identity on the spatial rectangle used by the generator. -/
theorem tangentCoefficientPath_eq_on_rectangle {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (p : P) (i : Fin 9) (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    tangentCoefficientPath d hc p i z = tangentCurrentCoefficientVector (d p) z i := by
  change tangentCurrentCoefficientVector (d p) (rectangleClamp z).val i = _
  rw [rectangleClamp_val z hz]

/-- The bounded spatial generators vary continuously in operator norm for
jointly continuous families of the nine physical coefficient fields. -/
theorem continuous_tangentSpatialOperatorPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    Continuous (fun p => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc p)) :=
  continuous_tangentSpatialOperatorFromCoefficients.comp (continuous_tangentCoefficientPath d hc)

/-- On the unit torus there is a continuous family of bounded negative
spatial generators with the exact physical action on smooth tests. -/
theorem exists_continuous_tangentSpatialOperator {P : Type*} [TopologicalSpace P]
    (d : P → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    ∃ B : P → periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1, Continuous B ∧
      ∀ p (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
        (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1),
        B p (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
          -(∫ z, v z * (partialX (tangentPriceCurrent (d p) u) z + partialY (tangentFactorCurrent (d p) u) z)
            ∂rectangleMeasure 1 1) := by
  refine ⟨fun p => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc p),
    continuous_tangentSpatialOperatorPath d hc, ?_⟩
  intro p
  exact tangentSpatialOperatorFromCoefficients_on_smooth _ (d p) (hx p) (hy p)
    (tangentCoefficientPath_eq_on_rectangle d hc p)

private abbrev rectangleShift (c : ℝ × ℝ) :=
  periodicRectangleRealTranslate zero_lt_one zero_lt_one (normalizedTorusPoint 1 1 c)

private theorem tangentCurrentsFromCoefficients_translate
    (a : Coefficients) (ha : ∀ i, PeriodicXY (a i) 1 1)
    (c : ℝ × ℝ) (u : Sobolev) :
    let P := rectangleShift c
    let A := periodicUnitH1Translate c
    let b := fun i => periodicCoefficientTranslate c (a i)
    let J := tangentCurrentsFromCoefficients a u
    tangentCurrentsFromCoefficients b (A u) = (P J.1,P J.2) := by
  intro P A b J
  have m (i : Fin 9) (v : State) :
      multiplyCoefficient b i (P v) = P (multiplyCoefficient a i v) :=
    (periodicUnitRectangleTranslate_mul (a i) (ha i) c v).symm
  have k (i j : Fin 9) (v : State) :
      separatedCurrentKernel b i j (P v) = P (separatedCurrentKernel a i j v) := by
    change multiplyCoefficient b i (averageFibre (multiplyCoefficient b j (P v))) =
      P (multiplyCoefficient a i (averageFibre (multiplyCoefficient a j v)))
    have hP (v : State) : averageFibre (P v) = P (averageFibre v) :=
      (periodicUnitRectangleTranslate_fibreProjection c v).symm
    rw [m j, hP, m i]
  have hU : valueCoordinate (A u) = P (valueCoordinate u) :=
    periodicUnitH1Translate_value c u
  have hx : priceGradientCoordinate (A u) = P (priceGradientCoordinate u) :=
    (periodicUnitH1Translate_gradients c u).1
  have hy : factorGradientCoordinate (A u) = P (factorGradientCoordinate u) :=
    (periodicUnitH1Translate_gradients c u).2
  have ex : priceCurrent b (A u) = P (priceCurrent a u) := by
    unfold priceCurrent
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,hx,hy,hU,m,k,map_add,map_sub]
  have ey : factorCurrent b (A u) = P (factorCurrent a u) := by
    unfold factorCurrent
    simp only [add_apply,ContinuousLinearMap.comp_apply,hy,hU,m,map_add]
  change tangentCurrentsFromCoefficients b (A u) =
    (P (tangentCurrentsFromCoefficients a u).1,P (tangentCurrentsFromCoefficients a u).2)
  have eval (d : Coefficients) (v : Sobolev) :
      tangentCurrentsFromCoefficients d v = (priceCurrent d v,factorCurrent d v) := by
    ext <;> simp [tangentCurrentsFromCoefficients]
  rw [eval,eval,ex,ey]

/-- The weak periodic generator intertwines the Sobolev translation of
its input and the dual translation of its output. The translated generator
uses the same nine coefficient fields evaluated at the shifted coordinates. -/
theorem tangentSpatialOperatorFromCoefficients_translate
    (a : Coefficients) (ha : ∀ i, PeriodicXY (a i) 1 1)
    (c : ℝ × ℝ) (u : Sobolev) :
    tangentSpatialOperatorFromCoefficients (fun i => periodicCoefficientTranslate c (a i))
      (periodicUnitH1Translate c u) =
        periodicUnitDualTranslate c (tangentSpatialOperatorFromCoefficients a u) := by
  change periodicCurrentsNegativeDivergence 1 1 (tangentCurrentsFromCoefficients
    (fun i => periodicCoefficientTranslate c (a i)) (periodicUnitH1Translate c u)) =
      periodicUnitDualTranslate c (periodicCurrentsNegativeDivergence 1 1 (tangentCurrentsFromCoefficients a u))
  rw [tangentCurrentsFromCoefficients_translate a ha c u,
    periodicUnitCurrentsNegativeDivergence_translate]


/-- The assembled weak spatial generator depends only on the coefficient
values in the actual unit cell. -/
theorem tangentSpatialOperatorFromCoefficients_congr_on_rectangle
    (a b : Coefficients) (h : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → a i z = b i z) :
    tangentSpatialOperatorFromCoefficients a = tangentSpatialOperatorFromCoefficients b := by
  have hm (i : Fin 9) : multiplyCoefficient a i = multiplyCoefficient b i := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [Analysis.lpBoundedMultiplier_coe (a i) u, Analysis.lpBoundedMultiplier_coe (b i) u,
      ae_unitRectangle] with z ha hb hz
    exact ha.trans ((congrArg (fun d => d * u z) (h i z hz)).trans hb.symm)
  have hc : tangentCurrentsFromCoefficients a = tangentCurrentsFromCoefficients b := by
    simp only [tangentCurrentsFromCoefficients, priceCurrent, factorCurrent, separatedCurrentKernel, hm]
  unfold tangentSpatialOperatorFromCoefficients
  rw [hc]

set_option maxHeartbeats 1200000 in
/-- The commutator in the original weak domain is bounded by the spatial
shift whenever the physical coefficients are bounded and Lipschitz. -/
theorem norm_tangentSpatialOperator_translation_commutator_le
    (a : Coefficients) (ha : ∀ i, PeriodicXY (a i) 1 1)
    (B : ℝ≥0) (C : ℝ) (hB : ∀ i, LipschitzWith B (a i)) (hC : ∀ i, ‖a i‖ ≤ C)
    (c : ℝ × ℝ) (u : Sobolev) :
    let A := tangentSpatialOperatorFromCoefficients a
    ‖A (periodicUnitH1Translate c u) - periodicUnitDualTranslate c (A u)‖ ≤
      (2 * (3 + 6 * C) * B) * ‖c‖ * ‖u‖ := by
  intro A
  let b : Coefficients := fun i => periodicCoefficientTranslate c (a i)
  let V := periodicUnitH1Translate c u
  have hb (i : Fin 9) : ‖b i‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le ((norm_nonneg (a i)).trans (hC i))).mpr
    intro z
    exact ((a i).norm_coe_le_norm (z+c)).trans (hC i)
  have hd (i : Fin 9) : ‖a i - b i‖ ≤ B * ‖c‖ := by
    rw [norm_sub_rev]
    exact norm_periodicCoefficientTranslate_sub_le c (a i) (hB i)
  have h := norm_tangentSpatialOperatorFromCoefficients_sub_le a b hC hb hd
  have cov : tangentSpatialOperatorFromCoefficients b V = periodicUnitDualTranslate c (A u) :=
    tangentSpatialOperatorFromCoefficients_translate a ha c u
  rw [← cov]
  change ‖(A - tangentSpatialOperatorFromCoefficients b) V‖ ≤ _
  calc
    _ ≤ ‖A - tangentSpatialOperatorFromCoefficients b‖ * ‖V‖ := ContinuousLinearMap.le_opNorm _ V
    _ ≤ (2 * ((3 + 6 * C) * (B * ‖c‖))) * ‖V‖ := mul_le_mul_of_nonneg_right h (norm_nonneg V)
    _ = _ := by
      dsimp only [V]
      rw [(periodicUnitH1Translate c).norm_map]
      ring

end
end DufetelleMath.MathematicalFinance
