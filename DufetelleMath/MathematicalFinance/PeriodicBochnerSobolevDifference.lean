/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicBochnerSobolevReconstruction
import DufetelleMath.MathematicalFinance.PeriodicWeakEnergyTranslation

/-! The complex Fourier chart of a real Bochner Sobolev field. -/

open MeasureTheory Set Filter LSV LSV.CommonMarginal
open scoped InnerProductSpace ENNReal Topology

namespace DufetelleMath.MathematicalFinance
noncomputable section

private abbrev Freq := Fin 2 → ℤ
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)
private abbrev R := ↥(PeriodicRectangleL2 1 1)
private abbrev H (s : ℕ) := ↥(periodicSobolevHn 1 1 s)
private abbrev Index (s : ℕ) := PeriodicDerivativeIndex s
private abbrev Torus := UnitAddTorus (Fin 2)

/-- The unit rectangle real L² space embeds isometrically in the complex torus Fourier coordinates. -/
def periodicUnitRectangleFourierChart : R →ₗᵢ[ℝ] TorusState :=
  let J := (rectangleIsometry zero_lt_one zero_lt_one).symm
  { toLinearMap := (J.toLinearMap.restrictScalars ℝ).comp (realLpComplexification ν).toLinearMap
    norm_map' := fun u => (J.norm_map (realLpComplexification ν u)).trans
      ((realLpComplexification ν).norm_map u) }

private theorem periodicUnitRectangleFourierChart_leftInverse (u : R) :
    periodicRealRectangleOfTorus zero_lt_one zero_lt_one (periodicUnitRectangleFourierChart u) = u := by
  change Complex.reCLM.compLpL 2 ν ((rectangleIsometry zero_lt_one zero_lt_one)
    ((rectangleIsometry zero_lt_one zero_lt_one).symm (realLpComplexification ν u))) = u
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (realLpComplexification ν u),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) u] with z h₁ h₂
  change (Complex.reCLM.compLpL 2 ν (realLpComplexification ν u)) z = u z
  change (realLpComplexification ν u) z = (u z : ℂ) at h₂
  rw [h₁]
  change ((realLpComplexification ν u) z).re = u z
  rw [h₂, Complex.ofReal_re]

private def jetToTorus (s : ℕ) (i : Index s) : H s →L[ℝ] TorusState :=
  periodicUnitRectangleFourierChart.toContinuousLinearMap.comp (periodicSobolevCoordinate 1 1 s i)

private theorem norm_jetToTorus_le_one (s : ℕ) (i : Index s) : ‖jetToTorus s i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖periodicUnitRectangleFourierChart (u.val i)‖ ≤ 1 * ‖u‖
  rw [periodicUnitRectangleFourierChart.norm_map,one_mul]
  exact norm_le_pi_norm u.val i

/-- A real displacement in one of the two physical rectangle coordinates. -/
def unitRectangleAxisVector (i : Fin 2) (δ : ℝ) : ℝ × ℝ := if i = 0 then (δ,0) else (0,δ)

/-- Normalizing the physical axial displacement gives the axial torus shift. -/
theorem normalizedTorusPoint_unitRectangleAxisVector (i : Fin 2) (δ : ℝ) :
    normalizedTorusPoint 1 1 (unitRectangleAxisVector i δ) = unitTorusAxisShift i δ := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [unitRectangleAxisVector,unitTorusAxisShift,normalizedTorusPoint]

private theorem jetToTorus_translate (s : ℕ) (i : Index s) (h : ℝ × ℝ) (u : H s) :
    jetToTorus s i (periodicSobolevHnTranslate zero_lt_one zero_lt_one s h u) =
      unitTorusTranslation (normalizedTorusPoint 1 1 h) (jetToTorus s i u) := by
  change periodicUnitRectangleFourierChart ((periodicSobolevHnTranslate zero_lt_one zero_lt_one s h u).val i) =
    unitTorusTranslation (normalizedTorusPoint 1 1 h) (periodicUnitRectangleFourierChart (u.val i))
  rw [periodicSobolevHnTranslate_coordinate]
  exact periodicRectangleRealTranslate_fourier_chart zero_lt_one zero_lt_one _ _

private theorem jetToTorus_fourier (s : ℕ) (i : Index s) (u : H s) (n : Freq) :
    let i₀ : Index s := ⟨(0,0),by simp⟩
    ⟪UnitAddTorus.mFourierBasis n,jetToTorus s i u⟫_ℂ =
      rectangleDerivativeMultiplier 1 (n 0)^(i.val.1 : ℕ) *
        (rectangleDerivativeMultiplier 1 (n 1)^(i.val.2 : ℕ) *
          ⟪UnitAddTorus.mFourierBasis n,jetToTorus s i₀ u⟫_ℂ) := by
  intro i₀
  have h (j : Index s) :
      ⟪UnitAddTorus.mFourierBasis n,jetToTorus s j u⟫_ℂ =
        ⟪rectangleFourierBasis zero_lt_one zero_lt_one n,Complex.ofRealCLM.compLpL 2 ν (u.val j)⟫_ℂ := by
    let J := rectangleIsometry zero_lt_one zero_lt_one
    change ⟪UnitAddTorus.mFourierBasis n,J.symm (realLpComplexification ν (u.val j))⟫_ℂ =
      ⟪J (UnitAddTorus.mFourierBasis n),realLpComplexification ν (u.val j)⟫_ℂ
    rw [← J.inner_map_map, J.apply_symm_apply]
  rw [h,h]
  exact periodicSobolevHn_fourier_tests zero_lt_one zero_lt_one s u i n

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private abbrev Fields (s : ℕ) := ↥(Lp (H s) 2 μ)
private abbrev TorusFields := ↥(Lp TorusState 2 μ)

/-- Apply the rectangle shift to the full periodic jet at each Bochner time. -/
def periodicSobolevBochnerTranslate (s : ℕ) (c : ℝ × ℝ) : Fields μ s →L[ℝ] Fields μ s :=
  (periodicSobolevHnTranslate zero_lt_one zero_lt_one s c).toContinuousLinearMap.compLpL 2 μ

private def bochnerJetToTorus (s : ℕ) (i : Index s) : Fields μ s →L[ℝ] TorusFields μ :=
  (jetToTorus s i).compLpL 2 μ

private theorem bochnerJetToTorus_translate (s : ℕ) (i : Index s) (h : ℝ × ℝ) (u : Fields μ s) :
    bochnerJetToTorus μ s i (periodicSobolevBochnerTranslate μ s h u) =
      unitTorusBochnerTranslation μ (normalizedTorusPoint 1 1 h) (bochnerJetToTorus μ s i u) := by
  let J := jetToTorus s i
  let P := (periodicSobolevHnTranslate zero_lt_one zero_lt_one s h).toContinuousLinearMap
  let Q := (unitTorusTranslation (normalizedTorusPoint 1 1 h)).toContinuousLinearMap
  change J.compLpL 2 μ (P.compLpL 2 μ u) = Q.compLpL 2 μ (J.compLpL 2 μ u)
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL (P.compLpL 2 μ u), P.coeFn_compLpL u,
    Q.coeFn_compLpL (J.compLpL 2 μ u), J.coeFn_compLpL u] with t hj hp hq hk
  rw [hj,hp,hq,hk]
  exact jetToTorus_translate s i h (u t)

private theorem bochnerJetToTorus_coefficient (s : ℕ) (i : Index s) (u : Fields μ s) (n : Freq) :
    let i₀ : Index s := ⟨(0,0),by simp⟩
    unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i u) =
      (rectangleDerivativeMultiplier 1 (n 0)^(i.val.1 : ℕ) *
        rectangleDerivativeMultiplier 1 (n 1)^(i.val.2 : ℕ)) •
          unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i₀ u) := by
  intro i₀
  let M := rectangleDerivativeMultiplier 1 (n 0)^(i.val.1 : ℕ) *
    rectangleDerivativeMultiplier 1 (n 1)^(i.val.2 : ℕ)
  let V := bochnerJetToTorus μ s i u
  let W := bochnerJetToTorus μ s i₀ u
  let C := unitTorusBochnerCoefficient μ n
  change C V = M • C W
  apply Lp.ext
  filter_upwards [unitTorusBochnerCoefficient_ae μ n V, unitTorusBochnerCoefficient_ae μ n W,
    (jetToTorus s i).coeFn_compLpL u, (jetToTorus s i₀).coeFn_compLpL u,
    Lp.coeFn_smul M (C W)] with t hV hW h₁ h₀ hS
  change V t = jetToTorus s i (u t) at h₁
  change W t = jetToTorus s i₀ (u t) at h₀
  rw [hS,hV]
  change ⟪UnitAddTorus.mFourierBasis n,V t⟫_ℂ = M * C W t
  rw [hW,h₁,h₀]
  simpa only [M,mul_assoc] using jetToTorus_fourier s i (u t) n

set_option maxHeartbeats 1800000 in
private theorem exists_bochnerJetToTorus_derivative (s : ℕ) (i : Index s)
    (u : Fields μ s) (ax : Fin 2) (C : ℝ)
    (h : ∀ᶠ δ in 𝓝[≠] 0, ‖periodicSobolevBochnerTranslate μ s (unitRectangleAxisVector ax δ) u - u‖ ≤ C * |δ|) :
    ∃ v : TorusFields μ,
      (∀ n : Freq, unitTorusBochnerCoefficient μ n v =
        rectangleDerivativeMultiplier 1 (n ax) •
          unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i u)) ∧
      ‖v‖^2 ≤ C^2 := by
  let Q := bochnerJetToTorus μ s i
  have hQ : ‖Q‖ ≤ 1 := ((jetToTorus s i).norm_compLpL_le (p := 2) (μ := μ)).trans
    (norm_jetToTorus_le_one s i)
  have h' : ∀ᶠ δ in 𝓝[≠] 0, ‖((δ⁻¹ : ℝ) : ℂ) •
      (unitTorusBochnerTranslation μ (unitTorusAxisShift ax δ) (Q u) - Q u)‖^2 ≤ C^2 := by
    filter_upwards [h, self_mem_nhdsWithin] with δ hd ht
    have hδ : δ ≠ 0 := ht
    have eq : unitTorusBochnerTranslation μ (unitTorusAxisShift ax δ) (Q u) - Q u =
        Q (periodicSobolevBochnerTranslate μ s (unitRectangleAxisVector ax δ) u - u) := by
      rw [map_sub, bochnerJetToTorus_translate, normalizedTorusPoint_unitRectangleAxisVector]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv]
    calc
      _ ≤ |δ|⁻¹ * (C * |δ|) := mul_le_mul_of_nonneg_left
        ((Q.le_of_opNorm_le hQ _).trans (by simpa only [one_mul] using hd)) (by positivity)
      _ = C := by
        rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hδ),mul_one]
  obtain ⟨v,hv,hvC⟩ := exists_unitTorusBochner_derivative_field_of_differenceBound μ ax (Q u) (C^2) h'
  refine ⟨v,fun n => ?_,hvC⟩
  simpa only [rectangleDerivativeMultiplier,div_one,Complex.real_smul] using hv n

private def representedJet (s : ℕ) (i : Index s) (n : Freq) : ℂ :=
  rectangleDerivativeMultiplier 1 (n 0)^(i.val.1 : ℕ) *
    rectangleDerivativeMultiplier 1 (n 1)^(i.val.2 : ℕ)

private def indexOf {s : ℕ} (m n : ℕ) (h : m+n ≤ s) : Index s :=
  ⟨(⟨m,by omega⟩, ⟨n,by omega⟩),h⟩

set_option maxHeartbeats 2400000 in
private theorem exists_higherJetFourierCoordinate (s : ℕ) (u : Fields μ s)
    (C : ℝ)
    (h : ∀ ax, ∀ᶠ δ in 𝓝[≠] 0, ‖periodicSobolevBochnerTranslate μ s (unitRectangleAxisVector ax δ) u - u‖ ≤ C * |δ|)
    (i : Index (s+1)) :
    let i₀ : Index s := ⟨(0,0),by simp⟩
    ∃ v : TorusFields μ, ∀ n, unitTorusBochnerCoefficient μ n v =
      representedJet (s+1) i n • unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i₀ u) := by
  intro i₀
  let m := i.val.1.val
  let k := i.val.2.val
  have ht : m+k ≤ s+1 := i.prop
  by_cases hm : m = 0
  · by_cases hk : k = 0
    · refine ⟨bochnerJetToTorus μ s i₀ u,fun n => ?_⟩
      change _ = (rectangleDerivativeMultiplier 1 (n 0)^m *
        rectangleDerivativeMultiplier 1 (n 1)^k) • _
      rw [hm,hk,pow_zero,pow_zero,mul_one,one_smul]
    · let j : Index s := indexOf m (k-1) (by omega)
      obtain ⟨v,hv,_⟩ := exists_bochnerJetToTorus_derivative μ s j u 1 C (h 1)
      refine ⟨v,fun n => ?_⟩
      rw [hv n,bochnerJetToTorus_coefficient]
      change rectangleDerivativeMultiplier 1 (n 1) •
          ((rectangleDerivativeMultiplier 1 (n 0)^m * rectangleDerivativeMultiplier 1 (n 1)^(k-1)) • _) =
        (rectangleDerivativeMultiplier 1 (n 0)^m * rectangleDerivativeMultiplier 1 (n 1)^k) • _
      rw [smul_smul]
      congr 1
      have hPow (a : ℂ) : a^k = a^(k-1) * a :=
        (congrArg (fun e : ℕ => a^e) (show k = (k-1)+1 by omega)).trans (pow_succ _ _)
      rw [hPow]
      ring
  · let j : Index s := indexOf (m-1) k (by omega)
    obtain ⟨v,hv,_⟩ := exists_bochnerJetToTorus_derivative μ s j u 0 C (h 0)
    refine ⟨v,fun n => ?_⟩
    rw [hv n,bochnerJetToTorus_coefficient]
    change rectangleDerivativeMultiplier 1 (n 0) •
        ((rectangleDerivativeMultiplier 1 (n 0)^(m-1) * rectangleDerivativeMultiplier 1 (n 1)^k) • _) =
      (rectangleDerivativeMultiplier 1 (n 0)^m * rectangleDerivativeMultiplier 1 (n 1)^k) • _
    rw [smul_smul]
    congr 1
    have hPow (a : ℂ) : a^m = a^(m-1) * a :=
      (congrArg (fun e : ℕ => a^e) (show m = (m-1)+1 by omega)).trans (pow_succ _ _)
    rw [hPow]
    ring


private theorem bochnerJetToTorus_leftInverse (s : ℕ) (i : Index s) (u : Fields μ s) :
    (periodicRealRectangleOfTorus zero_lt_one zero_lt_one).compLpL 2 μ (bochnerJetToTorus μ s i u) =
      (periodicSobolevCoordinate 1 1 s i).compLpL 2 μ u := by
  let R := periodicRealRectangleOfTorus zero_lt_one zero_lt_one
  let Q := periodicSobolevCoordinate 1 1 s i
  let J := jetToTorus s i
  change R.compLpL 2 μ (J.compLpL 2 μ u) = Q.compLpL 2 μ u
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL (J.compLpL 2 μ u),J.coeFn_compLpL u,Q.coeFn_compLpL u] with t hr hj hq
  rw [hr,hj,hq]
  exact periodicUnitRectangleFourierChart_leftInverse (Q (u t))

set_option maxHeartbeats 3400000 in
/-- Bounded spatial difference quotients in the periodic Bochner jet
give one additional Sobolev derivative. The higher-order Bochner field
restricts to precisely the original weak field. -/
theorem exists_periodicBochnerSobolev_succ_of_differenceBound (s : ℕ) (u : Fields μ s) (C : ℝ)
    (h : ∀ ax, ∀ᶠ δ in 𝓝[≠] 0, ‖periodicSobolevBochnerTranslate μ s (unitRectangleAxisVector ax δ) u - u‖ ≤ C * |δ|) :
    ∃ v : Fields μ (s+1), (periodicSobolevHnRestrict 1 1 (Nat.le_succ s)).compLpL 2 μ v = u := by
  let i₀ : Index s := ⟨(0,0),by simp⟩
  let c (n : Freq) := unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i₀ u)
  have hfields (i : Index (s+1)) : ∃ w : TorusFields μ, ∀ n,
      unitTorusBochnerCoefficient μ n w = representedJet (s+1) i n • c n :=
    exists_higherJetFourierCoordinate μ s u C h i
  choose w hw using hfields
  obtain ⟨v,hv⟩ := exists_periodicBochnerSobolev_of_fourierCoordinates μ
    zero_lt_one zero_lt_one (s+1) c w hw
  let lift (i : Index s) : Index (s+1) :=
    indexOf i.val.1.val i.val.2.val (i.prop.trans (Nat.le_succ s))
  have same (i : Index s) : w (lift i) = bochnerJetToTorus μ s i u := by
    apply unitTorusBochnerCoefficient_injective μ
    funext n
    change unitTorusBochnerCoefficient μ n (w (lift i)) =
      unitTorusBochnerCoefficient μ n (bochnerJetToTorus μ s i u)
    rw [hw,bochnerJetToTorus_coefficient]
    rfl
  have eq (i : Index s) : (periodicSobolevCoordinate 1 1 (s+1) (lift i)).compLpL 2 μ v =
      (periodicSobolevCoordinate 1 1 s i).compLpL 2 μ u := by
    rw [hv (lift i), same,bochnerJetToTorus_leftInverse]
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ s)
  refine ⟨v,Lp.ext ?_⟩
  have e (i : Index s) : ∀ᵐ t ∂μ, (v t).val (lift i) = (u t).val i := by
    let A := periodicSobolevCoordinate 1 1 (s+1) (lift i)
    let B := periodicSobolevCoordinate 1 1 s i
    have hAB : A.compLpL 2 μ v = B.compLpL 2 μ u := eq i
    filter_upwards [A.coeFn_compLpL v,B.coeFn_compLpL u] with t ha hb
    change A (v t) = B (u t)
    exact ha.symm.trans ((congrArg (fun f : Lp _ 2 μ => f t) hAB).trans hb)
  filter_upwards [R.coeFn_compLpL v,ae_all_iff.mpr e] with t ht hi
  rw [ht]
  exact Subtype.ext (funext hi)

set_option maxHeartbeats 2500000 in
/-- The weak Bochner H¹ field lifts to H² when both axial difference
quotients of its original energy jet are bounded. -/
theorem exists_periodicWeakBochnerH2_of_differenceBound
    (u : Lp (periodicSobolevH1 1 1) 2 μ) (C : ℝ)
    (h : ∀ ax, ∀ᶠ δ in 𝓝[≠] 0,
      ‖(periodicUnitH1Translate (unitRectangleAxisVector ax δ)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ u -
        u‖ ≤ C * |δ|) :
    ∃ v : Lp (H 2) 2 μ, (periodicSobolevHnToH1 1 1 (by decide : 1 ≤ 2)).compLpL 2 μ v = u := by
  let j := periodicUnitFirstJetEquiv
  let Q : periodicSobolevH1 1 1 →L[ℝ] H 1 := j.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let w := Q.compLpL 2 μ u
  have hQ : ‖Q‖ ≤ 1 := j.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hT (c : ℝ × ℝ) :
      periodicSobolevBochnerTranslate μ 1 c w =
        Q.compLpL 2 μ ((periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ u) := by
    let A := (periodicUnitH1Translate c).toContinuousLinearEquiv.toContinuousLinearMap
    let B := (periodicSobolevHnTranslate zero_lt_one zero_lt_one 1 c).toContinuousLinearMap
    change B.compLpL 2 μ (Q.compLpL 2 μ u) = Q.compLpL 2 μ (A.compLpL 2 μ u)
    apply Lp.ext
    filter_upwards [B.coeFn_compLpL (Q.compLpL 2 μ u), Q.coeFn_compLpL u,
      Q.coeFn_compLpL (A.compLpL 2 μ u), A.coeFn_compLpL u] with t h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    change B (j.symm (u t)) = j.symm (j (B (j.symm (u t))))
    rw [j.symm_apply_apply]
  have hb (ax : Fin 2) : ∀ᶠ δ in 𝓝[≠] 0,
      ‖periodicSobolevBochnerTranslate μ 1 (unitRectangleAxisVector ax δ) w - w‖ ≤ C * |δ| := by
    filter_upwards [h ax] with δ hd
    rw [hT,show w = Q.compLpL 2 μ u from rfl,← map_sub]
    exact ((Q.compLpL 2 μ).le_of_opNorm_le ((Q.norm_compLpL_le (p := 2) (μ := μ)).trans hQ) _).trans
      (by simpa only [one_mul] using hd)
  obtain ⟨v,hv⟩ := exists_periodicBochnerSobolev_succ_of_differenceBound μ 1 w C hb
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ 1)
  let S := periodicSobolevHnToH1 1 1 (by decide : 1 ≤ 2)
  have he : R.compLpL 2 μ v = Q.compLpL 2 μ u := hv
  refine ⟨v,Lp.ext ?_⟩
  have e := (R.coeFn_compLpL (p := 2) v).symm.trans (he ▸ Q.coeFn_compLpL (p := 2) u)
  filter_upwards [S.coeFn_compLpL v,e] with t hs hr
  change S.compLpL 2 μ v t = u t
  rw [hs]
  have hh : j (R (v t)) = u t := (congrArg j hr).trans (j.apply_symm_apply _)
  exact hh

end

end
end DufetelleMath.MathematicalFinance
