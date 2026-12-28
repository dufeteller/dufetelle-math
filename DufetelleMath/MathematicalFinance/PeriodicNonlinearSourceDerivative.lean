/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceAnalytic
import DufetelleMath.MathematicalFinance.PeriodicPhysicalNonlinearSource

/-! State and direct data differentiation of the periodic nonlinear source. -/

open MeasureTheory Set

open scoped Ring

namespace DufetelleMath.MathematicalFinance.BanachLSV

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A]

omit [CompleteSpace A] [Nontrivial A] in
private theorem binomial_zero (a : ℝ) :
    (Analysis.banachBinomialSeries ℝ A a).sum 0 = 1 := by
  rw [Analysis.banachBinomialSeries_eq_binomialSeries, Algebra.algebraMap_self_apply]
  unfold binomialSeries
  change FormalMultilinearSeries.ofScalarsSum (fun n => Ring.choose a n) (0 : A) = 1
  simp

omit [Nontrivial A] in
private theorem hasFDerivAt_binomial_zero (a : ℝ) (ha : |a| ≤ 1) :
    HasFDerivAt (Analysis.banachBinomialSeries ℝ A a).sum
      (a • ContinuousLinearMap.id ℝ A) 0 := by
  have h := (Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one ℝ A a ha).hasFPowerSeriesAt.hasFDerivAt
  convert h using 1
  ext z
  rw [Analysis.banachBinomialSeries_eq_binomialSeries, Algebra.algebraMap_self_apply]
  unfold binomialSeries
  rw [continuousMultilinearCurryFin1_apply]
  have he : Fin.snoc (0 : Fin 0 → A) z = fun _ => z := by
    funext j
    fin_cases j
    rfl
  rw [he, FormalMultilinearSeries.ofScalars_apply_eq, Ring.choose_one_right, pow_one]
  rfl

private theorem hasFDerivAt_inverse_one_add_at_zero :
    HasFDerivAt (fun z : A => (1 + z)⁻¹ʳ) (-ContinuousLinearMap.id ℝ A) 0 := by
  have h := (hasFPowerSeriesOnBall_inverse_one_add ℝ A).hasFPowerSeriesAt.hasFDerivAt
  convert h using 1
  ext z
  rw [continuousMultilinearCurryFin1_apply]
  have he : Fin.snoc (0 : Fin 0 → A) z = fun _ => z := by
    funext j
    fin_cases j
    rfl
  rw [he, alternatingGeometricSeries, FormalMultilinearSeries.ofScalars_apply_eq, pow_one, pow_one]
  simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The state derivative of the factorized source at the reference. The maps `q` and `w`
are the relative price marginal and relative factor moment applied to a state increment. -/
theorem fderiv_normalizedNonlinearSource_state_apply (D : Fin 4 → A →L[ℝ] V)
    (q w : A →L[ℝ] A) (p ρ η b c sqrtc : A) (u : A) :
    fderiv ℝ (fun z : A => normalizedNonlinearSource D (p + z) ρ η b c sqrtc
      ![0, 0, q z, w z]) 0 u =
      D 0 (c * (u + p * (q u - w u))) +
      D 1 (ρ * η * sqrtc * (u + (1/2 : ℝ) • (p * (q u - w u)))) +
      D 2 (η^2 * u) - D 3 (b * u) := by
  let S := sqrtOneAdd (𝕂 := ℝ) (A := A)
  let I := invSqrtOneAdd (𝕂 := ℝ) (A := A)
  have hs : S 0 = 1 := binomial_zero _
  have hi : I 0 = 1 := binomial_zero _
  have hInv : HasFDerivAt (fun z => (1 + w z)⁻¹ʳ) (-w) 0 := by
    have h := (show HasFDerivAt (fun z : A => (1+z)⁻¹ʳ) (-ContinuousLinearMap.id ℝ A) (w 0) by
      rw [map_zero]
      exact hasFDerivAt_inverse_one_add_at_zero).comp 0 w.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp] using h
  have hroot : HasFDerivAt (fun z => S (q z)) ((1/2 : ℝ) • q) 0 := by
    have h : HasFDerivAt S ((1/2 : ℝ) • ContinuousLinearMap.id ℝ A) (q 0) := by
      rw [map_zero]
      exact hasFDerivAt_binomial_zero _ (by norm_num)
    simpa only [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using h.comp 0 q.hasFDerivAt
  have hInvRoot : HasFDerivAt (fun z => I (w z)) ((-(1 : ℝ)/2) • w) 0 := by
    have h : HasFDerivAt I ((-(1 : ℝ)/2) • ContinuousLinearMap.id ℝ A) (w 0) := by
      rw [map_zero]
      exact hasFDerivAt_binomial_zero _ (by norm_num)
    simpa only [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using h.comp 0 w.hasFDerivAt
  have hp := (hasFDerivAt_id (𝕜 := ℝ) (0 : A)).const_add p
  have hq := q.hasFDerivAt.const_add 1 (x := (0 : A))
  have hc := (((hq.mul hInv).const_mul c).mul hp)
  have hmix := (((hroot.mul hInvRoot).const_mul (ρ * η * sqrtc)).mul hp)
  have hsp := ((D 0).hasFDerivAt.comp 0 hc).add ((D 1).hasFDerivAt.comp 0 hmix)
  have hder := (hsp.add ((D 2).hasFDerivAt.comp 0 (hp.const_mul (η^2)))).sub
    ((D 3).hasFDerivAt.comp 0 (hp.const_mul b))
  have hfun : (fun z : A => normalizedNonlinearSource D (p + z) ρ η b c sqrtc ![0, 0, q z, w z]) =
      fun z => D 0 ((c * ((1+q z) * (1+w z)⁻¹ʳ)) * (p+z)) +
        D 1 (((ρ*η*sqrtc) * (S (q z) * I (w z))) * (p+z)) +
        D 2 ((η^2) * (p+z)) - D 3 (b * (p+z)) := by
    funext z
    have v₀ : (![0, 0, q z, w z] : Fin 4 → A) 0 = 0 := rfl
    have v₁ : (![0, 0, q z, w z] : Fin 4 → A) 1 = 0 := rfl
    have v₂ : (![0, 0, q z, w z] : Fin 4 → A) 2 = q z := rfl
    have v₃ : (![0, 0, q z, w z] : Fin 4 → A) 3 = w z := rfl
    simp only [normalizedNonlinearSource, normalizedPriceCoefficients, v₀, v₁, v₂, v₃, add_zero,
      one_mul, show sqrtOneAdd (𝕂 := ℝ) (0 : A) = 1 from hs, mul_assoc, S, I]
  have hder' : HasFDerivAt (fun z => D 0 ((c * ((1+q z) * (1+w z)⁻¹ʳ)) * (p+z)) +
        D 1 (((ρ*η*sqrtc) * (S (q z) * I (w z))) * (p+z)) +
        D 2 ((η^2) * (p+z)) - D 3 (b * (p+z))) _ (0 : A) := hder
  rw [hfun, hder'.fderiv]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
    ContinuousLinearMap.id_apply, id_eq, Pi.mul_apply, map_zero, hs, hi, add_zero, Ring.inverse_one,
    mul_one, one_mul, smul_eq_mul, neg_div, Algebra.smul_def, map_neg]
  congr 3
  · exact congrArg (D 0) (by ring)
  · exact congrArg (D 1) (by ring)

/-- The state slice differentiates with the relative factor moment correction. -/
theorem fderiv_sourceOnIncrements_state_apply (P : A →L[ℝ] A) (D : Fin 4 → A →L[ℝ] V)
    (p v ρ η b c sqrtc inva invv invq invA u : A) :
    let ell := P (v*u) * invA - P u * invq
    fderiv ℝ (fun z : A => sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA
      ![z, 0, 0, 0, 0, 0]) 0 u =
      D 0 (c * (u - p * ell)) +
      D 1 (ρ * η * sqrtc * (u - (1/2 : ℝ) • (p * ell))) + D 2 (η^2 * u) - D 3 (b*u) := by
  intro ell
  let q : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A invq).comp P
  let w : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A invA).comp (P.comp (ContinuousLinearMap.mul ℝ A v))
  have he : (fun z : A => sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA
      ![z, 0, 0, 0, 0, 0]) =
      fun z => normalizedNonlinearSource D (p+z) ρ η b c sqrtc ![0, 0, q z, w z] := by
    funext z
    change normalizedNonlinearSource D (p+z) (ρ+0) (η+0) (b+0) c sqrtc
      (relativePriceIncrements P p v inva invv invq invA z 0 0) = _
    have hx : relativePriceIncrements P p v inva invv invq invA z 0 0 = ![0, 0, q z, w z] := by
      funext i
      fin_cases i
      · exact zero_mul _
      · exact zero_mul _
      · exact mul_comm _ _
      · change (P ((v+0)*(p+z)) - P (v*p)) * invA = invA * P (v*z)
        rw [add_zero, mul_add, map_add, add_sub_cancel_left, mul_comm]
    rw [add_zero, add_zero, add_zero, hx]
  rw [he, fderiv_normalizedNonlinearSource_state_apply D q w p ρ η b c sqrtc u]
  have hrel : q u - w u = -ell := by
    change invq * P u - invA * P (v*u) = -(P (v*u) * invA - P u * invq)
    ring
  rw [hrel, mul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- The direct data derivative of the normalized source with the density
held fixed. The three relative increments are those of the local variance,
the factor variance, and the averaged factor moment. -/
theorem hasDerivAt_normalizedNonlinearSource_data
    (D : Fin 4 → A →L[ℝ] V) (p ρ η b c sqrtc α β γ dρ dη db : A) :
    let κ := α + β - γ
    HasDerivAt (fun t : ℝ => normalizedNonlinearSource D p (ρ+t • dρ) (η+t • dη) (b+t • db) c sqrtc
      ![t • α,t • β,0,t • γ])
      (D 0 (c * κ * p) +
        D 1 ((dρ*η*sqrtc + ρ*dη*sqrtc + (1/2 : ℝ) • (ρ*η*sqrtc*κ))*p) +
        D 2 (((2 : ℝ) • (η*dη))*p) - D 3 (db*p)) 0 := by
  intro κ
  let S := sqrtOneAdd (𝕂 := ℝ) (A := A)
  let I := invSqrtOneAdd (𝕂 := ℝ) (A := A)
  have hs : S 0 = 1 := binomial_zero _
  have hi : I 0 = 1 := binomial_zero _
  have line (w : A) : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hInv : HasDerivAt (fun t : ℝ => (1+t • γ)⁻¹ʳ) (-γ) 0 := by
    have H := hasFDerivAt_inverse_one_add_at_zero (A := A)
    simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.id_apply] using
      H.comp_hasDerivAt_of_eq 0 (line γ) (zero_smul ℝ γ).symm
  have hroot (r : A) : HasDerivAt (fun t : ℝ => S (t • r)) ((1/2 : ℝ) • r) 0 := by
    have H : HasFDerivAt S ((1/2 : ℝ) • ContinuousLinearMap.id ℝ A) 0 :=
      hasFDerivAt_binomial_zero _ (by norm_num)
    simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply] using
      H.comp_hasDerivAt_of_eq 0 (line r) (zero_smul ℝ r).symm
  have hInvRoot : HasDerivAt (fun t : ℝ => I (t • γ)) ((-(1 : ℝ)/2) • γ) 0 := by
    have H : HasFDerivAt I ((-(1 : ℝ)/2) • ContinuousLinearMap.id ℝ A) 0 :=
      hasFDerivAt_binomial_zero _ (by norm_num)
    simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply] using
      H.comp_hasDerivAt_of_eq 0 (line γ) (zero_smul ℝ γ).symm
  have ha := (line α).const_add 1
  have hb := (line β).const_add 1
  have hρ := (line dρ).const_add ρ
  have hη := (line dη).const_add η
  have hc := (((ha.mul hb).mul hInv).const_mul c).mul_const p
  have hrootProduct := (((hroot α).mul (hroot β)).mul hInvRoot).const_mul sqrtc
  have hm := ((hρ.mul hη).mul hrootProduct).mul_const p
  have he := (hη.pow 2).mul_const p
  have hb' := ((line db).const_add b).mul_const p
  have hsum := (((D 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).add ((D 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm)).add
    ((D 2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) he)
  have hd := hsum.sub ((D 3).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb')
  convert hd using 1
  · funext t
    have v₀ : (![t • α,t • β,0,t • γ] : Fin 4 → A) 0 = t • α := rfl
    have v₁ : (![t • α,t • β,0,t • γ] : Fin 4 → A) 1 = t • β := rfl
    have v₂ : (![t • α,t • β,0,t • γ] : Fin 4 → A) 2 = 0 := rfl
    have v₃ : (![t • α,t • β,0,t • γ] : Fin 4 → A) 3 = t • γ := rfl
    simp only [normalizedNonlinearSource, normalizedPriceCoefficients, v₀, v₁, v₂, v₃,
      Function.comp_def, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, S, I, add_zero, mul_one,
      show sqrtOneAdd (𝕂 := ℝ) (0 : A) = 1 from hs]
  · simp only [zero_smul,add_zero,one_mul,mul_one, Ring.inverse_one, hs, hi,
      Pi.mul_apply]
    congr 3
    · exact congrArg (D 0) (by dsimp only [κ]; ring)
    · exact congrArg (D 1) (by dsimp only [κ]; simp only [Algebra.smul_def, neg_div, map_neg]; ring)
    · norm_num [Algebra.smul_def, mul_assoc]
      rw [map_ofNat]

/-- The factor-moment correction in the direct data derivative is the
relative variation of factor variance minus its weighted fibre moment. -/
theorem hasDerivAt_sourceOnIncrements_data (P : A →L[ℝ] A) (D : Fin 4 → A →L[ℝ] V)
    (p v ρ η b c sqrtc inva invv invq invA da dv dρ dη db : A) :
    let κ := da*inva + (dv*invv - P (dv*p)*invA)
    HasDerivAt (fun t : ℝ => sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA
      ![0,t • da,t • dv,t • dρ,t • dη,t • db])
      (D 0 (c * κ * p) +
        D 1 ((dρ*η*sqrtc + ρ*dη*sqrtc + (1/2 : ℝ) • (ρ*η*sqrtc*κ))*p) +
        D 2 (((2 : ℝ) • (η*dη))*p) - D 3 (db*p)) 0 := by
  intro κ
  have he : (fun t : ℝ => sourceOnIncrements P D p v ρ η b c sqrtc inva invv invq invA
      ![0,t • da,t • dv,t • dρ,t • dη,t • db]) =
      fun t => normalizedNonlinearSource D p (ρ+t • dρ) (η+t • dη) (b+t • db) c sqrtc
        ![t • (da*inva),t • (dv*invv),0,t • (P (dv*p)*invA)] := by
    funext t
    change normalizedNonlinearSource D (p+0) (ρ+t • dρ) (η+t • dη) (b+t • db) c sqrtc
      (relativePriceIncrements P p v inva invv invq invA 0 (t • da) (t • dv)) = _
    have hx : relativePriceIncrements P p v inva invv invq invA 0 (t • da) (t • dv) =
        ![t • (da*inva),t • (dv*invv),0,t • (P (dv*p)*invA)] := by
      funext i
      fin_cases i
      · exact smul_mul_assoc _ _ _
      · exact smul_mul_assoc _ _ _
      · change P 0 * invq = 0
        rw [map_zero, zero_mul]
      · change (P ((v+t • dv)*(p+0)) - P (v*p)) * invA = t • (P (dv*p)*invA)
        rw [add_zero, add_mul, smul_mul_assoc, map_add, map_smul, add_sub_cancel_left, smul_mul_assoc]
    rw [add_zero,hx]
  rw [he]
  have h := hasDerivAt_normalizedNonlinearSource_data D p ρ η b c sqrtc (da*inva) (dv*invv)
    (P (dv*p)*invA) dρ dη db
  rw [add_sub_assoc] at h
  exact h

end DufetelleMath.MathematicalFinance.BanachLSV

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s

/-- The relative state variation of the conditional factor moment in the periodic time algebra. -/
noncomputable def periodicRelativeFactorMomentDerivative
    (v p u : Z (hT := hT) (s := s)) : Z (hT := hT) (s := s) :=
  periodicPriceFibreAverage (v * u) * (periodicPriceFibreAverage (v * p))⁻¹ʳ -
    periodicPriceFibreAverage u * (periodicPriceFibreAverage p)⁻¹ʳ

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Differentiating the real periodic source in the density alone gives the four spatial terms.
The diagonal flux contains `u - p ℓ(u)` and the mixed flux contains `u - p ℓ(u) / 2`. -/
theorem fderiv_periodicPhysicalNonlinearSource_state_apply
    (a v p ρ η b sqrtc u : Z (hT := hT) (s := s)) :
    let A := Z (hT := hT) (s := s)
    let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
    let c := periodicPhysicalPriceCoefficient a v p
    let ell := periodicRelativeFactorMomentDerivative (hT := hT) (s := s) v p u
    let N (z : A) : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T)) :=
      periodicPhysicalNonlinearSource (hT := hT) (s := s) a v p ρ η b sqrtc 0 0 z 0 0 0
    fderiv ℝ N 0 u =
      D 0 (c * (u - p * ell)) +
      D 1 (ρ * η * sqrtc * (u - (1/2 : ℝ) • (p * ell))) + D 2 (η^2 * u) - D 3 (b*u) :=
  BanachLSV.fderiv_sourceOnIncrements_state_apply
    (periodicTimeAlgebraFibreProjection (hT := hT) (s := s))
    (periodicTimeAlgebraSourceOperator (hT := hT) (s := s)) p v ρ η b
    (periodicPhysicalPriceCoefficient a v p) sqrtc a⁻¹ʳ v⁻¹ʳ (periodicPriceFibreAverage p)⁻¹ʳ
    (periodicPriceFibreAverage (v*p))⁻¹ʳ u

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The state correction in the periodic algebra evaluates to the two physical fibre ratios. -/
theorem eval_periodicRelativeFactorMomentDerivative
    (v p u : Z (hT := hT) (s := s)) (tx : ↥(Icc 0 T) × PeriodicUnitCell)
    (hq : IsUnit (periodicPriceFibreAverage p)) (hA : IsUnit (periodicPriceFibreAverage (v*p))) :
    let J (g : Z (hT := hT) (s := s)) := ∫ y in Icc (0 : ℝ) 1,
      PeriodicSobolevTimeAlgebra.evalAlgHom (tx.1, periodicPriceFibreSlice tx.2 y) g
    PeriodicSobolevTimeAlgebra.evalAlgHom tx (periodicRelativeFactorMomentDerivative v p u) =
      J (v*u) / J (v*p) - J u / J p := by
  intro J
  let ev := PeriodicSobolevTimeAlgebra.evalAlgHom (hT := hT) (s := s) tx
  have hi (g : Z (hT := hT) (s := s)) (hg : IsUnit g) : ev g⁻¹ʳ = (ev g)⁻¹ := by
    have hn : ev g ≠ 0 := (hg.map ev.toMonoidHom).ne_zero
    have e := congrArg ev (Ring.mul_inverse_cancel g hg)
    rw [map_mul, map_one] at e
    exact (mul_left_cancel₀ hn) (e.trans (mul_inv_cancel₀ hn).symm)
  change ev (periodicPriceFibreAverage (v*u) * (periodicPriceFibreAverage (v*p))⁻¹ʳ -
    periodicPriceFibreAverage u * (periodicPriceFibreAverage p)⁻¹ʳ) = _
  simp only [map_sub, map_mul, hi _ hA, hi _ hq, div_eq_mul_inv]
  rw [eval_periodicPriceFibreAverage (v*u) tx, eval_periodicPriceFibreAverage (v*p) tx,
    eval_periodicPriceFibreAverage u tx, eval_periodicPriceFibreAverage p tx]

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The Fréchet differential of the physical source in a pure data direction.
The density remains fixed and the mixed-flux formula is valid at zero correlation. -/
theorem fderiv_periodicPhysicalNonlinearSourceOnIncrements_data_apply
    (a v p ρ η b sqrtc da dv dρ dη db : Z (hT := hT) (s := s)) :
    let P := periodicTimeAlgebraFibreProjection (hT := hT) (s := s)
    let D := periodicTimeAlgebraSourceOperator (hT := hT) (s := s)
    let c := periodicPhysicalPriceCoefficient a v p
    let κ := da*a⁻¹ʳ + (dv*v⁻¹ʳ - P (dv*p)*(P (v*p))⁻¹ʳ)
    fderiv ℝ (periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc) 0 ![0,da,dv,dρ,dη,db] =
      D 0 (c * κ * p) +
        D 1 ((dρ*η*sqrtc + ρ*dη*sqrtc + (1/2 : ℝ) • (ρ*η*sqrtc*κ))*p) +
        D 2 (((2 : ℝ) • (η*dη))*p) - D 3 (db*p) := by
  intro P D c κ
  let N := periodicPhysicalNonlinearSourceOnIncrements a v p ρ η b sqrtc
  let δ : Fin 6 → Z (hT := hT) (s := s) := ![0,da,dv,dρ,dη,db]
  have hline : HasDerivAt (fun t : ℝ => t • δ) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δ
  have hN := (analyticAt_periodicPhysicalNonlinearSourceOnIncrements_zero a v p ρ η b sqrtc).differentiableAt.hasFDerivAt
  have hDN := hN.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ δ).symm
  have he : N ∘ (fun t : ℝ => t • δ) =
      fun t => BanachLSV.sourceOnIncrements P D p v ρ η b c sqrtc a⁻¹ʳ v⁻¹ʳ
        (P p)⁻¹ʳ (P (v*p))⁻¹ʳ ![0,t • da,t • dv,t • dρ,t • dη,t • db] := by
    funext t
    have hz : t • δ = ![0,t • da,t • dv,t • dρ,t • dη,t • db] := by
      funext i
      fin_cases i
      · change t • (0 : Z (hT := hT) (s := s)) = 0
        exact smul_zero t
      all_goals rfl
    change N (t • δ) = _
    rw [hz]
    rfl
  have h := BanachLSV.hasDerivAt_sourceOnIncrements_data P D p v ρ η b c sqrtc a⁻¹ʳ v⁻¹ʳ
    (P p)⁻¹ʳ (P (v*p))⁻¹ʳ da dv dρ dη db
  rw [← he] at h
  exact hDN.unique h

end DufetelleMath.MathematicalFinance
