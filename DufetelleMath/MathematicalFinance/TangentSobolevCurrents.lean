/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSmoothSobolev
import DufetelleMath.MathematicalFinance.TangentTorusCurrents
import DufetelleMath.MathematicalFinance.TangentWeightedBalance

/-! Bounded extension of the two physical tangent currents to periodic H¹. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable local instance (Lx Ly : ℝ) : NormedAddCommGroup (periodicSobolevHminusOne Lx Ly) :=
  inferInstanceAs (NormedAddCommGroup (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))

noncomputable local instance (Lx Ly : ℝ) : NormedSpace ℝ (periodicSobolevHminusOne Lx Ly) :=
  inferInstanceAs (NormedSpace ℝ (periodicSobolevH1 Lx Ly →L[ℝ] ℝ))

private noncomputable def smoothTangentProfile (L : ℝ) (K A B : ℝ × ℝ → ℝ)
    (sK : ContDiff ℝ ∞ K) : smoothPeriodicFunctions 1 1 →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun u z := A z * u.val z - B z * tangentMomentDirection L K u.val z.1
  map_add' u v := by
    funext z
    let line (y : ℝ) := (z.1,y)
    have cc : Continuous line := continuous_const.prodMk continuous_id
    have iu : IntegrableOn (fun y => K (line y) * u.val (line y)) (Icc 0 L) volume :=
      ((sK.continuous.mul u.property.1.continuous).comp cc).integrableOn_Icc
    have iv : IntegrableOn (fun y => K (line y) * v.val (line y)) (Icc 0 L) volume :=
      ((sK.continuous.mul v.property.1.continuous).comp cc).integrableOn_Icc
    change A z * (u.val z + v.val z) - B z * (∫ y in Icc 0 L, K (line y) * (u.val (line y) + v.val (line y))) =
      A z * u.val z - B z * (∫ y in Icc 0 L, K (line y) * u.val (line y)) +
      (A z * v.val z - B z * (∫ y in Icc 0 L, K (line y) * v.val (line y)))
    simp_rw [mul_add]
    rw [integral_add iu iv]
    ring
  map_smul' r u := by
    funext z
    let line (y : ℝ) := (z.1,y)
    change A z * (r * u.val z) - B z * (∫ y in Icc 0 L, K (line y) * (r * u.val (line y))) =
      r * (A z * u.val z - B z * (∫ y in Icc 0 L, K (line y) * u.val (line y)))
    simp_rw [mul_left_comm (K (line _)) r]
    rw [integral_const_mul]
    ring

private theorem smoothTangentProfile_smooth (L : ℝ) (K A B : ℝ × ℝ → ℝ)
    (sk : ContDiff ℝ ∞ K) (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (u : smoothPeriodicFunctions 1 1) :
    ContDiff ℝ ∞ (smoothTangentProfile L K A B sk u) :=
  (sa.mul u.property.1).sub (sb.mul ((smooth_marginal L _ (sk.mul u.property.1)).comp contDiff_fst))

private noncomputable def smoothTangentCurrentsRaw (d : TorusLSVData) :
    smoothPeriodicFunctions 1 1 →ₗ[ℝ] ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) := by
  let k := tangentMomentKernel d.Ly d.p d.V
  let C := tangentMixedMultiplier d
  let E := fun z : ℝ × ℝ => d.eta z.2 ^ 2
  have sk : ContDiff ℝ ∞ k := (d.smooth_w.sub contDiff_const).div
    (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have sc : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have se : ContDiff ℝ ∞ E := (d.seta.comp contDiff_snd).pow 2
  let T := smoothTangentProfile d.Ly k d.aw (fun z => d.aw z * d.p z) sk
  let S := smoothTangentProfile d.Ly k C (fun z => C z * d.p z / 2) sk
  have sT (u : smoothPeriodicFunctions 1 1) : ContDiff ℝ ∞ (T u) :=
    smoothTangentProfile_smooth _ _ _ _ sk d.smooth_aw (d.smooth_aw.mul d.sp) u
  have sS (u : smoothPeriodicFunctions 1 1) : ContDiff ℝ ∞ (S u) :=
    smoothTangentProfile_smooth _ _ _ _ sk sc ((sc.mul d.sp).div_const 2) u
  let X (u : smoothPeriodicFunctions 1 1) := fun z => (partialX (T u) z + T u z) / 2 + partialY (S u) z
  let Y (u : smoothPeriodicFunctions 1 1) := fun z =>
    partialY (fun w => E w * u.val w) z / 2 - d.b z.2 * u.val z
  refine { toFun := fun u => (X u,Y u), map_add' := ?_, map_smul' := ?_ }
  · intro u v
    apply Prod.ext
    · funext z
      have hx : partialX (T u + T v) z = partialX (T u) z + partialX (T v) z :=
        congrFun (partialX_test_add _ _ (sT u) (sT v)) z
      have hy : partialY (S u + S v) z = partialY (S u) z + partialY (S v) z :=
        congrFun (partialY_test_add _ _ (sS u) (sS v)) z
      change X (u + v) z = X u z + X v z
      dsimp only [X]
      rw [map_add, map_add, hx, hy, Pi.add_apply]
      ring
    · funext z
      have he : (fun w => E w * (u + v).val w) = fun w => E w * u.val w + E w * v.val w := by
        funext w
        exact mul_add _ _ _
      change Y (u + v) z = Y u z + Y v z
      dsimp only [Y]
      rw [he, partialY_test_add _ _ (se.mul u.property.1) (se.mul v.property.1)]
      change (_ + _) / 2 - d.b z.2 * (u.val z + v.val z) = _
      ring
  · intro r u
    apply Prod.ext
    · funext z
      have hx : partialX (r • T u) z = r * partialX (T u) z :=
        congrFun (partialX_test_const_mul r _ (sT u)) z
      have hy : partialY (r • S u) z = r * partialY (S u) z :=
        congrFun (partialY_test_const_mul r _ (sS u)) z
      change X (r • u) z = r * X u z
      dsimp only [X]
      rw [map_smul, map_smul, hx, hy]
      change (_ + r * T u z) / 2 + _ = _
      ring
    · funext z
      have he : (fun w => E w * (r • u).val w) = fun w => r * (E w * u.val w) := by
        funext w
        exact mul_left_comm _ _ _
      change Y (r • u) z = r * Y u z
      dsimp only [Y]
      rw [he, partialY_test_const_mul _ _ (se.mul u.property.1)]
      change _ / 2 - d.b z.2 * (r * u.val z) = _
      ring

private theorem smoothTangentCurrentsRaw_apply (d : TorusLSVData) (u : smoothPeriodicFunctions 1 1) :
    smoothTangentCurrentsRaw d u = (tangentPriceCurrent d u.val,tangentFactorCurrent d u.val) := rfl

private noncomputable def smoothTangentCurrentsLp (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) :
    smoothPeriodicFunctions 1 1 →ₗ[ℝ] (PeriodicRectangleL2 1 1 × PeriodicRectangleL2 1 1) := by
  let J := smoothTangentCurrentsRaw d
  have reg (u : smoothPeriodicFunctions 1 1) :=
    tangent_torus_current_regularity d u.val u.property.1 (by rw [hx,hy]; exact u.property.2)
  have cx (u : smoothPeriodicFunctions 1 1) : Continuous (J u).1 := (reg u).2.2.1.1.continuous
  have cy (u : smoothPeriodicFunctions 1 1) : Continuous (J u).2 := (reg u).2.2.2.1.continuous
  let F (u : smoothPeriodicFunctions 1 1) :=
    ((continuous_memLp_periodicRectangle 1 1 (cx u)).toLp (J u).1,
      (continuous_memLp_periodicRectangle 1 1 (cy u)).toLp (J u).2)
  have congLp {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (h : a = b) :
      (continuous_memLp_periodicRectangle 1 1 ha).toLp a =
        (continuous_memLp_periodicRectangle 1 1 hb).toLp b := by subst b; rfl
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    apply Prod.ext
    · exact (congLp (cx (u + v)) ((cx u).add (cx v)) (congrArg Prod.fst (map_add J u v))).trans
        (MemLp.toLp_add (continuous_memLp_periodicRectangle 1 1 (cx u)) (continuous_memLp_periodicRectangle 1 1 (cx v)))
    · exact (congLp (cy (u + v)) ((cy u).add (cy v)) (congrArg Prod.snd (map_add J u v))).trans
        (MemLp.toLp_add (continuous_memLp_periodicRectangle 1 1 (cy u)) (continuous_memLp_periodicRectangle 1 1 (cy v)))
  · intro r u
    apply Prod.ext
    · exact (congLp (cx (r • u)) (continuous_const.mul (cx u)) (congrArg Prod.fst (map_smul J r u))).trans
        (MemLp.toLp_const_smul r (continuous_memLp_periodicRectangle 1 1 (cx u)))
    · exact (congLp (cy (r • u)) (continuous_const.mul (cy u)) (congrArg Prod.snd (map_smul J r u))).trans
        (MemLp.toLp_const_smul r (continuous_memLp_periodicRectangle 1 1 (cy u)))

set_option maxHeartbeats 1500000 in
/-- The two physical tangent currents extend to a bounded linear map on
the energy domain. The bound is uniform whenever the nine coefficient
bounds are uniform. The extension agrees with the original smooth currents. -/
theorem exists_tangent_currents_H1 (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (B : ℝ) (hB : TangentCurrentCoefficientBound d B) :
    let E := PeriodicRectangleL2 1 1
    let ν := (cellMeasure 1).prod (cellMeasure 1)
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    ∃ F : periodicSobolevH1 1 1 →L[ℝ] E × E, ‖F‖ ≤ 3 * K ∧
      ∀ (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1),
        ((F (smoothPeriodicSobolevTest u su pu)).1 : ℝ × ℝ → ℝ) =ᵐ[ν] tangentPriceCurrent d u ∧
        ((F (smoothPeriodicSobolevTest u su pu)).2 : ℝ × ℝ → ℝ) =ᵐ[ν] tangentFactorCurrent d u := by
  intro E ν K
  let j := smoothPeriodicSobolevLinearJet 1 1
  let P := smoothTangentCurrentsLp d hx hy
  have νeq : ν = rectangleMeasure 1 1 := by
    change (cellMeasure 1).prod (cellMeasure 1) = rectangleMeasure 1 1
    rw [normalized_rectangle_measure]
    simp
  have hK : 0 ≤ K := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB.nonneg
  have op (u : smoothPeriodicFunctions 1 1) : ‖P u‖ ≤ (3 * K) * ‖j u‖ := by
    have h := tangent_torus_current_norms d hx hy u.val u.property.1 u.property.2 B hB
    obtain ⟨_,_,_,_,_,_,_,_,hPX,hPY⟩ := h
    let U := lpNorm u.val 2 (rectangleMeasure 1 1)
    let Vx := lpNorm (partialX u.val) 2 (rectangleMeasure 1 1)
    let Vy := lpNorm (partialY u.val) 2 (rectangleMeasure 1 1)
    have n_eq (u : ℝ × ℝ → ℝ) (hu : MemLp u 2 ν) :
        ‖hu.toLp u‖ = lpNorm u 2 (rectangleMeasure 1 1) := by
      rw [Lp.norm_toLp, ← νeq]
      simp [lpNorm]
    have j0 : ‖(j u).val.1‖ = U := n_eq _ (continuous_memLp_periodicRectangle 1 1 u.property.1.continuous)
    have jx : ‖(j u).val.2.1‖ = Vx :=
      n_eq _ (continuous_memLp_periodicRectangle 1 1 (smooth_partialX _ u.property.1).continuous)
    have jy : ‖(j u).val.2.2‖ = Vy :=
      n_eq _ (continuous_memLp_periodicRectangle 1 1 (smooth_partialY _ u.property.1).continuous)
    have hu : U ≤ ‖j u‖ := j0 ▸ le_max_left ‖(j u).val.1‖ ‖(j u).val.2‖
    have h₁ : Vx ≤ ‖j u‖ := jx ▸ (le_max_left ‖(j u).val.2.1‖ ‖(j u).val.2.2‖).trans (le_max_right _ _)
    have h₂ : Vy ≤ ‖j u‖ := jy ▸ (le_max_right ‖(j u).val.2.1‖ ‖(j u).val.2.2‖).trans (le_max_right _ _)
    have hG : Real.sqrt (Vx^2 + Vy^2) ≤ 2 * ‖j u‖ := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      have H₁ := pow_le_pow_left₀ (show 0 ≤ Vx from lpNorm_nonneg) h₁ 2
      have H₂ := pow_le_pow_left₀ (show 0 ≤ Vy from lpNorm_nonneg) h₂ 2
      nlinarith only [H₁,H₂,sq_nonneg ‖j u‖]
    have hUV : K * (U + Real.sqrt (Vx^2 + Vy^2)) ≤ (3*K) * ‖j u‖ := by
      calc
        _ ≤ K * (‖j u‖ + 2 * ‖j u‖) := mul_le_mul_of_nonneg_left (add_le_add hu hG) hK
        _ = _ := by ring
    have reg := tangent_torus_current_regularity d u.val u.property.1 (by rw [hx,hy]; exact u.property.2)
    have px : ‖(P u).1‖ = lpNorm (tangentPriceCurrent d u.val) 2 (rectangleMeasure 1 1) :=
      n_eq _ (continuous_memLp_periodicRectangle 1 1 reg.2.2.1.1.continuous)
    have py : ‖(P u).2‖ = lpNorm (tangentFactorCurrent d u.val) 2 (rectangleMeasure 1 1) :=
      n_eq _ (continuous_memLp_periodicRectangle 1 1 reg.2.2.2.1.continuous)
    change max ‖(P u).1‖ ‖(P u).2‖ ≤ _
    rw [px,py,max_le_iff]
    exact ⟨hPX.trans hUV,hPY.trans hUV⟩
  have dj : DenseRange j := denseRange_smoothPeriodicSobolevLinearJet 1 1
  refine ⟨P.extendOfNorm j, LinearMap.opNorm_extendOfNorm_le dj (mul_nonneg (by norm_num) hK) op, ?_⟩
  intro u su pu
  let w : smoothPeriodicFunctions 1 1 := ⟨u,su,pu⟩
  change ((P.extendOfNorm j (j w)).1 : ℝ × ℝ → ℝ) =ᵐ[ν] tangentPriceCurrent d u ∧
    ((P.extendOfNorm j (j w)).2 : ℝ × ℝ → ℝ) =ᵐ[ν] tangentFactorCurrent d u
  rw [LinearMap.extendOfNorm_eq dj ⟨_,op⟩]
  have reg := tangent_torus_current_regularity d u su (by rwa [hx,hy])
  exact ⟨MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 reg.2.2.1.1.continuous),
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 reg.2.2.2.1.continuous)⟩

/-- The negative distributional divergence of two periodic L² currents,
paired with the two derivatives of a periodic H¹ test. -/
noncomputable def periodicCurrentsNegativeDivergence (Lx Ly : ℝ) :
    (PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly) →L[ℝ] periodicSobolevHminusOne Lx Ly :=
  let E := PeriodicRectangleL2 Lx Ly
  let H := periodicSobolevH1 Lx Ly
  let tail := (ContinuousLinearMap.snd ℝ E (E × E)).comp H.subtypeL
  let x := (ContinuousLinearMap.fst ℝ E E).comp tail
  let y := (ContinuousLinearMap.snd ℝ E E).comp tail
  let P (a : H →L[ℝ] E) := ((ContinuousLinearMap.compL ℝ H E ℝ).flip a).comp (innerSL ℝ)
  (P x).comp (ContinuousLinearMap.fst ℝ E E) + (P y).comp (ContinuousLinearMap.snd ℝ E E)

/-- The value of the negative divergence on a test is the real flux pairing. -/
theorem periodicCurrentsNegativeDivergence_apply {Lx Ly : ℝ}
    (J K : PeriodicRectangleL2 Lx Ly) (v : periodicSobolevH1 Lx Ly) :
    periodicCurrentsNegativeDivergence Lx Ly (J,K) v =
      ⟪J,v.val.2.1⟫_ℝ + ⟪K,v.val.2.2⟫_ℝ := rfl

private theorem inner_eq_integral_of_ae {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {Z W : Lp ℝ 2 ν} {z w : S → ℝ} (hz : Z =ᵐ[ν] z) (hw : W =ᵐ[ν] w) :
    ⟪Z,W⟫_ℝ = ∫ s, w s * z s ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz,hw] with s hzs hws
  change ⟪Z s,W s⟫_ℝ = _
  rw [hzs,hws,Real.inner_apply,mul_comm]

/-- A bounded current agreeing with the physical currents on the smooth
core gives the physical tangent generator after taking negative divergence. -/
theorem tangent_spatial_operator_core (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (F : periodicSobolevH1 1 1 →L[ℝ] PeriodicRectangleL2 1 1 × PeriodicRectangleL2 1 1)
    (he : ∀ (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1),
      ((F (smoothPeriodicSobolevTest u su pu)).1 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)]
        tangentPriceCurrent d u ∧
      ((F (smoothPeriodicSobolevTest u su pu)).2 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)]
        tangentFactorCurrent d u)
    (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    ((periodicCurrentsNegativeDivergence 1 1).comp F)
      (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent d u) z + partialY (tangentFactorCurrent d u) z)
        ∂rectangleMeasure 1 1) := by
  let ν := (cellMeasure 1).prod (cellMeasure 1)
  have νeq : ν = rectangleMeasure 1 1 := by
    change (cellMeasure 1).prod (cellMeasure 1) = rectangleMeasure 1 1
    rw [normalized_rectangle_measure]
    simp
  let X := tangentPriceCurrent d u
  let Y := tangentFactorCurrent d u
  let uv := F (smoothPeriodicSobolevTest u su pu)
  let ψ := smoothPeriodicSobolevTest v sv pv
  have eqx : (ψ.val.2.1 : ℝ × ℝ → ℝ) =ᵐ[ν] partialX v :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialX v sv).continuous)
  have eqy : (ψ.val.2.2 : ℝ × ℝ → ℝ) =ᵐ[ν] partialY v :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialY v sv).continuous)
  have ex : ⟪uv.1,ψ.val.2.1⟫_ℝ = ∫ z, partialX v z * X z ∂ν :=
    inner_eq_integral_of_ae (he u su pu).1 eqx
  have ey : ⟪uv.2,ψ.val.2.2⟫_ℝ = ∫ z, partialY v z * Y z ∂ν :=
    inner_eq_integral_of_ae (he u su pu).2 eqy
  change periodicCurrentsNegativeDivergence 1 1 (uv.1,uv.2) ψ = _
  rw [periodicCurrentsNegativeDivergence_apply,ex,ey,νeq]
  obtain ⟨_,_,⟨sX,pX⟩,sY,pY⟩ := tangent_torus_current_regularity d u su (by rwa [hx,hy])
  have px : PeriodicXY X 1 1 := (congrArg₂ (PeriodicXY X) hx hy).mp pX
  have py : PeriodicXY Y 1 1 := (congrArg₂ (PeriodicXY Y) hx hy).mp pY
  have ibp := tangent_divergence_pairing 1 1 zero_lt_one zero_lt_one v X Y sv sX sY pv px py
  rw [ibp]
  ring

set_option maxHeartbeats 1500000 in
/-- The negative calibrated tangent generator extends boundedly from the
smooth unit-periodic perturbations to H¹ → H⁻¹. Its action on smooth
functions is the original physical spatial generator. -/
theorem exists_tangent_spatial_operator_H1 (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (B : ℝ) (hB : TangentCurrentCoefficientBound d B) :
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    ∃ A : periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1,
      ‖A‖ ≤ ‖periodicCurrentsNegativeDivergence 1 1‖ * (3 * K) ∧
      ∀ (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
        (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1),
        A (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
          -(∫ z, v z * (partialX (tangentPriceCurrent d u) z + partialY (tangentFactorCurrent d u) z)
            ∂rectangleMeasure 1 1) := by
  intro K
  obtain ⟨F,hF,he⟩ := exists_tangent_currents_H1 d hx hy B hB
  let D := periodicCurrentsNegativeDivergence 1 1
  let A := D.comp F
  have hA : ‖A‖ ≤ ‖D‖ * (3 * K) :=
    (ContinuousLinearMap.opNorm_comp_le D F).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  exact ⟨A,hA,tangent_spatial_operator_core d hx hy F he⟩

end DufetelleMath.MathematicalFinance
