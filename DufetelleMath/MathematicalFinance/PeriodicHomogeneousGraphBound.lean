/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHomogeneousInverseBound

/-! Explicit conversion to the maximum-jet graph norms. -/

open MeasureTheory Set intervalIntegral LSV LSV.CommonMarginal
open scoped ENNReal InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

private theorem derivativeWeight_le {s : ℕ} (a : PeriodicDerivativeIndex s) (i : Fin 2 → ℤ) :
    ‖rectangleDerivativeMultiplier 1 (i 0)‖ ^ (2 * a.val.1.val) *
      ‖rectangleDerivativeMultiplier 1 (i 1)‖ ^ (2 * a.val.2.val) ≤ periodicUnitFourierWeight i ^ s := by
  let x := ‖rectangleDerivativeMultiplier 1 (i 0)‖ ^ 2
  let y := ‖rectangleDerivativeMultiplier 1 (i 1)‖ ^ 2
  let w := periodicUnitFourierWeight i
  have hw : 1 ≤ w := by
    change 1 ≤ (1 : ℝ) + x + y
    have nx : 0 ≤ x := sq_nonneg _
    have ny : 0 ≤ y := sq_nonneg _
    linarith
  have hx : x ≤ w := by change x ≤ 1 + x + y; dsimp only [y]; nlinarith only [sq_nonneg ‖rectangleDerivativeMultiplier 1 (i 1)‖]
  have hy : y ≤ w := by change y ≤ 1 + x + y; dsimp only [x]; nlinarith only [sq_nonneg ‖rectangleDerivativeMultiplier 1 (i 0)‖]
  rw [pow_mul, pow_mul]
  change x ^ a.val.1.val * y ^ a.val.2.val ≤ w ^ s
  calc
    _ ≤ w ^ a.val.1.val * w ^ a.val.2.val := by
      apply mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hx _) (pow_le_pow_left₀ (sq_nonneg _) hy _)
      · exact pow_nonneg (sq_nonneg _) _
      · exact pow_nonneg (zero_le_one.trans hw) _
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hw a.prop

set_option maxHeartbeats 1300000 in
/-- The order-`s` Fourier budget dominates each integrated derivative coordinate. -/
theorem periodicHigherIntegratedDerivativeSq_le_spectralSquare {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (a : PeriodicDerivativeIndex s) (u : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))) :
    (∫ t in 0..T, ‖(u t).val a‖ ^ 2) ≤ (periodicUnitIntegratedFourierSquare T s u).toReal := by
  let I (i : Fin 2 → ℤ) := ∫ t in 0..T, ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (u t)‖ ^ 2
  let M (i : Fin 2 → ℤ) := ‖rectangleDerivativeMultiplier 1 (i 0)‖ ^ (2 * a.val.1.val) *
    ‖rectangleDerivativeMultiplier 1 (i 1)‖ ^ (2 * a.val.2.val)
  let S := periodicUnitIntegratedFourierSquare T s u
  have hS : S ≠ ⊤ := ne_of_lt ((periodicUnitHigherIntegratedSpectralSource_le hT s u).trans_lt ENNReal.ofReal_lt_top)
  have hm : ENNReal.ofReal (∫ t in 0..T, ‖(u t).val a‖ ^ 2) ≤ S := calc
    _ = ∑' i, ENNReal.ofReal (M i * I i) := (periodicHigherIntegratedDerivative_parseval zero_lt_one zero_lt_one hT s a u).symm
    _ ≤ S := ENNReal.tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (derivativeWeight_le a i) (intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _)))
  exact (ENNReal.ofReal_le_iff_le_toReal hS).mp hm

private theorem sq_norm_periodicHigher_le_sum {s : ℕ} (u : periodicSobolevHn 1 1 s) :
    ‖u‖ ^ 2 ≤ ∑ a : PeriodicDerivativeIndex s, ‖u.val a‖ ^ 2 := by
  let E := ∑ a : PeriodicDerivativeIndex s, ‖u.val a‖ ^ 2
  have En : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg u) En).mp
  change ‖u.val‖ ≤ Real.sqrt E
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg E)).mpr
  intro a
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun b : PeriodicDerivativeIndex s => ‖u.val b‖ ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a))

set_option maxHeartbeats 1500000 in
/-- The order-`s` Bochner graph norm is controlled by its Fourier Sobolev norm
with an explicit factor given by the number of derivative coordinates. -/
theorem periodicHigherBochnerNormSq_le_spectralSquare {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (u : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))) :
    ‖u‖ ^ 2 ≤ (Fintype.card (PeriodicDerivativeIndex s) : ℝ) * (periodicUnitIntegratedFourierSquare T s u).toReal := by
  let μ := volume.restrict (Ioc 0 T)
  let f (a : PeriodicDerivativeIndex s) (t : ℝ) := ‖(u t).val a‖ ^ 2
  have ig (a : PeriodicDerivativeIndex s) : Integrable (f a) μ := by
    let P := (ContinuousLinearMap.proj a).comp (periodicSobolevHn 1 1 s).subtypeL
    exact (P.comp_memLp' (Lp.memLp u)).integrable_norm_pow (by norm_num)
  rw [← Analysis.integral_sq_norm_lp u]
  calc
    _ ≤ ∫ t, ∑ a, f a t ∂μ := MeasureTheory.integral_mono_ae
      ((Lp.memLp u).integrable_norm_pow (by norm_num))
      (integrable_finsetSum _ (fun a _ => ig a))
      (ae_of_all _ fun t => sq_norm_periodicHigher_le_sum (u t))
    _ = ∑ a, ∫ t, f a t ∂μ := integral_finsetSum _ (fun a _ => ig a)
    _ ≤ ∑ _ : PeriodicDerivativeIndex s, (periodicUnitIntegratedFourierSquare T s u).toReal := by
      apply Finset.sum_le_sum
      intro a _
      exact (integral_of_le hT).symm.trans_le (periodicHigherIntegratedDerivativeSq_le_spectralSquare hT s a u)
    _ = _ := by simp

private theorem integral_of_timeConstant {E : Type*} [NormedAddCommGroup E] (x : E) (f : E → ℝ) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let F : Lp E 2 μ := Lp.const 2 μ x
    (∫ t in (0 : ℝ)..1, f (F t)) = f x := by
  intro μ F
  calc
    _ = ∫ t in (0 : ℝ)..1, f x := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le zero_le_one]
      exact (Lp.coeFn_const (p := 2) (μ := μ) (c := x)).mono fun _ ht => congrArg f ht
    _ = _ := by simp

private theorem integratedSpectrum_constant_eq (s : ℕ) (u : periodicSobolevHn 1 1 s) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let F : Lp (periodicSobolevHn 1 1 s) 2 μ := Lp.const 2 μ u
    periodicUnitIntegratedFourierSquare 1 s F = periodicUnitFourierSquare s u := by
  intro μ F
  unfold periodicUnitIntegratedFourierSquare periodicUnitFourierSquare
  apply tsum_congr
  intro i
  rw [show (∫ t in (0 : ℝ)..1, ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i (F t)‖ ^ 2) =
    ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i u‖ ^ 2 from
    integral_of_timeConstant u (fun w => ‖periodicHigherFourierCoefficient zero_lt_one zero_lt_one s i w‖ ^ 2)]

set_option maxHeartbeats 1300000 in
/-- The order-`s` Fourier Sobolev norm controls the maximum derivative norm. -/
theorem periodicHigherSpatialNormSq_le_spectralSquare (s : ℕ) (u : periodicSobolevHn 1 1 s) :
    ‖u‖ ^ 2 ≤ (periodicUnitFourierSquare s u).toReal := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : Lp (periodicSobolevHn 1 1 s) 2 μ := Lp.const 2 μ u
  have spectral_eq : periodicUnitIntegratedFourierSquare 1 s F = periodicUnitFourierSquare s u :=
    integratedSpectrum_constant_eq s u
  have component (a : PeriodicDerivativeIndex s) : ‖u.val a‖ ^ 2 ≤ (periodicUnitFourierSquare s u).toReal := by
    have B := periodicHigherIntegratedDerivativeSq_le_spectralSquare zero_le_one s a F
    rw [spectral_eq] at B
    exact (integral_of_timeConstant u (fun w => ‖w.val a‖ ^ 2)).symm.trans_le B
  apply (Real.le_sqrt (norm_nonneg u) ENNReal.toReal_nonneg).mp
  change ‖u.val‖ ≤ _
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a => Real.le_sqrt_of_sq_le (component a)

/-- The order-`s` spectrum of a single Sobolev jet is finite. -/
theorem periodicHigherSpatialSpectralSquare_le {s : ℕ} (u : periodicSobolevHn 1 1 s) :
    periodicUnitFourierSquare s u ≤ ENNReal.ofReal ((3 : ℝ) ^ (s + 1) * ‖u‖ ^ 2) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : Lp (periodicSobolevHn 1 1 s) 2 μ := Lp.const 2 μ u
  have spectral_eq : periodicUnitIntegratedFourierSquare 1 s F = periodicUnitFourierSquare s u :=
    integratedSpectrum_constant_eq s u
  have norm_eq : ‖F‖ ^ 2 = ‖u‖ ^ 2 := calc
    _ = ∫ t, ‖F t‖ ^ 2 ∂μ := (Analysis.integral_sq_norm_lp F).symm
    _ = ∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2 := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = _ := integral_of_timeConstant u (fun v => ‖v‖ ^ 2)
  rw [← spectral_eq, ← norm_eq]
  exact periodicUnitHigherIntegratedSpectralSource_le zero_le_one s F

private theorem sqrt_spectralSquare_le_norm {x : ℝ≥0∞} {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (h : x ≤ ENNReal.ofReal (A * v ^ 2)) : Real.sqrt x.toReal ≤ Real.sqrt A * v := by
  have hb : x.toReal ≤ A * v ^ 2 := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hA (sq_nonneg v))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  exact (Real.sqrt_le_sqrt hb).trans_eq (by rw [Real.sqrt_mul hA, Real.sqrt_sq hv])

private theorem sqrt_derivativeIndex_card_le (s : ℕ) :
    Real.sqrt (Fintype.card (PeriodicDerivativeIndex s) : ℝ) ≤ (s : ℝ) + 1 := by
  have hc : Fintype.card (PeriodicDerivativeIndex s) ≤ (s + 1) * (s + 1) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun a : PeriodicDerivativeIndex s => a.val) Subtype.val_injective)
  have h : (Fintype.card (PeriodicDerivativeIndex s) : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show Fintype.card (PeriodicDerivativeIndex s) ≤ (s + 1) ^ 2 by simpa only [pow_two] using hc)
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

/-- Explicit homogeneous coefficient for the parabolic graph sum norm,
with the continuous intermediate trace and its Bochner value in the factor `KZ`. -/
def periodicHomogeneousGraphBound (T : ℝ) (s : ℕ) (KZ : ℝ) : ℝ :=
  let ω := 2 * Real.pi
  let C := max T (2 + 2 / ω ^ 2)
  ((s : ℝ) + 3) * Real.sqrt ((3 : ℝ) ^ (s + 1)) *
    (KZ * (C + Real.sqrt C) + Real.sqrt (1 + ω⁻¹ ^ 2))

set_option maxHeartbeats 2600000 in
/-- The homogeneous graph and trace estimate in the original maximum-jet
Sobolev norms, using only the source norm of the public operator. -/
theorem periodicHigherHomogeneousDiffusion_graph_sum_norm_bound {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (g : periodicHigherEnergyGraph 1 1 T s) {KZ : ℝ} (hKZ : 0 ≤ KZ) :
    let L := periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2)
    KZ * (‖g.val.1‖ + ‖periodicHigherContinuousTrace hT s g‖) + ‖g.val.2‖ ≤
      periodicHomogeneousGraphBound T s KZ * ‖L g‖ := by
  intro L
  let F := L g
  let B := periodicHigherContinuousTrace hT s g
  let k := (s : ℝ) + 3
  let a := (3 : ℝ) ^ (s + 1)
  let ω := 2 * Real.pi
  let C := max T (2 + 2 / ω ^ 2)
  let V := Real.sqrt (periodicUnitIntegratedFourierSquare T (s + 2) g.val.1).toReal
  let q (t : ↥(Icc 0 T)) := Real.sqrt (periodicUnitFourierSquare (s + 1) (B t)).toReal
  let Z := sSup (Set.range q)
  let D := Real.sqrt (periodicUnitIntegratedFourierSquare T s g.val.2).toReal
  let Y := Real.sqrt (periodicUnitIntegratedFourierSquare T s F).toReal
  let Q := KZ * (C + Real.sqrt C) + Real.sqrt (1 + ω⁻¹ ^ 2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hY : Y ≤ Real.sqrt a * ‖F‖ :=
    sqrt_spectralSquare_le_norm (by dsimp [a]; positivity) (norm_nonneg _) (periodicUnitHigherIntegratedSpectralSource_le hT s F)
  have hq (t) : ‖B t‖ ≤ q t := Real.le_sqrt_of_sq_le (periodicHigherSpatialNormSq_le_spectralSquare (s + 1) (B t))
  have hBdd : BddAbove (Set.range q) := by
    refine ⟨Real.sqrt ((3 : ℝ) ^ (s + 2)) * ‖B‖, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (sqrt_spectralSquare_le_norm (by positivity) (norm_nonneg _) (periodicHigherSpatialSpectralSquare_le (B t))).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm B t) (Real.sqrt_nonneg _))
  have htrace : ‖B‖ ≤ Z := by
    let t₀ : ↥(Icc 0 T) := ⟨0,left_mem_Icc.mpr hT⟩
    have hZ : 0 ≤ Z := (Real.sqrt_nonneg _).trans (le_csSup hBdd (Set.mem_range_self t₀))
    apply (ContinuousMap.norm_le B hZ).mpr
    exact fun t => (hq t).trans (le_csSup hBdd (Set.mem_range_self t))
  have hV : ‖g.val.1‖ ≤ k * V := calc
    _ ≤ Real.sqrt ((Fintype.card (PeriodicDerivativeIndex (s + 2)) : ℝ) *
        (periodicUnitIntegratedFourierSquare T (s + 2) g.val.1).toReal) :=
      Real.le_sqrt_of_sq_le (periodicHigherBochnerNormSq_le_spectralSquare hT (s + 2) g.val.1)
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (sqrt_derivativeIndex_card_le (s + 2)).trans_eq (by dsimp [k]; push_cast; ring)
  have hD : ‖g.val.2‖ ≤ k * D := calc
    _ ≤ Real.sqrt ((Fintype.card (PeriodicDerivativeIndex s) : ℝ) *
        (periodicUnitIntegratedFourierSquare T s g.val.2).toReal) :=
      Real.le_sqrt_of_sq_le (periodicHigherBochnerNormSq_le_spectralSquare hT s g.val.2)
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (sqrt_derivativeIndex_card_le s).trans (by dsimp [k]; linarith)
  have hkTrace : ‖B‖ ≤ k * Z := htrace.trans (le_mul_of_one_le_left ((norm_nonneg B).trans htrace) (by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) s]))
  have hspec : KZ * (V + Z) + D ≤ Q * Y := periodicHigherHomogeneousDiffusion_spectral_sum_norm_bound hT s g hKZ
  have hQ : 0 ≤ Q := by dsimp [Q,C]; positivity
  calc
    _ ≤ KZ * (k * V + k * Z) + k * D := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hV hkTrace) hKZ) hD
    _ = k * (KZ * (V + Z) + D) := by ring
    _ ≤ k * (Q * Y) := mul_le_mul_of_nonneg_left hspec hk
    _ ≤ k * (Q * (Real.sqrt a * ‖F‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hQ) hk
    _ = _ := by
      change k * (Q * (Real.sqrt a * ‖F‖)) = (k * Real.sqrt a * Q) * ‖F‖
      ring

private theorem inverse_bound_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (hs : Function.Surjective L)
    (hb : ∀ g, ‖g‖ ≤ c * ‖L g‖) : L.IsInvertible ∧ ‖L.inverse‖ ≤ c := by
  have hi : Function.Injective L := by
    intro u v huv
    have H := hb (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  have hL : L.IsInvertible := Analysis.isInvertible_of_bijective L ⟨hi,hs⟩
  exact ⟨hL, L.inverse.opNorm_le_bound hc fun f => by
    simpa only [hL.self_apply_inverse] using hb (L.inverse f)⟩

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The homogeneous higher time operator is invertible on the public
Bochner graph, with an explicit operator-norm bound for its inverse. -/
theorem periodicHigherHomogeneousDiffusion_inverse_opNorm_bound {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    let L := periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2)
    L.IsInvertible ∧ ‖L.inverse‖ ≤ periodicHomogeneousGraphBound T s 1 := by
  intro L
  let _ : CompleteSpace (periodicHigherEnergyGraph 1 1 T s) := completeSpace_periodicHigherEnergyGraph 1 1 T s
  let _ : CompleteSpace (periodicSobolevHn 1 1 s) := completeSpace_periodicSobolevHn 1 1 s
  let c := periodicHomogeneousGraphBound T s 1
  have hc : 0 ≤ c := by dsimp [c,periodicHomogeneousGraphBound]; positivity
  have bound (g : periodicHigherEnergyGraph 1 1 T s) : ‖g‖ ≤ c * ‖L g‖ := by
    have H := periodicHigherHomogeneousDiffusion_graph_sum_norm_bound hT s g (show 0 ≤ (1 : ℝ) by norm_num)
    simp only [one_mul] at H
    have nV := norm_nonneg g.val.1
    have nD := norm_nonneg g.val.2
    have nZ := norm_nonneg (periodicHigherContinuousTrace hT s g)
    have hp : ‖g‖ ≤ ‖g.val.1‖ + ‖g.val.2‖ :=
      max_le (le_add_of_nonneg_right nD) (le_add_of_nonneg_left nV)
    exact hp.trans ((add_le_add (le_add_of_nonneg_right nZ) le_rfl).trans H)
  have hs : Function.Surjective L := exists_periodicHigherDiffusionOperator_preimage
    zero_lt_one zero_lt_one hT s (1 / 2) (1 / 2) (by norm_num)
  exact @inverse_bound_of_surjective
    (periodicHigherEnergyGraph 1 1 T s)
    (Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T)))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance L c hc hs bound

/-- The inverse on arbitrary Bochner sources is bounded in the weighted
sum of the original graph and trace norms. -/
theorem periodicHigherHomogeneousDiffusion_inverse_sum_norm_bound {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (f : Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))) {KZ : ℝ} (hKZ : 0 ≤ KZ) :
    let L := periodicHigherDiffusionOperator 1 1 T s (1 / 2) (1 / 2)
    let g := L.inverse f
    KZ * (‖g.val.1‖ + ‖periodicHigherContinuousTrace hT s g‖) + ‖g.val.2‖ ≤
      periodicHomogeneousGraphBound T s KZ * ‖f‖ := by
  intro L g
  have hL : L.IsInvertible := (periodicHigherHomogeneousDiffusion_inverse_opNorm_bound hT s).1
  have hs : L g = f := hL.self_apply_inverse f
  exact (periodicHigherHomogeneousDiffusion_graph_sum_norm_bound hT s g hKZ).trans_eq
    (congrArg (fun y => periodicHomogeneousGraphBound T s KZ * ‖y‖) hs)

end
end DufetelleMath.MathematicalFinance
