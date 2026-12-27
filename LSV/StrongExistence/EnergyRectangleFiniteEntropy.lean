/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyRectangleModalEvolution
import LSV.StrongExistence.EnergyEntropySpatialTest

/-! The exact logarithmic identity for the finite Fourier truncations
of the periodic weak energy equation. -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

noncomputable section

namespace LSV.CommonMarginal

/-- The real smooth spatial representative of a Fourier projection. -/
def realRectangleProjection {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (u : RectangleState Lx Ly) (z : ℝ × ℝ) : ℝ :=
  (rectanglePolynomial Lx Ly s (fun n => ⟪rectangleFourierBasis hx hy n,u⟫_ℂ) z).re

theorem realRectangleProjection_weak_gradients {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (s : Finset (Fin 2 → ℤ)) (u U X Y : ℝ → RectangleState Lx Ly)
    (he : U=ᵐ[activeTimeMeasure T] u)
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t)) :
    ∀ᵐ t ∂activeTimeMeasure T, ∀ z,
      partialX (realRectangleProjection hx hy s (U t)) z=realRectangleProjection hx hy s (X t) z ∧
      partialY (realRectangleProjection hx hy s (U t)) z=realRectangleProjection hx hy s (Y t) z := by
  let b := rectangleFourierBasis hx hy
  let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
  let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
  have coeff (n : Fin 2 → ℤ) (f : RectangleState Lx Ly) :
      ⟪b n,f⟫_ℂ = testPair (character Lx Ly n) f := rectangle_fourier_coefficient hx hy n f
  have ha (n : Fin 2 → ℤ) : ∀ᵐ t ∂activeTimeMeasure T,
      ⟪b n,X t⟫_ℂ=(l n:ℂ)*Complex.I*⟪b n,U t⟫_ℂ ∧
      ⟪b n,Y t⟫_ℂ=(m n:ℂ)*Complex.I*⟪b n,U t⟫_ℂ := by
    filter_upwards [hgrad _ (character_test hx hy n),he] with t ht hu
    simp only [coeff,hu]
    rw [ht.1,ht.2,(character_pair_derivatives n (u t)).1,(character_pair_derivatives n (u t)).2]
    simp only [neg_mul,neg_neg,l,m,and_self]
  filter_upwards [ae_all_iff.2 ha] with t ht z
  have h := rectanglePolynomial_real_derivatives hx hy s (fun n => ⟪b n,U t⟫_ℂ) z
  have hX : (fun n => ⟪b n,X t⟫_ℂ)=(fun n => (l n:ℂ)*Complex.I*⟪b n,U t⟫_ℂ) :=
    funext (fun n => (ht n).1)
  have hY : (fun n => ⟪b n,Y t⟫_ℂ)=(fun n => (m n:ℂ)*Complex.I*⟪b n,U t⟫_ℂ) :=
    funext (fun n => (ht n).2)
  change _=(rectanglePolynomial Lx Ly s (fun n => ⟪b n,X t⟫_ℂ) z).re ∧
    _=(rectanglePolynomial Lx Ly s (fun n => ⟪b n,Y t⟫_ℂ) z).re
  rw [hX,hY]
  exact h

/-- The finite projections satisfy the regularized entropy identity
with both currents and both weak gradients projected on the same modes. -/
theorem rectangle_finite_entropy_balance {T Lx Ly ε : ℝ} (hT : 0 < T)
    (hx : 0 < Lx) (hy : 0 < Ly) (hε : 0 < ε)
    (u U X Y J K : ℝ → RectangleState Lx Ly)
    (u₀ : RectangleState Lx Ly) (hU : ContinuousOn U (Icc 0 T)) (he : U=ᵐ[activeTimeMeasure T] u)
    (hJ : MemLp J 2 (activeTimeMeasure T)) (hK : MemLp K 2 (activeTimeMeasure T))
    (hgrad : ∀ φ, IsPeriodicTest Lx Ly φ → ∀ᵐ t ∂activeTimeMeasure T,
      testPair φ (X t) = -testPair (priceTestDerivative φ) (u t) ∧
      testPair φ (Y t) = -testPair (factorTestDerivative φ) (u t))
    (heq : HasTraceDivergence T u J K u₀) (s : Finset (Fin 2 → ℤ))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let ν := (cellMeasure Lx).prod (cellMeasure Ly)
    let R := realRectangleProjection hx hy s
    (∫ z, energyEntropyBeta ε (R (U t) z) ∂ν)-(∫ z, energyEntropyBeta ε (R (U 0) z) ∂ν) =
      -(∫ r in 0..t, ∫ z,
        energyEntropyCurvature ε (R (U r) z)*(R (X r) z*R (J r) z+R (Y r) z*R (K r) z)/2 ∂ν) := by
  intro ν R
  let b := rectangleFourierBasis hx hy
  let A := Complex.reCLM.compLpL 2 ν
  let P := fun t => A (hilbertPartialSum b s (U t))
  let l := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 0:ℝ)/Lx
  let m := fun n : Fin 2 → ℤ => (2*Real.pi)*(n 1:ℝ)/Ly
  let d := fun n t => ((l n:ℂ)*Complex.I*⟪b n,J t⟫_ℂ + (m n:ℂ)*Complex.I*⟪b n,K t⟫_ℂ)/2
  let V := fun t => A (∑ n ∈ s, d n t • b n)
  haveI (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure,Measure.smul_apply]; finiteness⟩
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  obtain ⟨ac,hV⟩ := rectangle_real_projection_evolution hT hx hy u U J K u₀ hU he hJ hK heq s
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have hsub' : volume.restrict (uIoc 0 t) ≤ activeTimeMeasure T := by
    rw [uIoc_of_le ht.1]
    exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
  have ec (r : ℝ) : (P r : ℝ × ℝ → ℝ) =ᵐ[ν] R (U r) :=
    rectangle_real_projection_represents_polynomial hx hy s (U r)
  have eV (r : ℝ) : (V r : ℝ × ℝ → ℝ) =ᵐ[ν]
      fun z => (partialX (R (J r)) z+partialY (R (K r)) z)/2 := by
    refine (rectangle_real_modes_represent_polynomial hx hy s (d · r)).trans (ae_of_all _ (fun z => ?_))
    have hj := (rectanglePolynomial_real_derivatives hx hy s (fun n => ⟪b n,J r⟫_ℂ) z).1
    have hk := (rectanglePolynomial_real_derivatives hx hy s (fun n => ⟪b n,K r⟫_ℂ) z).2
    change partialX (R (J r)) z=_ at hj
    change partialY (R (K r)) z=_ at hk
    change (rectanglePolynomial Lx Ly s (fun n => d n r) z).re =
      (partialX (R (J r)) z+partialY (R (K r)) z)/2
    rw [hj,hk]
    have H :
        rectanglePolynomial Lx Ly s (fun n => d n r) z =
        (rectanglePolynomial Lx Ly s (fun n => (l n:ℂ)*Complex.I*⟪b n,J r⟫_ℂ) z+
          rectanglePolynomial Lx Ly s (fun n => (m n:ℂ)*Complex.I*⟪b n,K r⟫_ℂ) z)/2 := by
      unfold rectanglePolynomial
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun n _ => by dsimp [d]; ring)
    rw [H,Complex.div_ofNat_re,Complex.add_re]
  have chain := energyEntropyBeta_interval_chain hε P V (ac.mono hsub) (ae_mono hsub' hV)
  have eβ (r : ℝ) : (∫ z, energyEntropyBeta ε (P r z) ∂ν)=∫ z, energyEntropyBeta ε (R (U r) z) ∂ν :=
    integral_congr_ae ((ec r).mono (fun z hz => congrArg (energyEntropyBeta ε) hz))
  rw [← eβ t,← eβ 0,chain,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_mono hsub' (realRectangleProjection_weak_gradients hx hy s u U X Y he hgrad)] with r hr
  have HP (f : RectangleState Lx Ly) := rectanglePolynomial_real_smooth_periodic hx hy s
    (fun n => ⟪b n,f⟫_ℂ)
  have pair := energyEntropy_divergence_pair_periodic hε hx.le hy.le (R (U r)) (R (J r)) (R (K r))
    ((HP (U r)).1.of_le (by simp)) ((HP (J r)).1.of_le (by simp)) ((HP (K r)).1.of_le (by simp))
    (HP (U r)).2 (HP (J r)).2 (HP (K r)).2
  have eq (z : ℝ × ℝ) :
      energyEntropyLog ε (R (U r) z)*((partialX (R (J r)) z+partialY (R (K r)) z)/2) =
      (energyEntropyLog ε (R (U r) z)*(partialX (R (J r)) z+partialY (R (K r)) z))/2 := by ring
  have e : (∫ z, energyEntropyLog ε (P r z)*V r z ∂ν)=
      (∫ z, energyEntropyLog ε (R (U r) z)*(partialX (R (J r)) z+partialY (R (K r)) z) ∂ν)/2 := by
    rw [← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ec r,eV r] with z hp hv
    rw [hp,hv,eq]
  rw [e]
  have F : ∀ z, partialX (R (U r)) z=R (X r) z := fun z => (hr z).1
  have G : ∀ z, partialY (R (U r)) z=R (Y r) z := fun z => (hr z).2
  simp_rw [F,G] at pair
  dsimp only [ν]
  rw [normalized_rectangle_measure]
  simp only [integral_smul_measure,smul_eq_mul,integral_div]
  rw [pair]
  ring

end LSV.CommonMarginal
