/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveEntropyCoercivity

/-! J with the admissible Hölder exponent and the common scalar score budget. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.periodic_J_tail (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < a.T) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      let F := d.periodicEntropyFamily a.T_pos 1 (by norm_num) (clippedInitialLaw law n)
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let k := Q.subsequence j
        ∀ᵐ t ∂volume.restrict (Ioc δ a.T),
          (F.systems k).limitEntropyJSource (F.limit k) t ≤ B := by
  intro G
  let β := (1+P.nu/P.gstar)/2
  have hg1 : 1 ≤ P.gstar := le_max_left _ _
  have hg0 : 0 < P.gstar := zero_lt_one.trans_le hg1
  have hν : P.gstar < P.nu := P.threshold
  have hrat : 1 < P.nu/P.gstar := (lt_div_iff₀ hg0).2 (by simpa using hν)
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβg : β*P.gstar < P.nu := (lt_div_iff₀ hg0).1 (by dsimp [β]; linarith)
  have hβν : β*(P.gamma+P.omega) < P.nu :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 (P.gamma+P.omega)) (by linarith : 0 ≤ β)).trans_lt hβg
  let b := β/(β-1)
  have hβb : β.HolderConjugate b := holder_exponent_pair β hβ
  have hb : 0 < b := hβb.symm.pos
  let d₀ := F.coefficients 0
  obtain ⟨Kd,hKd,hval,hder⟩ : ∃ Kd : ℝ, 0 ≤ Kd ∧
      (∀ k w, a.amin ≤ originalLocalVarianceApproximation a.T a.amin k a.a w ∧
        originalLocalVarianceApproximation a.T a.amin k a.a w ≤ a.amax) ∧
      (∀ k t x, |deriv (fun y => originalLocalVarianceApproximation a.T a.amin k a.a (t,y)) x| +
        |deriv (deriv (fun y => originalLocalVarianceApproximation a.T a.amin k a.a (t,y))) x| ≤ Kd) := by
    obtain ⟨_,_,hv,⟨D,hD,hd⟩,_⟩ := originalLocalVarianceApproximation_properties
      a.T a.amin a.amax a.K a.amin_pos a.amin_le_amax a.K_nonneg a.a a.D a.DD
      a.measurable_a a.measurable_D a.measurable_DD a.bounds a.derivative_bounds a.weak
    exact ⟨D,hD,hv,hd⟩
  obtain ⟨Cs,hCs,hscore⟩ := d₀.scalarClassicalDensity_uniform_scores a.T_pos a.K (2*b)
    a.K_nonneg (by positivity) a.D a.DD a.measurable_D a.measurable_DD
    a.derivative_bounds a.weak
  obtain ⟨C,hC,hcond⟩ := F.periodic_conditional_tail law I hDer β hβ hβν
  let C₀ := 3*(Kd^2+a.amax^2)/a.amin
  let C₁ := ((2:ℝ)^b*(1+Cs*(1+(1/δ)^b)))^(1/b)
  have hC₀ : 0 ≤ C₀ := div_nonneg (by positivity) a.amin_pos.le
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀*C^(1/β)*C₁,
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hC _)) hC₁,?_⟩
  intro n Q d F
  obtain ⟨j₀,hj⟩ := hcond n
  refine ⟨j₀,?_⟩
  intro j hj₀ k
  let g := d.classicalScalarCurve a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  let S := F.systems k
  let L := F.limit k
  let hg := d.classicalScalarCurve_profile a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)
  have hcoeff : g.a=(fun z=>originalLocalVarianceApproximation a.T a.amin k a.a
      (z.1,z.2-driftTorusRadius k)) :=
    (d.scalarWeakInput_identification a.T_pos k 1 (by norm_num) (clippedInitialLaw law n)).1
  have ha (t x : ℝ) : a.amin ≤ g.a (t,x) ∧ g.a (t,x) ≤ a.amax := by
    rw [hcoeff]
    exact hval k (t,x-driftTorusRadius k)
  have hax (t x : ℝ) : |partialY g.a (t,x)| ≤ Kd := by
    rw [← (smooth_slice_derivative_y g.a g.smooth_a t x).deriv, hcoeff]
    change |deriv (fun y => originalLocalVarianceApproximation a.T a.amin k a.a
      (t,y-driftTorusRadius k)) x| ≤ Kd
    rw [deriv_comp_sub_const (fun y => originalLocalVarianceApproximation a.T a.amin k a.a (t,y))
      (driftTorusRadius k) x]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hder k t (x-driftTorusRadius k))
  have hsub : Ioc δ a.T ⊆ Ioc 0 a.T := fun t ht => ⟨hδ.trans ht.1,ht.2⟩
  have htail := ae_restrict_of_ae_restrict_of_subset hsub (hj j hj₀)
  filter_upwards [htail,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := δ) (b := a.T))]
    with t ht htδ
  have htT := hsub htδ
  have htC : t ∈ Icc 0 g.T := ⟨htT.1.le,htT.2⟩
  dsimp only at ht
  let I := Icc 0 g.initial.Lx
  let K := fun x => S.limitEntropyKField L (t,x)
  let σ := fun x => g.qx (t,x)/g.q (t,x)
  have hs : (∫ x in I,g.q (t,x)*|σ x|^(2*b)) ≤ Cs*(1+(1/t)^b) := by
    have hh := hscore k 1 (by norm_num) (clippedInitialLaw law n) t htT
    have hpow : 2*b/2=b := by ring
    rw [hpow] at hh
    exact hh
  have hM : (∫ x in I,g.q (t,x)*|σ x|^(2*b)) ≤ Cs*(1+(1/δ)^b) := by
    have hle : (1/t)^b ≤ (1/δ)^b := Real.rpow_le_rpow
      (one_div_nonneg.mpr htT.1.le) (one_div_le_one_div_of_le hδ htδ.1.le) hb.le
    exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hCs.le)
  have hK0 : ∀ᵐ x ∂volume.restrict I, 0 ≤ K x := ht.2.2.2.2.1
  have hjb := positive_periodic_J_holder_bound S hg L t htC a.amin a.amax Kd β b a.amin_pos
    hβb (ha t) (hax t) hK0 ht.2.2.2.2.2.2.1
  have hK : 0 ≤ ∫ x in I,g.q (t,x)*(K x)^β := integral_nonneg_of_ae
    (hK0.mono (fun x hx => mul_nonneg (g.positive_q t htC x).le (Real.rpow_nonneg hx _)))
  have hs0 : 0 ≤ ∫ x in I,g.q (t,x)*|σ x|^(2*b) := integral_nonneg
    (fun x => mul_nonneg (g.positive_q t htC x).le (Real.rpow_nonneg (abs_nonneg _) _))
  have hbK := Real.rpow_le_rpow hK ht.2.2.2.2.2.2.2.2 (one_div_nonneg.mpr hβb.pos.le)
  have hbS := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b)
    (add_nonneg zero_le_one hs0))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b))
    (one_div_nonneg.mpr hb.le)
  exact hjb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbK hC₀) hbS
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (show 0 ≤ (2 : ℝ) by norm_num) b) (add_nonneg zero_le_one hs0)) _)
    (mul_nonneg hC₀ (Real.rpow_nonneg hC _)))



end
end LSV.PositiveFactor.Scaffold
