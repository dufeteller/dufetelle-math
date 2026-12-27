/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarInterior
import LSV.Calibration.V5.Multiscale

/-!
# Uniform two-sided scalar estimates in one normalization
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


def transition (a : Field) (s t x y : ℝ) := scalarSignedParametrix a ((s,t),(x,y))

def start (a : Field) (x : ℝ) : Field := fun z => transition a 0 z.1 x z.2

structure Transitions (a : Field) (T c C : ℝ) : Prop where
  hc : 0 < c
  hC : 0 < C
  bound : ∀ s t x y, 0 ≤ s → s < t → t ≤ T →
    c / √(t-s) * exp (-C*(x-y)^2/(t-s)) ≤ transition a s t x y ∧
    transition a s t x y ≤ C / √(t-s) * exp (-c*(x-y)^2/(t-s))
  composition : ∀ s u t, 0 ≤ s → s < u → u < t → t ≤ T → ∀ x y,
    Integrable (fun z => transition a s u x z * transition a u t z y) ∧
    (∫ z, transition a s u x z * transition a u t z y) = transition a s t x y
  laws : ∀ x, ∃ Q : ℝ → ProbabilityMeasure ℝ, PriceEquation a T Q ∧
    ∀ t ∈ Ioc 0 T, SliceLaw (Q t) (fun y => start a x (t,y))


private theorem uniform_lower {r κ : ℝ} (hr : 0 < r) (hk : 0 < κ) (T δ : ℝ) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ {P : ℝ → ℝ → ℝ → ℝ → ℝ},
      ScalarKernelQuantitativeHypotheses P T δ r κ →
      ∀ s t x y, 0 ≤ s → s < t → t ≤ T →
        b/√(t-s)*exp (-D*|x-y|^2/(t-s)) ≤ P s t x y := by
  let γ := min 1 (κ*r/2)
  let d := -4*log γ/r^2
  have hp : 0 < γ := lt_min one_pos (by positivity)
  have hl := log_nonpos hp.le (min_le_left _ _)
  have hd : 0 ≤ d := div_nonneg (by linarith) (sq_nonneg _)
  refine ⟨κ*exp (log γ*(1+T/δ)),d+1,by positivity,by positivity,?_⟩
  intro P G s t x y hs hst ht
  have hu := sub_pos.mpr hst
  apply le_trans _ (G.global_exponential_lower s t x y hs hst ht)
  rw [mul_div_right_comm,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change _ ≤ log γ * _
  have he : log γ*(1+T/δ+4*|x-y|^2/(r^2*(t-s))) =
      log γ*(1+T/δ)+ -d*|x-y|^2/(t-s) := by
    unfold d
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  gcongr
  linarith

theorem Elliptic.hi_pos (H : Elliptic a T) (hT : 0 ≤ T) : 0 < H.hi :=
  H.positive.trans_le ((H.bounds 0 ⟨le_rfl,hT⟩ 0).1.trans (H.bounds 0 ⟨le_rfl,hT⟩ 0).2)

/-- The Gaussian comparison constants apply simultaneously to a whole family. -/
theorem Elliptic.uniform_transitions (A : Elliptic a T) (hT : 0 < T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {a : Field} (H : Elliptic a T),
      A.SameBounds H → Transitions a T c C := by
  let V := 4*A.hi
  let B := scalarFrozenLeadingBudget A.lo A.hi T *
    gaussianTimeGlobalBudget (scalarFrozenDefectBudget A.lo A.hi T A.K) T
  have hV : 0 < V := mul_pos (by norm_num) (A.hi_pos hT.le)
  have hB : 0 ≤ B := mul_nonneg (scalarFrozenLeadingBudget_nonneg _ _ _)
    (gaussianTimeGlobalBudget_pos _ _).le
  obtain ⟨b,D,hb,hD,h⟩ := uniform_lower one_pos
    (half_pos (scalarFrozenNearDiagonalConstant_pos A.lo A.hi T 1 (A.hi_pos hT.le))) T
    (scalarSignedNearDiagonalTime A.lo A.hi T 1 A.K)
  let c := min b (1/(2*V))
  let C := max D (B / √(2*π*V))
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := lt_max_of_lt_left hD
  refine ⟨c,C,hc,hC,?_⟩
  intro a H he
  obtain ⟨hm,_,hl,hk,_⟩ := H.kernel hT.le
  have hu := scalarSignedParametrix_global_gaussian_bound a H.measurable H.lo H.hi T
    H.positive (H.hi_pos hT.le) H.bounds H.K H.lip
  have hw := scalarSignedParametrix_quantitative_chaining a H.measurable H.lo H.hi T
    H.positive (H.hi_pos hT.le) H.bounds H.K H.lip
    (fun s t hs hst ht x y => ((hl s t hs hst ht x).2.2 y).le) hk
  rw [he.1,he.2.1,he.2.2] at hu hw
  have hd := h hw
  change HasGaussianKernelBound (scalarSignedParametrix a) T V 1 B at hu
  refine ⟨hc,hC,?_,?_,?_⟩
  · intro s t x y hs hst ht
    have hp := sub_pos.mpr hst
    have hc' : c ≤ b := min_le_left _ _
    have hC' : D ≤ C := le_max_left _ _
    have h₀ : c ≤ 1/(2*V) := min_le_right _ _
    have h₁ : B / √(2*π*V) ≤ C := le_max_right _ _
    have hn := hd s t x y hs hst ht
    rw [sq_abs] at hn
    refine ⟨le_trans ?_ hn,(le_abs_self _).trans ((hu s t hs hst ht x y).trans ?_)⟩
    · gcongr
    simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul,gaussianHeatKernel]
    rw [← mul_assoc (2*π) V (t-s),Real.sqrt_mul (by positivity : 0 ≤ 2*π*V),
      ← mul_assoc,← div_eq_mul_inv,div_mul_eq_div_div,
      show -((x-y)^2)/(2*(V*(t-s))) = -(1/(2*V))*(x-y)^2/(t-s) by field_simp]
    gcongr
  · intro s u t hs hsu hut ht x y
    exact ⟨(gaussianBoundedKernel_composition_integrable _ hm T V B hV hB hu
      s u t x y hs hsu hut ht).1,(hk s u t hs hsu hut ht x y).symm⟩
  intro x
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac x,by infer_instance⟩
  obtain ⟨w,hw,hQ⟩ := scalar_path H.measurable hT H.positive H.bounds H.lip ν
  let Q := scalarPathMarginal T hT.le w
  have hh := (H.score_density hQ).signedParametrix H.measurable H.lo H.hi H.positive
    H.bounds H.K H.lip x (congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) hw)
  exact ⟨Q,hQ,fun t ht =>
    ⟨hm.comp ((measurable_const.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_id)),
      (hl 0 t le_rfl ht.1 ht.2 x).2.2,(hh _ ht).2.2.2⟩⟩

theorem Elliptic.transitions (H : Elliptic a T) (hT : 0 < T) :
    ∃ c C : ℝ, Transitions a T c C := by
  obtain ⟨c,C,_,_,h⟩ := H.uniform_transitions hT
  exact ⟨c,C,h H H.same⟩

variable {c C R : ℝ}

def rescaled (a : Field) (R x : ℝ) (s y : ℝ) := R * start a x (R^2*s,R*y)

def scaledTransition (a : Field) (R : ℝ) (s x t y : ℝ) :=
  R * transition a (R^2*t) (R^2*s) (R*y) (R*x)

theorem Transitions.scaled (G : Transitions a T c C) (hR : 0 < R)
    (ht : 2*R^2 ≤ T) (z : ℝ) :
    GaussianWindow (rescaled a R z) (scaledTransition a R) c C (2*C) 2 := by
  have hc := G.hc
  have hC := G.hC
  have hu (s : ℝ) (hs : s ≤ 2) : R^2*s ≤ T := by nlinarith
  have hp (s : ℝ) (hs : s ∈ Icc (1/4:ℝ) 2) : 0 < R^2*s :=
    mul_pos (sq_pos_of_pos hR) (by linarith [hs.1])
  refine ⟨hc,hC,by positivity,?_,?_,?_⟩
  · intro s hs y
    have H := G.bound 0 (R^2*s) z (R*y) le_rfl (hp s hs) (hu s hs.2)
    rw [sub_zero] at H
    have h₀ : 0 < s := by linarith [hs.1]
    have h₁ : 1/2 ≤ √s := Real.le_sqrt_of_sq_le (by linarith [hs.1])
    have hn := exp_le_one_iff.mpr (show -c*(z-R*y)^2/(R^2*s) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (by positivity))
    have hh := H.2.trans (mul_le_of_le_one_right (by positivity) hn)
    refine ⟨mul_pos hR (lt_of_lt_of_le (by positivity) H.1),
      (mul_le_mul_of_nonneg_left hh hR.le).trans ?_⟩
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le,← mul_div_assoc,
      mul_div_mul_left _ _ hR.ne']
    rw [div_le_iff₀ (by positivity : 0 < √s)]
    nlinarith
  · intro t h₁ s h₂ x
    have hh := G.composition 0 (R^2*t) (R^2*s) le_rfl (hp t h₁)
      (mul_lt_mul_of_pos_left h₂.1 (by positivity)) (hu s h₂.2) z (R*x)
    let F (y : ℝ) := transition a 0 (R^2*t) z y * transition a (R^2*t) (R^2*s) y (R*x)
    have he : (fun y => scaledTransition a R s x t y * rescaled a R z t y) =
        fun y => R^2 * F (R*y) := by
      funext y
      unfold scaledTransition rescaled start F
      ring
    rw [he]
    refine ⟨(hh.1.comp_mul_left' hR.ne').const_mul _,?_⟩
    have hf : (∫ y, F y) = start a z (R^2*s,R*x) := hh.2
    rw [integral_const_mul,Measure.integral_comp_mul_left,hf,smul_eq_mul,abs_of_pos (inv_pos.mpr hR)]
    unfold rescaled
    field_simp
  intro t h₁ s h₂ x y
  have H := G.bound (R^2*t) (R^2*s) (R*y) (R*x) (hp t h₁).le
    (mul_lt_mul_of_pos_left h₂.1 (by positivity)) (hu s h₂.2)
  have hh := sub_pos.mpr h₂.1
  have he (b d : ℝ) :
      R * (b / √(R^2*s-R^2*t) * exp (-d*(R*y-R*x)^2/(R^2*s-R^2*t))) =
      b / √(s-t) * exp (-d*(y-x)^2/(s-t)) := by
    rw [← mul_sub,← mul_sub,Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le,
      ← mul_assoc,← mul_div_assoc,mul_div_mul_left _ _ hR.ne']
    congr 2
    field_simp
  exact ⟨(he c C).symm.trans_le (mul_le_mul_of_nonneg_left H.1 hR.le),
    (mul_le_mul_of_nonneg_left H.2 hR.le).trans_eq (he C c)⟩

end
end LSV.Calibration.V5
