import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeOperators
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeFractionalPowers

/-! The normalized four-term periodic nonlinear source and its Section 5 norm bound. -/

open MeasureTheory Set
open scoped Ring

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ} [Fact (4 ≤ s)]

private abbrev Z := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) :=
  Lp (periodicSobolevHn 1 1 s) 2 (volume.restrict (Ioc 0 T))

/-- The factorized coefficients of the periodic source under the
relative perturbations of local variance, factor variance, marginal
density and marginal moment, in that order. -/
noncomputable def periodicNormalizedPriceCoefficients (c sqrtc : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s)) : Z (hT := hT) (s := s) × Z (hT := hT) (s := s) :=
  (c * ((1 + x 0) * (1 + x 1) * (1 + x 2) * (1 + x 3)⁻¹ʳ),
    sqrtc * (PeriodicSobolevTimeAlgebra.sqrtOneAdd (x 0) * PeriodicSobolevTimeAlgebra.sqrtOneAdd (x 1) *
      PeriodicSobolevTimeAlgebra.sqrtOneAdd (x 2) * PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)))

/-- The four terms of the periodic nonlinear spatial source in
equation (1), with the price coefficients in normalized form. -/
noncomputable def periodicNormalizedNonlinearSource
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s)) : Y T s :=
  let D (i : Fin 4) (q : Z (hT := hT) (s := s)) :=
    periodicSobolevTimeZSpatialMap hT s (periodicSobolevTimeSourceOperators s i) q.toGraph
  let C := periodicNormalizedPriceCoefficients c sqrtc x
  D 0 (C.1 * p) + D 1 (ρ * η * C.2 * p) + D 2 (η^2 * p) - D 3 (b*p)

set_option maxHeartbeats 2100000 in
/-- Each normalized price coefficient delivers the four-factor norm
budget of Section 5 without an adjustment to the source norm. -/
theorem norm_periodicNormalizedPriceCoefficients_le (c sqrtc : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s)) (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
    ‖(periodicNormalizedPriceCoefficients c sqrtc x).1‖ ≤ ‖c‖ * Q^4 ∧
      ‖(periodicNormalizedPriceCoefficients c sqrtc x).2‖ ≤ ‖sqrtc‖ * Q^4 := by
  intro Q
  have nQ : 0 ≤ Q := by positivity
  have a (i : Fin 4) : ‖1 + x i‖ ≤ Q := (norm_add_le _ _).trans (add_le_add le_rfl ((hx i).trans (by norm_num)))
  have inv : ‖(1 + x 3)⁻¹ʳ‖ ≤ Q :=
    (PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le (x 3) (hx 3)).2
  have sr (i : Fin 4) : ‖PeriodicSobolevTimeAlgebra.sqrtOneAdd (x i)‖ ≤ Q :=
    (PeriodicSobolevTimeAlgebra.fractionalPowers_norm_le (x i) (hx i)).1
  have si : ‖PeriodicSobolevTimeAlgebra.invSqrtOneAdd (x 3)‖ ≤ Q :=
    (PeriodicSobolevTimeAlgebra.fractionalPowers_norm_le (x 3) (hx 3)).2
  have product (u v w z : Z (hT := hT) (s := s))
      (hu : ‖u‖ ≤ Q) (hv : ‖v‖ ≤ Q) (hw : ‖w‖ ≤ Q) (hz : ‖z‖ ≤ Q) :
      ‖u*v*w*z‖ ≤ Q^4 := by
    have grow (q r : Z (hT := hT) (s := s)) (C : ℝ) (hq : ‖q‖ ≤ C) (hr : ‖r‖ ≤ Q) :
        ‖q*r‖ ≤ C*Q := (norm_mul_le _ _).trans (mul_le_mul hq hr (norm_nonneg _) ((norm_nonneg _).trans hq))
    calc
      _ ≤ Q*Q*Q*Q := grow _ _ _ (grow _ _ _ (grow _ _ _ hu hv) hw) hz
      _ = _ := by ring
  exact ⟨(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (product _ _ _ _ (a 0) (a 1) (a 2) inv) (norm_nonneg _)),
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (product _ _ _ _ (sr 0) (sr 1) (sr 2) si) (norm_nonneg _))⟩

set_option maxHeartbeats 2300000 in
/-- The normalized source has the coefficient bound of Section 5,
with the spatial operator factor equal to one for the present norms. -/
theorem norm_periodicNormalizedNonlinearSource_le
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) (x : Fin 4 → Z (hT := hT) (s := s))
    (hx : ∀ i, ‖x i‖ ≤ 1/2) :
    let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
    ‖periodicNormalizedNonlinearSource p ρ η b c sqrtc x‖ ≤
      ‖p‖ * (Q^4 * (‖c‖ + ‖ρ‖ * ‖η‖ * ‖sqrtc‖) + ‖η‖^2 + ‖b‖) := by
  intro Q
  let C := periodicNormalizedPriceCoefficients c sqrtc x
  let D (i : Fin 4) (q : Z (hT := hT) (s := s)) :=
    periodicSobolevTimeZSpatialMap hT s (periodicSobolevTimeSourceOperators s i) q.toGraph
  have hD (i : Fin 4) (q : Z (hT := hT) (s := s)) : ‖D i q‖ ≤ ‖q‖ :=
    norm_periodicSobolevTimeSourceOperator_apply_le hT s i q
  have hc : ‖C.1‖ ≤ ‖c‖ * Q^4 := (norm_periodicNormalizedPriceCoefficients_le c sqrtc x hx).1
  have hs : ‖C.2‖ ≤ ‖sqrtc‖ * Q^4 := (norm_periodicNormalizedPriceCoefficients_le c sqrtc x hx).2
  have h₀ : ‖D 0 (C.1*p)‖ ≤ ‖c‖*Q^4*‖p‖ :=
    (hD 0 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
  have h₁ : ‖D 1 (ρ*η*C.2*p)‖ ≤ ‖ρ‖*‖η‖*(‖sqrtc‖*Q^4)*‖p‖ := by
    refine (hD 1 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hs (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h₂ : ‖D 2 (η^2*p)‖ ≤ ‖η‖^2*‖p‖ :=
    (hD 2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_pow_le' η (by norm_num)) (norm_nonneg _)))
  have h₃ : ‖D 3 (b*p)‖ ≤ ‖b‖*‖p‖ := (hD 3 _).trans (norm_mul_le _ _)
  change ‖D 0 (C.1*p) + D 1 (ρ*η*C.2*p) + D 2 (η^2*p) - D 3 (b*p)‖ ≤ _
  calc
    _ ≤ (‖c‖*Q^4*‖p‖ + ‖ρ‖*‖η‖*(‖sqrtc‖*Q^4)*‖p‖) + ‖η‖^2*‖p‖ + ‖b‖*‖p‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃)
    _ = _ := by ring

/-- The conservative reference-data expression for the nonlinear
source in Section 5, in the chosen graph norms. -/
noncomputable def periodicNonlinearSourceReferenceBound
    (p ρ η b c sqrtc : Z (hT := hT) (s := s)) : ℝ :=
  let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
  (‖p‖ + 1) * (Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1)

set_option maxHeartbeats 2300000 in
/-- The norm bound expressed using the unperturbed reference fields.
The relative price factors obey the half-ball conditions. -/
theorem norm_periodicNormalizedNonlinearSource_le_reference
    (p ρ η b c sqrtc p' ρ' η' b' : Z (hT := hT) (s := s))
    (x : Fin 4 → Z (hT := hT) (s := s))
    (hx : ∀ i, ‖x i‖ ≤ 1/2)
    (hp : ‖p' - p‖ ≤ 1) (hρ : ‖ρ' - ρ‖ ≤ 1) (hη : ‖η' - η‖ ≤ 1) (hb : ‖b' - b‖ ≤ 1) :
    ‖periodicNormalizedNonlinearSource p' ρ' η' b' c sqrtc x‖ ≤
      periodicNonlinearSourceReferenceBound p ρ η b c sqrtc := by
  let Q := ‖(1 : Z (hT := hT) (s := s))‖ + 2
  have nQ : 0 ≤ Q := by positivity
  have up (v w : Z (hT := hT) (s := s)) (h : ‖v-w‖ ≤ 1) : ‖v‖ ≤ ‖w‖ + 1 := by
    calc
      ‖v‖ = ‖w + (v-w)‖ := congrArg (fun q : Z (hT := hT) (s := s) => ‖q‖)
        ((add_comm _ _).trans (sub_add_cancel v w)).symm
      _ ≤ ‖w‖ + ‖v-w‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl h
  have np := up p' p hp
  have nr := up ρ' ρ hρ
  have ne := up η' η hη
  have nb := up b' b hb
  refine (norm_periodicNormalizedNonlinearSource_le p' ρ' η' b' c sqrtc x hx).trans ?_
  change ‖p'‖ * (Q^4 * (‖c‖ + ‖ρ'‖ * ‖η'‖ * ‖sqrtc‖) + ‖η'‖^2 + ‖b'‖) ≤
    (‖p‖ + 1) * (Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1)
  have e : Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + ‖b‖ + 1 =
      Q^4 * (‖c‖ + (‖ρ‖ + 1) * (‖η‖ + 1) * ‖sqrtc‖) + (‖η‖ + 1)^2 + (‖b‖ + 1) := by ring
  rw [e]
  gcongr

end DufetelleMath.MathematicalFinance
