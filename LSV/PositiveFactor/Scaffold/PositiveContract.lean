/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.RegularizedPointwise
import LSV.PositiveFactor.Scaffold.SelectedG0

/-! Primitive contract of §14.1.1. Functions are total Borel representatives;
all bounds and section regularity concern the physical domain only. Compact
interval Lipschitz bounds are the one-dimensional local Lipschitz condition
on (0,∞), not a globally uniform Lipschitz requirement. -/
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

def PositiveLocalLipschitz (f : ℝ → ℝ) : Prop :=
  ∀ l u : ℝ, 0 < l → l ≤ u → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc l u)

structure PositiveParameters where
  A : ℝ
  B : ℝ
  Cmu : ℝ
  sMinus : ℝ
  sPlus : ℝ
  cv : ℝ
  Cv : ℝ
  gamma : ℝ
  omega : ℝ
  mv : ℝ
  mMinus : ℝ
  lambda : ℝ
  d : ℝ
  L : ℝ
  rhoStar : ℝ
  A_pos : 0 < A
  B_nonneg : 0 ≤ B
  Cmu_nonneg : 0 ≤ Cmu
  sMinus_pos : 0 < sMinus
  sMinus_le_sPlus : sMinus ≤ sPlus
  cv_pos : 0 < cv
  Cv_pos : 0 < Cv
  gamma_nonneg : 0 ≤ gamma
  omega_nonneg : 0 ≤ omega
  mv_nonneg : 0 ≤ mv
  mMinus_nonneg : 0 ≤ mMinus
  lambda_nonneg : 0 ≤ lambda
  d_nonneg : 0 ≤ d
  L_nonneg : 0 ≤ L
  rhoStar_nonneg : 0 ≤ rhoStar
  rhoStar_lt_one : rhoStar < 1
  threshold : max 1 (gamma+omega) < 2*A/sPlus^2

def PositiveParameters.nu (P : PositiveParameters) : ℝ := 2*P.A/P.sPlus^2

def PositiveParameters.gstar (P : PositiveParameters) : ℝ := max 1 (P.gamma+P.omega)

theorem PositiveParameters.sPlus_pos (P : PositiveParameters) : 0 < P.sPlus :=
  P.sMinus_pos.trans_le P.sMinus_le_sPlus

theorem PositiveParameters.nu_gt_one (P : PositiveParameters) : 1 < P.nu :=
  (le_max_left 1 (P.gamma+P.omega)).trans_lt P.threshold

theorem PositiveParameters.feller (P : PositiveParameters) : P.sPlus^2 < 2*P.A := by
  have hs := P.sPlus_pos
  have h := (lt_div_iff₀ (show 0 < P.sPlus^2 by positivity)).mp P.nu_gt_one
  simpa using h

structure PositiveInput (a : LocalVariance) (P : PositiveParameters) where
  mu : ℝ × ℝ → ℝ
  s : ℝ × ℝ → ℝ
  v : ℝ × ℝ → ℝ
  rho : CoefficientSpace → ℝ
  c0 : ℝ → ℝ
  mu_measurable : Measurable mu
  s_measurable : Measurable s
  v_measurable : Measurable v
  rho_measurable : Measurable rho
  c0_measurable : Measurable c0
  P1 : ∀ t ∈ Icc 0 a.T, ∀ y > 0,
    P.A-P.B*y ≤ mu (t,y) ∧ |mu (t,y)| ≤ P.Cmu*(1+y)
  P2_values : ∀ t ∈ Icc 0 a.T, ∀ y > 0,
    P.sMinus/(1+y)^P.lambda ≤ s (t,y) ∧ s (t,y) ≤ P.sPlus
  P2_lipschitz : ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
    PositiveLocalLipschitz (fun y => s (t,y))
  P2_derivative : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 a.T ∧ 0 < w.2},
    |w.2*deriv (fun y => s (w.1,y)) w.2| ≤ P.L*(1+w.2^P.d)
  v_pos : ∀ t ∈ Icc 0 a.T, ∀ y > 0, 0 < v (t,y)
  P3_values : ∀ t ∈ Icc 0 a.T, ∀ y > 0,
    P.cv*min 1 (y^P.gamma)/(1+y)^P.mMinus ≤ Real.exp (-c0 t)*v (t,y) ∧
    Real.exp (-c0 t)*v (t,y) ≤ P.Cv*(1+y^P.mv+y^(-P.omega))
  P3_lipschitz : ∀ᵐ t ∂volume.restrict (Icc 0 a.T),
    PositiveLocalLipschitz (fun y => Real.log (v (t,y)))
  P3_derivative : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 a.T ∧ 0 < w.2},
    |w.2*deriv (fun y => Real.log (v (w.1,y))) w.2| ≤ P.L*(1+w.2^P.d)
  P4_values : ∀ t ∈ Icc 0 a.T, ∀ x y, 0 < y → |rho (t,(x,y))| ≤ P.rhoStar
  P4_lipschitz : ∀ᵐ w ∂volume.restrict {w : ℝ×ℝ | w.1 ∈ Icc 0 a.T},
    PositiveLocalLipschitz (fun y => rho (w.1,(w.2,y)))
  P4_derivative : ∀ᵐ w ∂volume.restrict
      {w : CoefficientSpace | w.1 ∈ Icc 0 a.T ∧ 0 < w.2.2},
    |w.2.2*deriv (fun y => rho (w.1,(w.2.1,y))) w.2.2| ≤ P.L*(1+w.2.2^P.d)

/-- The integrability used by the positive-factor construction. -/
structure PositiveInitialData (P : PositiveParameters) (law : ProbabilityMeasure (ℝ × ℝ)) : Prop where
  factor_pos : ∀ᵐ w ∂(law : Measure (ℝ × ℝ)), 0 < w.2
  positive_moments : ∀ m : ℝ, 0 < m →
    Integrable (fun w : ℝ × ℝ => w.2 ^ m) (law : Measure (ℝ × ℝ))
  inverse_moments : ∀ p : ℝ, 0 < p → p < P.nu →
    Integrable (fun w : ℝ × ℝ => w.2 ^ (-p)) (law : Measure (ℝ × ℝ))
  price_integrable : Integrable (fun w : ℝ × ℝ => Real.exp w.1) (law : Measure (ℝ × ℝ))

/-- The stronger price moment requirements belong only to the general branch. -/
structure PositiveInitial (P : PositiveParameters) (law : ProbabilityMeasure (ℝ×ℝ)) : Prop where
  factor_pos : ∀ᵐ w ∂(law : Measure (ℝ×ℝ)), 0 < w.2
  positive_moments : ∀ m : ℝ, 0 < m → Integrable (fun w : ℝ×ℝ => w.2^m) (law : Measure (ℝ×ℝ))
  inverse_moments : ∀ p : ℝ, 0 < p → p < P.nu →
    Integrable (fun w : ℝ×ℝ => w.2^(-p)) (law : Measure (ℝ×ℝ))
  price_polynomial : ∀ m : ℝ, 0 < m → Integrable (fun w : ℝ×ℝ => |w.1|^m) (law : Measure (ℝ×ℝ))
  price_exponential : ∀ r : ℝ, 0 < r → Integrable (fun w : ℝ×ℝ => Real.exp (r*w.1)) (law : Measure (ℝ×ℝ))

theorem PositiveInitial.price_integrable {P : PositiveParameters} {law : ProbabilityMeasure (ℝ×ℝ)}
    (I : PositiveInitial P law) : Integrable (fun w : ℝ×ℝ => Real.exp w.1) (law : Measure (ℝ×ℝ)) := by
  simpa only [one_mul] using I.price_exponential 1 zero_lt_one

theorem PositiveInitial.toData {P : PositiveParameters} {law : ProbabilityMeasure (ℝ × ℝ)}
    (I : PositiveInitial P law) : PositiveInitialData P law :=
  ⟨I.factor_pos, I.positive_moments, I.inverse_moments, I.price_integrable⟩

instance {P : PositiveParameters} {law : ProbabilityMeasure (ℝ × ℝ)} :
    Coe (PositiveInitial P law) (PositiveInitialData P law) :=
  ⟨PositiveInitial.toData⟩

variable {a : LocalVariance} {P : PositiveParameters}

def PositiveInput.normalizedV (F : PositiveInput a P) (t y : ℝ) : ℝ := Real.exp (-F.c0 t)*F.v (t,y)

theorem PositiveInput.normalizedV_pos (F : PositiveInput a P) (t : ℝ) (ht : t ∈ Icc 0 a.T)
    (y : ℝ) (hy : 0 < y) : 0 < F.normalizedV t y :=
  mul_pos (Real.exp_pos _) (F.v_pos t ht y hy)

theorem PositiveInput.s_pos (F : PositiveInput a P) (t : ℝ) (ht : t ∈ Icc 0 a.T)
    (y : ℝ) (hy : 0 < y) : 0 < F.s (t,y) :=
  (div_pos P.sMinus_pos (Real.rpow_pos_of_pos (by linarith) _)).trans_le (F.P2_values t ht y hy).1

end
end LSV.PositiveFactor.Scaffold
