/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Horizontal

/-!
# Conditional right-hand side of (47)

This estimates the entropy production after the integrations by parts.
The identity with the time derivative of the global value is separate.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def Potential.action (P : Potential d) (t x y : ℝ) :=
  P.Ut (t,y) + d.b (t,x,y)*P.Uy (t,y) + d.eta (t,x,y)^2/2*P.Uyy (t,y)

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d)

def work (z : Inputs d ι) (D : Directions d) (ax S : ℝ) :=
  D.loss z.1 z.2.2 (A.mean d.normalized z) ax S (A.horizontal φ z) (A.vertical φ z)

def energyRate (z : Inputs d ι) (D : Directions d) (ax S : ℝ) :=
  2*(z.1:ℝ)*(∫ y, log (A.density z y) ∂A.law z) +
    (z.1:ℝ)^2*(∫ y, A.work φ z D ax S y ∂A.law z) +
    A.L*(∫ y, P.action z.1 z.2.2 y ∂A.law z)

def dissipation (z : Inputs d ι) :=
  d.dissipation z.1 z.2.2 (A.horizontal φ z) (A.vertical φ z)

include hL B in
theorem drift_budget (z : Inputs d ι) :
    Integrable (P.action z.1 z.2.2) (A.law z) ∧
    (∫ y, P.action z.1 z.2.2 y ∂A.law z) + (∫ y, P.R (z.1,y) ∂A.law z) ≤
      P.C * (∫ y, P.U (z.1,y) ∂A.law z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  obtain ⟨hr,hu,h₁,h₂,h₃⟩ := Grade.fields P ht
  have hb := Grade.growth B.factor_growth.1 ht z.2.2
  have he := Grade.growth B.factor_growth.2 ht z.2.2
  have hi : Integrable (P.action z.1 z.2.2) (A.law z) :=
    A.integrable_grade hL (z := z)
      (((h₁.mono ht (show 1 ≤ 1+1 by decide)).add (hb.mul h₂)).add
        ((he.div_const 2).mul h₃)) (by decide)
  have hR := A.integrable_grade hL (z := z) hr (by decide)
  have hU := A.integrable_grade hL (z := z) hu (by decide)
  refine ⟨hi,?_⟩
  rw [← integral_add hi hR,← integral_const_mul]
  exact integral_mono_ae (hi.fun_add hR) (hU.const_mul _)
    ((A.supported z).mono fun y hy => P.drift _ ht _ y hy)

end Stage

/-- The lower bound on L is fixed before the choice of finite family. -/
theorem Bounds.finite_dissipation (B : Bounds P D) (H : Target d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ᵐ t ∂volume.restrict (Icc 0 d.T), ∀ᵐ x ∂volume,
      ∀ ht : t ∈ Ioc 0 d.T, ∀ {ι : Type} [Fintype ι] (A : Stage P ι)
        (φ : ι → smoothCompactTests), A.test = (fun i => boundedTest (φ i)) →
      L₀ ≤ A.L → ∀ (θ : ι → ℝ) (ax S : ℝ), |ax| ≤ H.K →
      let z : Inputs d ι := (⟨t,ht⟩,θ,x)
      Integrable (A.work φ z D ax S) (A.law z) ∧ Integrable (A.dissipation φ z) (A.law z) ∧
      A.energyRate φ z D ax S + (∫ y, P.R (t,y) ∂A.law z) +
        t^2/8*(∫ y, A.dissipation φ z y ∂A.law z) ≤
        A.L * P.C * (∫ y, P.U (t,y) ∂A.law z) + H.priceCost * B.source t S := by
  obtain ⟨K,hK,k⟩ := B.fibre_estimate H
  refine ⟨max ((P.rate + 4*P.alpha) * d.T^2) (K+1),
    lt_of_lt_of_le (by positivity : 0 < K+1) (le_max_right _ _),?_⟩
  filter_upwards [k] with t kt
  filter_upwards [kt] with x hx
  intro ht ι inst A φ hφ hL θ ax S ha
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  let z : Inputs d ι := (⟨t,ht⟩,θ,x)
  have hr := A.integrable_grade hl (z := z)
    (Grade.fields P (Ioc_subset_Icc_self ht)).1 (by decide)
  have hg := (A.grade_vertical φ z).1
  obtain ⟨hu,hi⟩ := A.squares φ hl B H z
  have he := hx (A.law z) inferInstance (A.law_ac z) hr ax S ha _ _ hu hg.measurable
    (A.integrable_grade hl (z := z) hg (by decide)) hi
  dsimp only at he ⊢
  have hm : A.mean d.normalized z = ∫ y, d.normalized (t,x,y) ∂A.law z :=
    A.mean_law _ z
  rw [← hm] at he
  refine ⟨he.1,he.2.1,?_⟩
  have hR : 0 ≤ ∫ y, P.R (t,y) ∂A.law z := integral_nonneg_of_ae
    ((A.supported z).mono fun y hy => zero_le_one.trans
      (P.R_one (w := (t,x,y)) ⟨Ioc_subset_Icc_self ht,hy⟩))
  have h₁ := mul_le_mul_of_nonneg_left (A.entropy_vertical φ hφ hl z)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1.le)
  have h₂ := mul_le_mul_of_nonneg_left (A.drift_budget hl B z).2 A.positive.le
  unfold Stage.energyRate Stage.work Stage.dissipation
  linarith only [he.2.2,h₁,h₂,mul_le_mul_of_nonneg_right hl' hR]

end
end LSV.Calibration.V5
