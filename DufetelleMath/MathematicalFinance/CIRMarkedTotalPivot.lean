/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTotalMomentTimeJet
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! Affine observations of the total normalized gamma state on one price band. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

private theorem cirMarkedPivot_linear_in_mark {α X : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (e : X → α → ℝ)
    (hl : ∀ z, IsLinearMap ℝ (fun x => e x z))
    (F : X → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hF : ∀ x v, F x v =ᵐ[μ] fun z => e x z * v z)
    (v : Lp ℝ 2 μ) : IsLinearMap ℝ (fun x => F x v) := by
  constructor
  · intro x y
    apply Lp.ext
    filter_upwards [hF (x+y) v, Lp.coeFn_add (F x v) (F y v), hF x v, hF y v] with z h h' hx hy
    refine h.trans (Eq.trans ?_ h'.symm)
    change e (x+y) z * v z = F x v z + F y v z
    rw [hx, hy, show e (x+y) z = e x z + e y z from (hl z).map_add x y, add_mul]
  · intro c x
    apply Lp.ext
    filter_upwards [hF (c • x) v, Lp.coeFn_smul c (F x v), hF x v] with z h h' hx
    refine h.trans (Eq.trans ?_ h'.symm)
    change e (c • x) z * v z = c * F x v z
    rw [hx, show e (c • x) z = c * e x z from (hl z).map_smul c x, mul_assoc]

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "μ₀" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ₀ : Type)
local notation "W" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

include hν hr in
/-- The marked total gamma moment is linear in the mark and affine in the pivot.
Its integral formula holds for ordinary Lebesgue almost every price. -/
theorem exists_cirMarkedTotalPivot (e : X → ℝ × ℝ → ℝ) (hm : ∀ x, Measurable (e x))
    (hb : ∀ x, ∃ C : ℝ, ∀ z, ‖e x z‖ ≤ C) (hl : ∀ z, IsLinearMap ℝ (fun x => e x z)) :
    ∃ a : X → H → W, (∀ v, IsLinearMap ℝ (fun x => a x v)) ∧
      (∀ x, IsLinearMap ℝ (fun v => a x v - a x 0)) ∧
      ∀ x v, a x v =ᵐ[volume] fun r =>
        ∫ y, (rate*y/ν)*e x (r,y)*(1 + v (r,y)) ∂gammaMeasure ν rate := by
  let _ : IsFiniteMeasure μ₀ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr (j : ℝ) heavy
  have hc : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ₀ := memLp_const _
  let u : H := hc.toLp _
  let P : H →L[ℝ] W :=
    cirPivotFactorPairing hν hr (j : ℝ) heavy (cirGammaFactorMoment_memLp hν hr).1
  let F (x : X) : H →L[ℝ] H :=
    boundedRealLpMultiplier (hm x).aestronglyMeasurable (ae_of_all _ (hb x).choose_spec)
  have he (x : X) (v : H) : F x v =ᵐ[μ₀] fun z => e x z * v z :=
    boundedRealLpMultiplier_ae (hm x).aestronglyMeasurable (ae_of_all _ (hb x).choose_spec) v
  let a := fun x v => P (F x (u+v))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro v
    have hh := cirMarkedPivot_linear_in_mark e hl F he (u+v)
    constructor
    · intro x y
      exact (congrArg P (hh.map_add x y)).trans (map_add P _ _)
    · intro c x
      exact (congrArg P (hh.map_smul c x)).trans (map_smul P _ _)
  · intro x
    have heq : (fun v : H => a x v - a x 0) = fun v => P (F x v) := by
      funext v
      change P (F x (u+v)) - P (F x (u+0)) = _
      rw [add_zero, map_add, map_add, add_sub_cancel_left]
    rw [heq]
    exact (P.comp (F x)).toLinearMap.isLinear
  · intro x v
    have huv : (⇑(u+v) : ℝ × ℝ → ℝ) =ᵐ[μ₀] fun z => 1 + v z := by
      filter_upwards [Lp.coeFn_add u v, hc.coeFn_toLp] with z hz h₁
      exact hz.trans (congrArg (· + v z) h₁)
    have hg := cirEnergyPivot_ae_gamma_of_ae hν hr heavy j huv
    have hp := cirPivotFactorPairing_marked_ae hν hr heavy j (e x) (hm x) (hb x).choose_spec (u+v)
    refine hp.trans ?_
    exact hg.mono fun r hr' => integral_congr_ae (hr'.mono fun y hy =>
      congrArg (fun q => (rate*y/ν)*e x (r,y)*q) hy)

end DufetelleMath.MathematicalFinance
