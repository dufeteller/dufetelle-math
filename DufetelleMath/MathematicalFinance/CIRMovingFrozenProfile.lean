/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltCurrent

/-! Existence of the four physical coefficients as bounded functions in every light band. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

variable {ε : ℝ} (m : CIRMovingIncrementAt ε) (ha : 0 ≤ α)
local notation "I" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "D" => cirPivotInverseTilt hν (rate := rate) (j:ℝ) false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α ha
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "J" => cirLocalHorizontalFlux hν hr (j:ℝ) false
local notation "A[" x "]" => s.a x * (1+m.p x)
local notation "B₀[" x "]" => d.D x * (1+m.p x) + s.a x/2 * deriv m.p x
local notation "C[" x "]" => d.c x * (1+m.q x)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
private theorem movingBandRepresentative {f : ℝ → ℝ} (hf : Measurable f)
    (K : ℝ) (hk : ∀ x, |f x| ≤ K) :
    ∃ a : M, ∀ᵐ z ∂μe, a z = f z.1 := by
  have he : MemLp (fun z : ℝ × ℝ => f z.1) ⊤ μe := by
    refine memLp_top_of_bound (hf.comp measurable_fst).aestronglyMeasurable K ?_
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hk _
  exact ⟨he.toLp _,he.coeFn_toLp⟩

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
/-- All four coefficients of the unshifted spatial equation have
bounded representatives in each light band. -/
theorem exists_cirMovingFrozenProfile :
    ∃ a b c l : M, IsCIRMovingFrozenProfile (ν:=ν) (rate:=rate) j s d m a b c l := by
  have ha' (x : ℝ) : |s.a x| ≤ a₁ := by
    rw [abs_of_pos (s.positive.trans_le (s.bounds x).1)]
    exact (s.bounds x).2
  have hD (x : ℝ) : |d.D x| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (d.bound_D x)
  have hc (x : ℝ) : |d.c x| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (d.bound_c x)
  have hmul {u w U₀ : ℝ} (h : |u| ≤ U₀) (hw : |w| ≤ ε) : |u*(1+w)| ≤ U₀*(1+ε) := by
    rw [abs_mul]
    exact mul_le_mul h ((abs_add_le ..).trans (add_le_add (le_of_eq abs_one) hw))
      (abs_nonneg _) ((abs_nonneg _).trans h)
  obtain ⟨a,ha⟩ := movingBandRepresentative (ν:=ν) (rate:=rate) j (f:=fun x => A[x])
    (s.measurable_a.mul (measurable_const.add m.hp)) (a₁*(1+ε))
    (fun x => hmul (ha' x) (m.p_bound x))
  obtain ⟨b,hb⟩ := movingBandRepresentative (ν:=ν) (rate:=rate) j (f:=fun x => B₀[x])
    ((d.smooth_D.continuous.measurable.mul (measurable_const.add m.hp)).add
      ((s.measurable_a.div_const 2).mul m.hx)) (B*(1+ε)+a₁/2*ε) (by
        intro x
        refine (abs_add_le ..).trans (add_le_add (hmul (hD x) (m.p_bound x)) ?_)
        rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
        exact mul_le_mul (div_le_div_of_nonneg_right (ha' x) (by norm_num)) (m.x_bound x)
          (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (ha' x)) (by norm_num)))
  obtain ⟨c,hc'⟩ := movingBandRepresentative (ν:=ν) (rate:=rate) j (f:=fun x => C[x])
    (d.smooth_c.continuous.measurable.mul (measurable_const.add m.hq)) (B*(1+ε))
    (fun x => hmul (hc x) (m.q_bound x))
  obtain ⟨l,hl⟩ := movingBandRepresentative (ν:=ν) (rate:=rate) j d.measurable_score B d.bound_score
  exact ⟨a,b,c,l,ha.and (hb.and (hc'.and hl))⟩

end DufetelleMath.MathematicalFinance
