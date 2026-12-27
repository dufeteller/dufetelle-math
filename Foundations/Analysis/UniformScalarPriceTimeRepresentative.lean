/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedPriceBandTrace
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A uniformly bounded scalar representative from weighted price bands. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem continuous_of_price_locallyAC {f : ℝ → ℝ}
    (h : ∀ a b, AbsolutelyContinuousOnInterval f a b) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hn : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc := (h (x-1) (x+1)).continuousOn
  rw [uIcc_of_le (by linarith : x-1 ≤ x+1)] at hc
  exact hc.continuousAt hn

private theorem eqOn_priceBand_of_ae (j : ℝ) (g : C(Icc j (j+1),ℝ)) (f : ℝ → ℝ)
    (hf : Continuous f) (h : ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc j (j+1), g ⟨x,hx⟩ = f x) :
    ∀ x : Icc j (j+1), g x = f x := by
  have hj : j ≤ j+1 := by linarith
  let G (x : ℝ) := g (projIcc j (j+1) hj x)
  have hG : Continuous G := g.continuous.comp continuous_projIcc
  have hEq : G =ᵐ[volume.restrict (Ioo j (j+1))] f := by
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioo] with x hx hx'
    exact (congrArg g (projIcc_of_mem hj (Ioo_subset_Icc_self hx'))).trans (hx _)
  have hClose := (Measure.eqOn_Ioo_of_ae_eq volume hEq hG.continuousOn hf.continuousOn).closure hG hf
  rw [closure_Ioo (by linarith : j ≠ j+1)] at hClose
  intro x
  exact (congrArg g (projIcc_of_mem hj x.prop)).symm.trans (hClose x.prop)

variable {T : ℝ} (w : ℤ → ℝ → ℝ) (hw : ∀ j, Continuous (w j)) (hp : ∀ j x, 0 < w j x)
local notation "Θ" => Icc (0 : ℝ) T
local notation "H[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w j)) : Type)

include hw hp in
/-- The locally bounded continuous scalar traces give a single bounded
spatial field, pointwise continuous in time. Its common bound comes from
one weak price derivative measured at all centers. -/
theorem exists_uniformScalarPriceTimeRepresentative
    (u v : ∀ j : ℤ, C(Θ,H[j])) {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hFloor : ∀ (j : ℤ) x, x ∈ Ioc (j : ℝ) ((j : ℝ)+1) → b ≤ w j x)
    (hU : ∀ j, ‖u j‖ ≤ B) (hV : ∀ j, ‖v j‖ ≤ B)
    (hAgree : ∀ j t, u j t =ᵐ[volume] u 0 t)
    (hD : ∀ (j : ℤ) (t : Θ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, v j t x*φ x) = -(∫ x, u j t x*deriv φ x)) :
    ∃ a : Θ → BoundedContinuousFunction ℝ ℝ,
      (∀ t, ‖a t‖ ≤ (2*(Real.sqrt b)⁻¹)*B) ∧
      (∀ x, Continuous (fun t => a t x)) ∧ ∀ j t, a t =ᵐ[volume] u j t := by
  have hR (j : ℤ) := exists_weightedPriceSobolevBandTrace (hw j) (hp j) (j : ℝ) b hb
    (fun x hx => hFloor j x hx) (u j) (v j) (hD j)
  let U (j : ℤ) := (hR j).choose
  have hA (t : Θ) := exists_weakScalar_unitIntervalBound (u 0 t) (v 0 t)
    (locallyIntegrable_of_memLp_priceDensity (hw 0) (hp 0) (Lp.memLp (u 0 t)))
    (locallyIntegrable_of_memLp_priceDensity (hw 0) (hp 0) (Lp.memLp (v 0 t))) (hD 0 t)
  let a₀ (t : Θ) := (hA t).choose
  have ha (t : Θ) : Continuous (a₀ t) := continuous_of_price_locallyAC (hA t).choose_spec.2.1
  have hRep (j : ℤ) (t : Θ) : a₀ t =ᵐ[volume] u j t :=
    (hA t).choose_spec.1.symm.trans (hAgree j t).symm
  have hAll (j : ℤ) (t : Θ) (x : Icc (j : ℝ) ((j : ℝ)+1)) : U j t x = a₀ t x := by
    apply eqOn_priceBand_of_ae (j : ℝ) (U j t) (a₀ t) (ha t)
    filter_upwards [(hR j).choose_spec.2.2 t,hRep j t] with y hy hy'
    exact fun h => (hy h).trans hy'.symm
  have cover (x : ℝ) : ∃ j : ℤ, x ∈ Icc (j : ℝ) ((j : ℝ)+1) := by
    have h : x ∈ ⋃ j : ℤ, Ico (j : ℝ) ((j : ℝ)+1) := by rw [iUnion_Ico_intCast ℝ]; exact mem_univ x
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ⟨j,Ico_subset_Icc_self hj⟩
  let K := (2*(Real.sqrt b)⁻¹)*B
  have hA_bound (t : Θ) (x : ℝ) : ‖a₀ t x‖ ≤ K := by
    obtain ⟨j,hj⟩ := cover x
    let z : Icc (j : ℝ) ((j : ℝ)+1) := ⟨x,hj⟩
    have he := (congrArg norm (hAll j t z)).symm
    exact he.le.trans ((ContinuousMap.norm_coe_le_norm (U j t) z).trans
      ((ContinuousMap.norm_coe_le_norm (U j) t).trans ((hR j).choose_spec.1.trans
        (mul_le_mul_of_nonneg_left (max_le (hU j) (hV j)) (by positivity)))))
  let a (t : Θ) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨a₀ t,ha t⟩ (K+K) (fun x y => by
      refine (dist_triangle (a₀ t x) 0 (a₀ t y)).trans ?_
      simpa only [dist_zero_right,dist_zero_left] using add_le_add (hA_bound t x) (hA_bound t y))
  refine ⟨a,fun t => (BoundedContinuousFunction.norm_le (show 0 ≤ K by positivity)).mpr (hA_bound t),?_,hRep⟩
  intro x
  obtain ⟨j,hj⟩ := cover x
  let z : Icc (j : ℝ) ((j : ℝ)+1) := ⟨x,hj⟩
  have he : (fun t : Θ => a t x) = fun t => U j t z := funext fun t => (hAll j t z).symm
  rw [he]
  exact (continuous_eval_const z).comp (U j).continuous

end DufetelleMath.Analysis
