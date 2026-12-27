/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantStateGraph
import DufetelleMath.MathematicalFinance.CIRPriceMultiplier

/-! Time-continuous factor-constant tests for the physical mass. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Θ" => Icc (0 : ℝ) T
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "J[" f "]" => cirConstantPriceJet ν rate f (deriv f)
local notation "M" => cirConstantPriceJet ν rate (fun _ => 1) (fun _ => 1)

include hν hr in
private theorem mass_test_slice {B : ℝ} (f : ℝ → ℝ) (hs : ContDiff ℝ ∞ f)
    (hb : ∀ x, ‖f x‖ ≤ B ∧ ‖deriv f x‖ ≤ B) :
    ∃ u : V, u.val =ᵐ[μ] J[f] := by
  obtain ⟨u,hu,hx,hy⟩ := exists_cirClosedEnergyGraph_constant_one hν hr 0 false
  have hb₀ : ∀ x, ‖f x‖ ≤ B := fun x => (hb x).1
  have hb₁ : ∀ x, ‖deriv f x‖ ≤ B := fun x => (hb x).2
  refine ⟨cirClosedEnergyGraph_mulPrice hν hr 0 false f hs hb₀ hb₁ u,?_⟩
  refine (cirClosedEnergyGraph_mulPrice_ae hν hr 0 false f hs hb₀ hb₁ u).trans ?_
  filter_upwards [hu,Lp.coeFn_zero ℝ 2 μ] with z hz h0
  change S[0] u z = 1 at hz
  change (0 : Lp ℝ 2 μ) z = 0 at h0
  simp only [cirConstantPriceJet,hz,hx,hy,h0,mul_one,mul_zero,zero_add,mul_comm (deriv f z.1)]

omit [IsLocallyFiniteMeasure μ] in
private theorem mass_test_jet_bound (B : ℝ) (f g : ℝ → ℝ)
    (hf : ∀ x, ‖f x‖ ≤ B ∧ ‖deriv f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ B ∧ ‖deriv g x‖ ≤ B)
    (z : ℝ × ℝ) :
    ‖J[f] z - J[g] z‖^2 ≤ (B+B)^2 * ‖M z‖^2 := by
  have sq (x y : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : (x-y)^2 ≤ (B+B)^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (x-y)) ((norm_sub_le x y).trans (add_le_add hx hy)) 2
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have h₁ := sq _ _ (hf z.1).1 (hg z.1).1
  have h₂ := sq _ _ (hf z.1).2 (hg z.1).2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  let k := Real.sqrt (rate*z.2/ν)
  change (f z.1-g z.1)^2+(k*deriv f z.1-k*deriv g z.1)^2+(0-0 : ℝ)^2 ≤
     (B+B)^2*(1^2+(k*1)^2+0^2)
  simp only [mul_one,one_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero,add_zero]
  rw [← mul_sub,mul_pow,mul_add,mul_one,mul_comm ((B+B)^2) (k^2)]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

omit [IsLocallyFiniteMeasure μ] in
private theorem mass_test_jet_continuous (f : ℝ → ℝ → ℝ)
    (hf : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hd : ∀ x, ContinuousOn (fun t => deriv (f t) x) Θ) (z : ℝ × ℝ) :
    Continuous (fun t : Θ => J[f t.val] z) := by
  unfold cirConstantPriceJet
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuousOn_iff_continuous_domRestrict.mp (hf z.1)
  · exact continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp (hd z.1))
  · exact continuous_const

include hν hr in
private theorem continuous_mass_test (f : ℝ → ℝ → ℝ) (w : Θ → V)
    (hw : ∀ t : Θ, (w t).val =ᵐ[μ] J[f t.val]) {B : ℝ}
    (hb : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ B ∧ ‖deriv (f t) x‖ ≤ B)
    (hf : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hd : ∀ x, ContinuousOn (fun t => deriv (f t) x) Θ) :
    Continuous w := by
  let _ : IsFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)) :=
    cirPriceBandMeasure_finite 0
  have hm : MemLp M 2 μ := memLp_cirConstantPriceJet hν hr 0 false (memLp_const 1) (memLp_const 1)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply tendsto_subtype_rng.mpr
  refine tendsto_Lp_two_of_dominated_convergence (fun s => (w s).val) (w t).val
    (fun s => J[f s.val]) (fun z => (B+B)^2*‖M z‖^2) (fun s => (hw s).symm)
    (hm.norm.integrable_sq.const_mul _) ?_ ?_
  · exact Eventually.of_forall fun s => (hw t).mono fun z hz => by
      rw [hz]
      exact mass_test_jet_bound (ν := ν) (rate := rate) B _ _ (hb _ s.prop) (hb _ t.prop) z
  · exact (hw t).mono fun z hz => by
      rw [hz]
      exact (mass_test_jet_continuous (ν := ν) (rate := rate) f hf hd z).continuousAt

include hν hr in
/-- Uniformly bounded smooth price profiles with jointly bounded price
derivatives give continuous graph-valued tests under pointwise continuity
in time of both scalar coordinates. -/
theorem exists_cirMassTestCurve (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ)
    (hsmooth : ∀ t ∈ Θ, ContDiff ℝ ∞ (f t)) {B : ℝ}
    (hB : ∀ t ∈ Θ, ∀ x, ‖f t x‖ ≤ B ∧ ‖deriv (f t) x‖ ≤ B)
    (hf : ∀ x, ContinuousOn (fun t => f t x) Θ)
    (hd : ∀ x, ContinuousOn (fun t => deriv (f t) x) Θ) :
    ∃ w : ℝ → V, ContinuousOn w Θ ∧ ∀ t ∈ Θ,
      (∀ᵐ z ∂μ, S[0] (w t) z = f t z.1) ∧
      (∀ᵐ z ∂μ, S[1] (w t) z = deriv (f t) z.1 * Real.sqrt (rate*z.2/ν)) ∧
      S[2] (w t) = 0 := by
  have ex (t : Θ) := mass_test_slice hν hr (f t.val) (hsmooth t.val t.prop) (hB t.val t.prop)
  choose w hw using ex
  have hc := continuous_mass_test hν hr f w hw hB hf hd
  refine ⟨fun t => w (projIcc 0 T hT t), (hc.comp continuous_projIcc).continuousOn, ?_⟩
  intro t ht
  simp only [projIcc_of_mem hT ht]
  let a : Θ := ⟨t,ht⟩
  have hobs (i : Fin 3) : S[i] (w a) =ᵐ[μ] fun z => J[f t] z i := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    exact (P.coeFn_compLpL (w a).val).trans
      ((hw a).mono fun z hz => congrArg (fun u : E => u i) hz)
  refine ⟨hobs 0,?_,Lp.ext ((hobs 2).trans (Lp.coeFn_zero ℝ 2 μ).symm)⟩
  exact (hobs 1).mono fun z hz => hz.trans (mul_comm _ _)

end DufetelleMath.MathematicalFinance
