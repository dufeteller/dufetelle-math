/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorProbeBound
import DufetelleMath.MathematicalFinance.CIRPerturbedEnvelopeGrowth

/-! Compact tests of the factor with a removable price cutoff under the
physical perturbed generator. -/

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open private factorProbe_bound from DufetelleMath.MathematicalFinance.CIRFactorProbeBound

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {k : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Dr[" ν "," rate "," ξ "," e "]" =>
  cirPerturbedFactorDrift ν rate ξ (cirFactorDirectionB e.1)
local notation "Va[" ξ "," e "]" =>
  cirPerturbedFactorVariance ξ (cirFactorDirectionE e.1)

private theorem test_weight {f : ℝ → ℝ} (hf : Continuous f) (cf : HasCompactSupport f)
    {K : ℝ} (_hK : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y v : ℝ, |v| ≤ K*(1+|y|) → |v*f y| ≤ L := by
  let g (y : ℝ) := K*(1+|y|)
  have hg : Continuous g := continuous_const.mul (continuous_const.add continuous_id.abs)
  obtain ⟨L,hL⟩ := (cf.mul_left (f := g)).exists_bound_of_continuous (hg.mul hf)
  refine ⟨L,(norm_nonneg _).trans (hL 0),fun y v hv => ?_⟩
  have hh := hL y
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg ((abs_nonneg v).trans hv)] at hh
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans hh

private theorem perturb_probe_bound {v c β d K L b p r f u j g : ℝ}
    (hv : |v/2*f| ≤ L) (hc : |c*u| ≤ L) (hp : |p| ≤ K) (hr : |r| ≤ K)
    (hw : β*u+d/2*j ≤ b) (hg : 0 ≤ g) (hg' : g ≤ 1) (hb : 0 ≤ b) :
    v/2*(r*f-p*f) + c*(p*u) + β*(g*u) + d/2*(g*j) ≤ b + (1*2*L+1*L)*K := by
  have h := factorProbe_bound (d := 1) zero_le_one (x := 1) (v := 1)
    (show |(1:ℝ)| ≤ 1 by norm_num) (show |(1:ℝ)| ≤ 1 by norm_num)
    hp hr hv hc hw hg hg' hb
  linarith only [h]

private theorem envelope_pair {v c β d R : ℝ}
    (h : cirGeneratorEnvelope v c β d ≤ R) : |v/2| ≤ R ∧ |c| ≤ R := by
  unfold cirGeneratorEnvelope at h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor <;> linarith only [h, abs_nonneg v,abs_nonneg c, abs_nonneg β, abs_nonneg d]

theorem exists_cirPerturbedFactorProbes (ν rate a ξ : ℝ)
    {c : ℝ → ℝ → ℝ} {w p : Θ × ℝ → ℝ} (e : Param)
    (hc : IsCIRBoundedMultiplier (fun z : State => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp : IsCIRBoundedMultiplier p)
    {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hG : ∀ (t : Θ) (y : ℝ), 0 ≤ y →
      Dr[ν,rate,ξ,e] t y * deriv f y + Va[ξ,e] t y / 2 * deriv (deriv f) y ≤ b) :
    ∃ (v : ℕ → State → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ n, IsCIRGeneratorTest (v n)) ∧
      (∀ n z, |v n z| ≤ |f z.2|) ∧ (∀ z, ∀ᶠ n in atTop, v n z = f z.2) ∧
      ∀ n t z, 0 ≤ z.2 → cirPerturbedSpatialGenerator ν rate a ξ c w p e t (v n) z ≤
        b + L/((n:ℝ)+1) := by
  obtain ⟨g,D,hD,hg,hbnd,hlim⟩ := exists_cirPricePlateaus
  obtain ⟨K,hK,hen⟩ := exists_cirPerturbedEnvelopeGrowth ν rate a ξ e hc hw hp
  obtain ⟨U,hU,hu⟩ := test_weight hf.continuous cf hK
  obtain ⟨J,_,hj⟩ := test_weight (contDiff_infty_iff_deriv.mp hf).2.continuous cf.deriv hK
  let L := max U J
  have hL : 0 ≤ L := hU.trans (le_max_left _ _)
  let v (n : ℕ) (z : State) := g n z.1 * f z.2
  have ht (n : ℕ) := cirFactorProbe (hg n).1 (hg n).2 hf cf
  refine ⟨v,(1*2*L+1*L)*D,by positivity,fun n => (ht n).1,?_,?_,?_⟩
  · intro n z
    unfold v
    rw [abs_mul, abs_of_nonneg (hbnd n z.1).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbnd n z.1).2.1
  · intro z
    exact (hlim z.1).mono fun n hn => by simp only [v, hn, one_mul]
  intro n t z hz
  obtain ⟨h₁,h₂⟩ := envelope_pair (hen t z)
  have hc₁ := (hu z.2 _ h₁).trans (le_max_left U J)
  have hc₂ := (hj z.2 _ h₂).trans (le_max_right U J)
  obtain ⟨hg₀,hg₁,hg₂,hg₃⟩ := hbnd n z.1
  have hv := (ht n).1
  have H := (hg n).1
  have hp : cirPricePartial (v n) = fun z => deriv (g n) z.1 * f z.2 := by
    funext w
    exact (hv.price_slice w.1 w.2).unique
      ((H.differentiable (by simp) w.1).hasDerivAt.mul_const (f w.2))
  have hy : cirFactorPartial (v n) = fun z => g n z.1 * deriv f z.2 := by
    funext w
    exact (hv.factor_slice w.1 w.2).unique
      ((hf.differentiable (by simp) w.2).hasDerivAt.const_mul (g n w.1))
  have hdg := ((contDiff_infty_iff_deriv.mp H).2.differentiable (by simp) z.1).hasDerivAt
  have hdf := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) z.2).hasDerivAt
  have hp' := hv.price.price_slice z.1 z.2
  have hxy := hv.price.factor_slice z.1 z.2
  have hy' := hv.factor.factor_slice z.1 z.2
  rw [hp] at hp' hxy
  rw [hy] at hy'
  unfold cirPerturbedSpatialGenerator
  rw [hp,hy,hp'.unique (hdg.mul_const (f z.2)),hy'.unique (hdf.const_mul (g n z.1)),
    hxy.unique ((hf.differentiable (by simp) z.2).hasDerivAt.const_mul (deriv (g n) z.1))]
  rw [mul_div_assoc _ D]
  exact perturb_probe_bound hc₁ hc₂ hg₂ hg₃ (hG t z.2 hz) hg₀ hg₁ hb

end DufetelleMath.MathematicalFinance
