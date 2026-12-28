/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Exact diagonal and crossed flux defects between two calibrated states. -/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

/-- Relative change of the calibrated local variance from the input change,
price marginal change and factor moment change. -/
noncomputable def relativeCalibratedVarianceChange (k u w : ℝ) : ℝ := (1+k)*(1+u)/(1+w)-1

/-- The first-order calibrated variance change. -/
def linearCalibratedVarianceChange (k u w : ℝ) : ℝ := k+u-w

/-- The relative quotient multiplies the actual calibrated variance and
its crossed square root, without dividing by the crossed coefficient. -/
theorem calibratedVariance_and_cross_relativeChange {a q A a' q' A' γ : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hA : 0 < A) (hA' : 0 < A')
    (ha' : 0 ≤ a') (hq' : 0 ≤ q') :
    let d := relativeCalibratedVarianceChange ((a'-a)/a) ((q'-q)/q) ((A'-A)/A)
    let c := a*q/A
    let c' := a'*q'/A'
    0 ≤ 1+d ∧ c' = c*(1+d) ∧ γ * Real.sqrt c' = (γ * Real.sqrt c) * Real.sqrt (1+d) := by
  intro d c c'
  have ha₁ : 1+(a'-a)/a = a'/a := by field_simp; ring
  have hq₁ : 1+(q'-q)/q = q'/q := by field_simp; ring
  have hA₁ : 1+(A'-A)/A = A'/A := by field_simp; ring
  have hd : 1+d = (a'/a)*(q'/q)/(A'/A) := by
    simp only [d, relativeCalibratedVarianceChange, ha₁,hq₁,hA₁]
    ring
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have he : c' = c*(1+d) := by
    rw [hd]
    dsimp only [c,c']
    field_simp
  refine ⟨?_,he,?_⟩
  · rw [hd]
    positivity
  · rw [he,Real.sqrt_mul hc,mul_assoc]

/-- The quotient remainder is exact on the whole positive denominator range. -/
theorem relativeCalibratedVarianceChange_sub_linear (k u w : ℝ) (hw : 1 + w ≠ 0) :
    relativeCalibratedVarianceChange k u w - linearCalibratedVarianceChange k u w =
      (k-w)*(u-w)/(1+w) := by
  unfold relativeCalibratedVarianceChange linearCalibratedVarianceChange
  field_simp
  ring

/-- Rationalization gives the exact second-order term from the square root,
including the limiting case of a zero perturbed variance. -/
theorem sqrt_varianceChange_sub_linear {d z : ℝ} (hd : 0 ≤ 1+d) :
    Real.sqrt (1+d) - 1 - z/2 = (d-z)/2 - d^2/(2*(1+Real.sqrt (1+d))^2) := by
  let s := Real.sqrt (1+d)
  have hs : s^2 = 1+d := Real.sq_sqrt hd
  have hf : 0 < 1+s := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  have h : s-1 = d/(1+s) := (eq_div_iff hf.ne').mpr (by nlinarith only [hs])
  have h₂ : (s-1)^2 = d^2/(1+s)^2 := by rw [h, div_pow]
  have he : d^2/(2*(1+s)^2) = (s-1)^2 / 2 := by
    rw [h₂]
    field_simp
  change s-1-z/2 = (d-z)/2 - d^2/(2*(1+s)^2)
  rw [he]
  nlinarith only [hs]

/-- The square-root remainder needs only the linear remainder and the
square of the total relative variance change. -/
theorem abs_sqrt_varianceChange_sub_linear_le {d z : ℝ} (hd : 0 ≤ 1+d) :
    |Real.sqrt (1+d) - 1 - z/2| ≤ |d-z|/2 + d^2/2 := by
  rw [sqrt_varianceChange_sub_linear hd]
  have hs : 0 ≤ Real.sqrt (1+d) := Real.sqrt_nonneg _
  have hsq : 1 ≤ (1+Real.sqrt (1+d))^2 := by nlinarith only [hs,sq_nonneg (Real.sqrt (1+d))]
  have hd0 : 0 ≤ d^2/(2*(1+Real.sqrt (1+d))^2) := by positivity
  calc
    _ ≤ |(d-z)/2| + |d^2/(2*(1+Real.sqrt (1+d))^2)| := abs_sub _ _
    _ = |d-z|/2 + d^2/(2*(1+Real.sqrt (1+d))^2) := by
      rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),abs_of_nonneg hd0]
    _ ≤ _ := add_le_add (le_refl _) (div_le_div_of_nonneg_left (sq_nonneg d) zero_lt_two
      (by nlinarith only [hsq]))

/-- The relative square-root change has magnitude at most the relative
variance change on the positive physical range. -/
theorem abs_sqrt_varianceChange_sub_one_le {d : ℝ} (hd : 0 ≤ 1+d) :
    |Real.sqrt (1+d)-1| ≤ |d| := by
  let s := Real.sqrt (1+d)
  have hs : s^2 = 1+d := Real.sq_sqrt hd
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hf : 0 < 1+s := add_pos_of_pos_of_nonneg zero_lt_one hs₀
  have h : s-1 = d/(1+s) := (eq_div_iff hf.ne').mpr (by nlinarith only [hs])
  change |s-1| ≤ |d|
  rw [h,abs_div,abs_of_pos hf]
  exact div_le_self (abs_nonneg _) (by linarith)

/-- Exact diagonal and crossed remainders after the linearized weak flux
has been removed from a calibrated pair. The density can be signed. -/
theorem calibratedMarkedFlux_defects (p Δ d z c C : ℝ) :
    c*(1+d)*(p+Δ)-c*p-c*(Δ+p*z) = c*(p*(d-z)+Δ*d) ∧
    C*Real.sqrt (1+d)*(p+Δ)-C*p-C*(Δ+p*z/2) =
      C*(p*(Real.sqrt (1+d)-1-z/2)+Δ*(Real.sqrt (1+d)-1)) := by
  constructor <;> ring

/-- The weak flux residual decomposes into the exact linear pairing and
the two nonlinear defects, summed over a finite family of marked lines. -/
theorem calibratedWeakFlux_difference_eq_linear_and_defects
    {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] (μ : I → Measure Ω)
    (p delta d linear diagonal crossed : I → Ω → ℝ)
    (hlinear : ∀ i, Integrable (fun x => diagonal i x*(delta i x+p i x*linear i x) +
      crossed i x*(delta i x+p i x*linear i x/2)) (μ i))
    (hdefect : ∀ i, Integrable (fun x => diagonal i x *
        (p i x*(d i x-linear i x)+delta i x*d i x) + crossed i x *
        (p i x*(Real.sqrt (1+d i x)-1-linear i x/2)+delta i x*(Real.sqrt (1+d i x)-1))) (μ i)) :
    (∑ i, ∫ x, diagonal i x * ((1+d i x)*(p i x+delta i x)-p i x) +
        crossed i x * (Real.sqrt (1+d i x)*(p i x+delta i x)-p i x) ∂(μ i)) =
      (∑ i, ∫ x, diagonal i x*(delta i x+p i x*linear i x) +
        crossed i x*(delta i x+p i x*linear i x/2) ∂(μ i)) +
      (∑ i, ∫ x, diagonal i x*(p i x*(d i x-linear i x)+delta i x*d i x) +
        crossed i x*(p i x*(Real.sqrt (1+d i x)-1-linear i x/2)+
          delta i x*(Real.sqrt (1+d i x)-1)) ∂(μ i)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (hlinear i) (hdefect i)]
  apply integral_congr_ae
  filter_upwards [] with x
  change _ = (diagonal i x*(delta i x+p i x*linear i x) +
        crossed i x*(delta i x+p i x*linear i x/2)) + _
  ring

/-- Weak dual price identity for two calibrated laws. The tested weak
balance includes time, factor, trace and marking terms in `common`.
`linearPair` subtracts the state-only linearizations of the two horizontal
fluxes from that balance, and `sourcePair` is the direct market variation. -/
theorem calibratedWeakPrice_defect_eq
    {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] (μ : I → Measure Ω)
    (p delta k u w diagonal crossed : I → Ω → ℝ)
    (common referencePrice bumpedPrice : ℝ)
    (hState : ∀ i, Integrable (fun x => diagonal i x*(delta i x+p i x*(u i x-w i x)) +
      crossed i x*(delta i x+p i x*(u i x-w i x)/2)) (μ i))
    (hSource : ∀ i, Integrable (fun x => diagonal i x*p i x*k i x + crossed i x*p i x*k i x/2) (μ i))
    (hDefect : ∀ i, Integrable (fun x =>
      let d := relativeCalibratedVarianceChange (k i x) (u i x) (w i x)
      let z := linearCalibratedVarianceChange (k i x) (u i x) (w i x)
      diagonal i x*(p i x*(d-z)+delta i x*d) +
        crossed i x*(p i x*(Real.sqrt (1+d)-1-z/2)+delta i x*(Real.sqrt (1+d)-1))) (μ i))
    (hWeak : common = ∑ i, ∫ x,
      let d := relativeCalibratedVarianceChange (k i x) (u i x) (w i x)
      diagonal i x*((1+d)*(p i x+delta i x)-p i x) +
        crossed i x*(Real.sqrt (1+d)*(p i x+delta i x)-p i x) ∂(μ i)) :
    let sourcePair := ∑ i, ∫ x, diagonal i x*p i x*k i x + crossed i x*p i x*k i x/2 ∂(μ i)
    let linearPair := common - ∑ i, ∫ x,
      diagonal i x*(delta i x+p i x*(u i x-w i x)) + crossed i x*(delta i x+p i x*(u i x-w i x)/2) ∂(μ i)
    bumpedPrice - referencePrice - sourcePair = (bumpedPrice-referencePrice-linearPair) + ∑ i, ∫ x,
      let d := relativeCalibratedVarianceChange (k i x) (u i x) (w i x)
      let z := linearCalibratedVarianceChange (k i x) (u i x) (w i x)
      diagonal i x*(p i x*(d-z)+delta i x*d) +
        crossed i x*(p i x*(Real.sqrt (1+d)-1-z/2)+delta i x*(Real.sqrt (1+d)-1)) ∂(μ i) := by
  intro sourcePair linearPair
  let d := fun i x => relativeCalibratedVarianceChange (k i x) (u i x) (w i x)
  let z := fun i x => linearCalibratedVarianceChange (k i x) (u i x) (w i x)
  let state := fun i x => diagonal i x*(delta i x+p i x*(u i x-w i x)) +
    crossed i x*(delta i x+p i x*(u i x-w i x)/2)
  let source := fun i x => diagonal i x*p i x*k i x + crossed i x*p i x*k i x/2
  have he (i : I) :
      (fun x => diagonal i x*(delta i x+p i x*z i x) + crossed i x*(delta i x+p i x*z i x/2)) =
      fun x => state i x + source i x := by
    funext x
    dsimp only [state,source,z,linearCalibratedVarianceChange]
    ring
  have hi (i : I) : Integrable (fun x => diagonal i x*(delta i x+p i x*z i x) +
      crossed i x*(delta i x+p i x*z i x/2)) (μ i) := by
    rw [he]
    exact (hState i).add (hSource i)
  have h := hWeak.trans (calibratedWeakFlux_difference_eq_linear_and_defects μ p delta d z diagonal crossed hi hDefect)
  have hLin : (∑ i, ∫ x, diagonal i x*(delta i x+p i x*z i x) +
        crossed i x*(delta i x+p i x*z i x/2) ∂(μ i)) =
      (∑ i, ∫ x, state i x ∂(μ i)) + ∑ i, ∫ x, source i x ∂(μ i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he i, integral_add (hState i) (hSource i)]
  rw [hLin] at h
  dsimp only [sourcePair,linearPair]
  change bumpedPrice - referencePrice - (∑ i, ∫ x, source i x ∂(μ i)) =
    bumpedPrice - referencePrice - (common - ∑ i, ∫ x, state i x ∂(μ i)) + _
  linarith only [h]

end DufetelleMath.MathematicalFinance
