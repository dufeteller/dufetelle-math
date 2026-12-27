/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedTimeBound
import DufetelleMath.MathematicalFinance.CIRPerturbedGenerator

/-! Linear growth of the perturbed generator envelope without any price moment. -/

open MeasureTheory Set
set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {X : Type} {y f g : X → ℝ}

private def Growth (y f : X → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |f z| ≤ K * (1 + |y z|)

private theorem Growth.factor (y : X → ℝ) : Growth y y :=
  ⟨1,zero_le_one,fun z => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one⟩

private theorem Growth.const (a : ℝ) : Growth y (fun _ => a) :=
  ⟨|a|,abs_nonneg _,fun _ => le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg _))⟩

private theorem Growth.add (hf : Growth y f) (hg : Growth y g) :
    Growth y (fun z => f z + g z) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  exact ⟨A+B,add_nonneg hA hB,fun z => by rw [add_mul]
                                          exact (abs_add_le _ _).trans (add_le_add (hf z) (hg z))⟩

private theorem Growth.mul [MeasurableSpace X] (hf : Growth y f) (hg : IsCIRBoundedMultiplier g) :
    Growth y (fun z => f z * g z) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg.2
  refine ⟨A*B,mul_nonneg hA hB,fun z => ?_⟩
  rw [abs_mul,mul_right_comm A]
  exact mul_le_mul (hf z) (hg z) (abs_nonneg _) (by positivity)

private theorem Growth.left [MeasurableSpace X] (hf : Growth y f) (hg : IsCIRBoundedMultiplier g) :
    Growth y (fun z => g z * f z) := by
  simp only [mul_comm (g _)]
  exact hf.mul hg

private theorem Growth.absVal (hf : Growth y f) : Growth y (fun z => |f z|) := by
  unfold Growth
  simp only [abs_abs]
  exact hf

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {n : ℕ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "H" => (Θ × Z)
local notation "Dir" => (cirJointVarianceDirections T n : Type)

/-- The four growth bounds are simultaneous over the whole initial interval.
The bound may depend on the directions but not on the price coordinate. -/
theorem exists_cirPerturbedEnvelopeGrowth (ν rate a ξ : ℝ)
    {c : ℝ → ℝ → ℝ} {w p : U → ℝ} (e : cirFactorDirections T × Dir × Dir)
    (hc : IsCIRBoundedMultiplier (fun z : Z => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hp : IsCIRBoundedMultiplier p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Θ) (z : Z),
      cirPerturbedGeneratorEnvelope ν rate a ξ c w p e t z ≤ B*(1+|z.2|) := by
  let k := fun b : ℝ => IsCIRBoundedMultiplier.const (Ω := H) b
  have ht : Measurable (fun z : H => (z.1,z.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hy : Measurable (fun z : H => (z.1,z.2.2)) := measurable_fst.prodMk measurable_snd.snd
  have hC := (hc.comp ((measurable_subtype_coe.comp (measurable_fst (α := Θ) (β := Z))).prodMk
    measurable_snd.fst)).add ((k (ξ * Real.sqrt (a*rate/ν))).mul
      (isCIRBoundedMultiplier_jointDirection e.2.2))
  have hs := (k 1).add ((isCIRBoundedMultiplier_factorDirectionE e.1).comp hy)
  have hv := (k 1).add (isCIRBoundedMultiplier_jointDirection e.2.1)
  have hz := Growth.factor (fun z : H => z.2.2)
  have hV := (((((hz.left (k rate)).mul (k ν⁻¹)).left (k a)).mul
    ((k 1).add (hw.comp ht))).mul hv)
  have hX := (((hz.left hC).mul ((k 1).add (hp.comp ht))).mul hs).mul hv.sqrt
  have hB := (((Growth.const ν).add ((hz.left (k rate)).left (k (-1)))).left
    (k (ξ^2/2))).add (((Growth.const 1).add hz).mul
      ((isCIRBoundedMultiplier_factorDirectionB e.1).comp hy))
  have hY := (hz.left (k (ξ^2))).mul (hs.mul hs)
  have h := ((hV.absVal.add hX.absVal).add hB.absVal).add hY.absVal
  obtain ⟨B,hB',h⟩ := h
  refine ⟨B,hB',fun t z => ?_⟩
  have H₀ := (le_abs_self _).trans (h (t,z))
  simpa only [cirPerturbedGeneratorEnvelope,cirGeneratorEnvelope,cirMarkedPriceVariance,
    cirMarketPriceVariance,cirPerturbedMarketCovariance,cirPerturbedFactorDrift,
    cirPerturbedFactorVariance,div_eq_mul_inv,neg_one_mul,sub_eq_add_neg,pow_two,Function.comp_apply] using! H₀

end DufetelleMath.MathematicalFinance
