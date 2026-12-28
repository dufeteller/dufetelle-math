/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCurrentScalarBounds

/-! Bounded representatives of both perturbed current coefficients on each light band. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem currentBoundedClass {α : Type} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (h : ∀ z, |f z| ≤ K) :
    ∃ B : Lp ℝ ⊤ μ, ‖B‖ ≤ K ∧ ∀ᵐ z ∂μ, B z = f z := by
  have hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ K := ae_of_all _ fun z => h z
  have hm := memLp_top_of_bound hf.aestronglyMeasurable K hb
  refine ⟨hm.toLp f,?_,hm.coeFn_toLp⟩
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _),← ENNReal.toReal_ofReal hK]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (hm.coeFn_toLp.mono fun z hz => by rw [hz]; exact h z))

variable {ν rate : ℝ} (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "P" => (ℝ → ℝ)
local notation "D" => (ℝ × ℝ → ℝ)

/-- The reference data, full scalar profiles and first price derivatives
need a single pointwise bound. The multiplier size is a separate input. -/
theorem exists_cirJointIncrementClasses {a M δ : ℝ} {q c d w w' p p' : P} {b e k l : D}
    (mq : Measurable q) (mc : Measurable c) (md : Measurable d)
    (mw : Measurable w) (mw' : Measurable w') (mp : Measurable p) (mp' : Measurable p')
    (mb : Measurable b) (me : Measurable e) (mk : Measurable k) (ml : Measurable l)
    (ha : |a| ≤ M)
    (hM : ∀ x, |a/2*(1+q x)| ≤ M ∧ |c x| ≤ M ∧ |d x| ≤ M ∧
      |w x| ≤ M ∧ |w' x| ≤ M ∧ |p x| ≤ M ∧ |p' x| ≤ M)
    (hδ : ∀ z, |b z| ≤ δ ∧ |e z| ≤ δ ∧ |k z| ≤ δ ∧ |l z| ≤ δ) :
    ∃ A B₀ C D₀ : B, ‖A‖ ≤ 3*M^2*δ ∧ ‖B₀‖ ≤ 3*M^2*δ ∧
      ‖C‖ ≤ 3*M^2*δ ∧ ‖D₀‖ ≤ 3*M^2*δ ∧
      IsCIRJointIncrement (ν := ν) (rate := rate) j a q c d w w' p p' b e k l A B₀ C D₀ := by
  let K := 3*M^2*δ
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hδ (0,0)).1
    unfold K
    positivity
  have hhalf : |a/2| ≤ M := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [ha,abs_nonneg a]
  have h (z : ℝ × ℝ) :
      |a*(b z*w z.1)| ≤ K ∧
      |a/2*(1+q z.1)*(b z*w z.1)+a/2*(b z*w' z.1+e z*w z.1)| ≤ K ∧
      |c z.1*(k z*p z.1)| ≤ K ∧
      |c z.1*(k z*p' z.1+l z*p z.1)+d z.1*(k z*p z.1)| ≤ K := by
    obtain ⟨hq,hc,hd,hw,hw',hp,hp'⟩ := hM z.1
    obtain ⟨hb,he,hk,hl⟩ := hδ z
    have h₀ := cirJointCurrentScalarBounds hc hd hp hp' hk hl
    exact ⟨(cirJointCurrentScalarBounds ha hq hw hw' hb he).1,
      (cirJointCurrentScalarBounds hhalf hq hw hw' hb he).2.1,h₀.1,h₀.2.2⟩
  obtain ⟨A,hA,eA⟩ := currentBoundedClass μ (fun z => a*(b z*w z.1))
    (by fun_prop) hK (fun z => (h z).1)
  obtain ⟨B₀,hB,eB⟩ := currentBoundedClass μ
    (fun z => a/2*(1+q z.1)*(b z*w z.1)+a/2*(b z*w' z.1+e z*w z.1))
    (by fun_prop) hK (fun z => (h z).2.1)
  obtain ⟨C,hC,eC⟩ := currentBoundedClass μ (fun z => c z.1*(k z*p z.1))
    (by fun_prop) hK (fun z => (h z).2.2.1)
  obtain ⟨D₀,hD,eD⟩ := currentBoundedClass μ
    (fun z => c z.1*(k z*p' z.1+l z*p z.1)+d z.1*(k z*p z.1))
    (by fun_prop) hK (fun z => (h z).2.2.2)
  exact ⟨A,B₀,C,D₀,hA,hB,hC,hD,eA.and (eB.and (eC.and eD))⟩

end DufetelleMath.MathematicalFinance
