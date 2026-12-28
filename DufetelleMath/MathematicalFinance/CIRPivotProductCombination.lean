/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotSource

/-! Separate linearity of the order-zero physical pivot of a first-order product source. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private theorem coeLpCombination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a d : ℝ) (u v : Lp E 2 μ) :
    ∀ᵐ t ∂μ, (a • u + d • v : Lp E 2 μ) t = a • u t + d • v t := by
  filter_upwards [Lp.coeFn_add (a • u) (d • v),Lp.coeFn_smul a u,Lp.coeFn_smul d v]
    with t ht hu hv
  exact ht.trans (congrArg₂ (· + ·) hu hv)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ μ : Measure ℝ}
local notation "U" => (Lp (Lp ℝ 2 μ) 2 τ : Type)
local notation "V" => (Lp (Lp E 2 μ) 2 τ : Type _)

private theorem coeJetCombination (a d : ℝ) {v u r : ℕ → V}
    (he : ∀ k, r k = a • v k + d • u k) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, ∀ k, r k t x = a • v k t x + d • u k t x := by
  filter_upwards [ae_all_iff.mpr (fun k => coeLpCombination a d (v k) (u k))] with t ht
  apply ae_all_iff.mpr
  intro k
  rw [he k,ht k]
  exact coeLpCombination a d (v k t) (u k t)

private theorem scalarCombination {a d b c q : ℝ} (h : q = a • b + d • c) (u : E) :
    q • u = a • (b • u) + d • (c • u) := by
  rw [h,smul_eq_mul,smul_eq_mul,add_smul,mul_smul,mul_smul]

private theorem smulCombination (b a d : ℝ) (u v : E) :
    b • (a • u + d • v) = a • b • u + d • b • v := by
  rw [smul_add,smul_comm b a,smul_comm b d]

private theorem productCombination (a d : ℝ) (z w p : ℕ → U) (v u r : ℕ → V) (t x : ℝ)
    (he : ∀ i j, p i t x • r j t x = a • (z i t x • v j t x) + d • (w i t x • u j t x))
    (k : ℕ) :
    bochnerPriceJetProduct p r k t x =
      a • bochnerPriceJetProduct z v k t x + d • bochnerPriceJetProduct w u k t x := by
  simp only [bochnerPriceJetProduct,vectorPriceJetProduct,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i (k-i)]
  exact smulCombination _ _ _ _ _

private theorem sourceCombination (a d b c : ℝ) (u v w y : E) :
    b • (a • u + d • v) + c • (a • w + d • y) =
      a • (b • u + c • w) + d • (b • v + c • y) := by
  rw [smulCombination b,smulCombination c,smul_add a,smul_add d,add_add_add_comm]

end

variable {ν rate : ℝ} {hν : 1 < ν} {hr : 0 < rate} {heavy : Bool} {τ : Measure ℝ}
local notation "γ" => (gammaMeasure ν rate).withDensity
  (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "F[" j "]" => (Lp (Lp ℝ 2 γ) 2 ω[j] : Type)
local notation "P[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "X" => (∀ j : ℤ, ℕ → Lp F[j] 2 τ)
local notation "Y" => (∀ j : ℤ, ℕ → Lp P[j] 2 τ)
local notation "Z" => (∀ j : ℤ, ℕ → Lp (Lp ℝ 2 ω[j]) 2 τ)

variable {b c : ℕ → ℝ → ℝ → ℝ}

private theorem pivotCombination {z w p : Z} {v u r : X} {f g l : Y}
    (hf : IsCIRPivotSource hν hr heavy z v b c f)
    (hg : IsCIRPivotSource hν hr heavy w u b c g)
    (hl : IsCIRPivotSource hν hr heavy p r b c l)
    (a d : ℝ) (j : ℤ)
    (he : ∀ᵐ t ∂τ, ∀ᵐ x ∂ω[j], ∀ i k, p j i t x • r j k t x =
      a • (z j i t x • v j k t x) + d • (w j i t x • u j k t x)) :
    l j 0 = a • f j 0 + d • g j 0 := by
  apply Lp.ext
  filter_upwards [hf j,hg j,hl j,he,coeLpCombination a d (f j 0) (g j 0)]
    with t hf' hg' hl' he' ht
  rw [ht]
  apply (S[j]).injective
  rw [map_add,map_smul,map_smul]
  apply Lp.ext
  have hac : ω[j] ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le hf',hac.ae_le hg',hac.ae_le hl',he',
    coeLpCombination a d (S[j] (f j 0 t)) (S[j] (g j 0 t))]
    with x hx hy hz he'' hx'
  have h := productCombination a d (z j) (w j) (p j) (v j) (u j) (r j) t x he''
  rw [hz,hx',hx,hy,h 1,h 0]
  exact sourceCombination _ _ _ _ _ _ _ _

/-- The order-zero physical pivot depends linearly on the scalar jet. -/
theorem IsCIRPivotSource.linearCombination_left {z w p : Z} {v : X} {f g l : Y}
    (hf : IsCIRPivotSource hν hr heavy z v b c f)
    (hg : IsCIRPivotSource hν hr heavy w v b c g)
    (hl : IsCIRPivotSource hν hr heavy p v b c l)
    (a d : ℝ) (hp : ∀ j k, p j k = a • z j k + d • w j k) (j : ℤ) :
    l j 0 = a • f j 0 + d • g j 0 := by
  refine pivotCombination hf hg hl a d j ?_
  filter_upwards [coeJetCombination a d (hp j)] with t ht
  filter_upwards [ht] with x hx
  intro i k
  exact scalarCombination (hx i) (v j k t x)

/-- The order-zero physical pivot depends linearly on the state fibre jet. -/
theorem IsCIRPivotSource.linearCombination_right {z : Z} {v u r : X} {f g l : Y}
    (hf : IsCIRPivotSource hν hr heavy z v b c f)
    (hg : IsCIRPivotSource hν hr heavy z u b c g)
    (hl : IsCIRPivotSource hν hr heavy z r b c l)
    (a d : ℝ) (hr' : ∀ j k, r j k = a • v j k + d • u j k) (j : ℤ) :
    l j 0 = a • f j 0 + d • g j 0 := by
  refine pivotCombination hf hg hl a d j ?_
  filter_upwards [coeJetCombination a d (hr' j)] with t ht
  filter_upwards [ht] with x hx
  intro i k
  rw [hx k]
  exact smulCombination _ _ _ _ _

end DufetelleMath.MathematicalFinance
