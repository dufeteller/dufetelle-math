/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeakPriceDifference
import Foundations.Analysis.BochnerWeakDerivativeExtraction
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! One weak price derivative in the Bochner CIR graph from bounded differences. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The distributional state test in the weighted energy space. -/
noncomputable def cirPriceValueTest {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (v : cirInteriorTests) : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_cirInteriorTest_div_density hν hr j heavy v).toLp
    (fun z => v.val z/cirEnergyDensity ν rate j heavy z))).comp
    (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0)

/-- The corresponding weak price derivative test, using the opposite
derivative on the compact test profile. -/
noncomputable def cirPriceWeakDerivativeTest {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (v : cirInteriorTests) : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ :=
  (innerSL ℝ ((memLp_cirInteriorTest_neg_priceDerivative_div_density hν hr j heavy v).toLp
    (fun z => (-fderiv ℝ v.val z (1,0))/cirEnergyDensity ν rate j heavy z))).comp
    (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0)

/-- The scalar test pairing is the physical weighted integral against the state. -/
theorem cirPriceTest_integral {ν rate : ℝ} (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 μ)
    (u : cirClosedEnergyGraph ν rate μ) :
    (innerSL ℝ (hf.toLp f)).comp (cirClosedEnergyGraph_component ν rate μ 0) u =
      ∫ z, cirClosedEnergyGraph_component ν rate μ 0 u z*f z ∂μ := by
  let S := cirClosedEnergyGraph_component ν rate μ 0
  change ⟪hf.toLp f,S u⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [Real.inner_apply,hz,mul_comm]

/-- Bounded time-L² spatial difference quotients yield a derivative in
that same Bochner graph. Its scalar distributional identities hold as
Bochner classes of time for every compact interior test. -/
theorem exists_cirBochnerPriceDerivative_of_differenceBound {ν rate T : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let μ := cirEnergyMeasure ν rate j heavy
    let τ := volume.restrict (Ioc 0 T)
    let V := ↥(cirClosedEnergyGraph ν rate μ)
    ∀ (u : Lp V 2 τ) (C : ℝ),
      (∀ᶠ d : ℝ in 𝓝[>] 0,
        ‖(cirClosedEnergyGraph_priceShift hν hr j d heavy).compLpL 2 τ u-u‖ ≤ C*d) →
      ∃ v : Lp V 2 τ, ‖v‖ ≤ C ∧ ∀ φ : cirInteriorTests,
        (cirPriceValueTest hν hr j heavy φ).compLpL 2 τ v =
          (cirPriceWeakDerivativeTest hν hr j heavy φ).compLpL 2 τ u := by
  intro μ τ V u C h
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μ))
  let : SeparableSpace (Lp V 2 τ) := inferInstance
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μ).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μ))
  let P : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hε⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hε₀.eventually h)
  let d (n : ℕ) := ε (n+n₀)
  have hd (n : ℕ) : 0 < d n := hε _
  have hd₀ : Tendsto d atTop (𝓝[>] 0) := hε₀.comp (tendsto_add_atTop_nat _)
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let X (n : ℕ) := cirClosedEnergyGraph_priceShift hν hr j (d n) heavy
  let Q (n : ℕ) : V →L[ℝ] V := (d n)⁻¹ • (X n-ContinuousLinearMap.id ℝ V)
  have hQ (n : ℕ) : ‖(Q n).compLpL 2 τ u‖ ≤ C := by
    let W := (X n).compLpL 2 τ u
    have hEq : (Q n).compLpL 2 τ u = (d n)⁻¹ • (W-u) := by
      apply Lp.ext
      filter_upwards [(Q n).coeFn_compLpL u,(X n).coeFn_compLpL u,
        Lp.coeFn_smul (d n)⁻¹ (W-u),Lp.coeFn_sub W u] with t hq hx hs hsub
      change W t = _ at hx
      rw [hq,hs,Pi.smul_apply,hsub,Pi.sub_apply,hx]
      rfl
    rw [hEq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hd n).le)]
    have hB : ‖W-u‖ ≤ C*d n := h₀ (n+n₀) (Nat.le_add_left n₀ n)
    exact (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (hd n).le)).trans_eq (by
      rw [mul_left_comm,inv_mul_cancel₀ (ne_of_gt (hd n)),mul_one])
  let f := cirPriceValueTest hν hr j heavy
  let g := cirPriceWeakDerivativeTest hν hr j heavy
  have hTest (φ : cirInteriorTests) (x : V) :
      Tendsto (fun n => f φ (Q n x)) atTop (𝓝 (g φ x)) := by
    have e (n : ℕ) : S (Q n x) = (d n)⁻¹ • (cirPriceShiftLp hν hr j (d n) heavy (S x)-S x) := by
      change S ((d n)⁻¹ • (X n x-x)) = _
      rw [map_smul,map_sub]
      congr 2
      exact Lp.ext ((cirClosedEnergyGraph_priceShift_component_ae hν hr j (d n) heavy 0 x).trans
        (cirPriceShiftLp_ae hν hr j (d n) heavy (S x)).symm)
    have eF (y : V) : f φ y = ∫ z, S y z*(φ.val z/cirEnergyDensity ν rate j heavy z) ∂μ :=
      cirPriceTest_integral μ (memLp_cirInteriorTest_div_density hν hr j heavy φ) y
    have eG : g φ x = ∫ z, S x z*((-fderiv ℝ φ.val z (1,0))/cirEnergyDensity ν rate j heavy z) ∂μ :=
      cirPriceTest_integral μ (memLp_cirInteriorTest_neg_priceDerivative_div_density hν hr j heavy φ) x
    simp_rw [eF,eG,e]
    exact (tendsto_cirPriceShift_difference_pairing hν hr j heavy (S x) φ).comp hd₀
  exact exists_bochnerWeakLimit_with_test_coordinates Q u hQ f g hTest

end DufetelleMath.MathematicalFinance
