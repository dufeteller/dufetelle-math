import DufetelleMath.MathematicalFinance.CIRWeakPriceDifference
import Foundations.Analysis.GalerkinStrongConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The closed CIR energy graph gains a price derivative from bounded differences. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Bounded price differences in the physical CIR energy graph yield a
jet whose value is the weak horizontal derivative of the original state. -/
theorem exists_cirPriceDerivative_of_differenceBound {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    {C : ℝ}
    (h : ∀ᶠ d : ℝ in 𝓝[>] 0, ‖cirClosedEnergyGraph_priceShift hν hr j d heavy u-u‖ ≤ C*d) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let weight := cirEnergyDensity ν rate j heavy
    ∃ v : cirClosedEnergyGraph ν rate μ, ‖v‖ ≤ C ∧ ∀ φ : cirInteriorTests,
      (∫ z, S v z*(φ.val z/weight z) ∂μ) =
        ∫ z, S u z*((-fderiv ℝ φ.val z (1,0))/weight z) ∂μ := by
  intro μ S weight
  let V := ↥(cirClosedEnergyGraph ν rate μ)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let σ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μ))
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μ).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate μ))
  let P : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 (hε₀.eventually h)
  let d (n : ℕ) := ε (n+n₀)
  have hd (n : ℕ) : 0 < d n := hε _
  have hd₀ : Tendsto d atTop (𝓝[>] 0) := hε₀.comp (tendsto_add_atTop_nat _)
  let w (n : ℕ) : V := (d n)⁻¹ • (cirClosedEnergyGraph_priceShift hν hr j (d n) heavy u-u)
  have hw (n : ℕ) : ‖w n‖ ≤ C := by
    change ‖(d n)⁻¹ • (cirClosedEnergyGraph_priceShift hν hr j (d n) heavy u-u)‖ ≤ C
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hd n).le)]
    have hB := h₀ (n+n₀) (Nat.le_add_left n₀ n)
    exact (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (hd n).le)).trans_eq
      (by change (d n)⁻¹*(C*d n) = C; rw [mul_left_comm,inv_mul_cancel₀ (ne_of_gt (hd n)),mul_one])
  have hv := @exists_subseq_weak_of_norm_le V N I P σ w C hw
  obtain ⟨v,hvNorm,k,hk,hkLim⟩ := hv
  refine ⟨v,hvNorm,?_⟩
  intro φ
  let f (z : ℝ × ℝ) := φ.val z/weight z
  have hf : MemLp f 2 μ := memLp_cirInteriorTest_div_density hν hr j heavy φ
  let φLp := hf.toLp f
  let F : V →L[ℝ] ℝ := (innerSL ℝ φLp).comp S
  have hF (x : V) : F x = ∫ z, S x z*f z ∂μ := by
    change ⟪φLp,S x⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    change φLp z = f z at hz
    rw [Real.inner_apply,hz,mul_comm]
  have hS (n : ℕ) : S (w n) = (d n)⁻¹ • (cirPriceShiftLp hν hr j (d n) heavy (S u)-S u) := by
    change S ((d n)⁻¹ • (cirClosedEnergyGraph_priceShift hν hr j (d n) heavy u-u)) = _
    rw [map_smul,map_sub]
    congr 2
    exact Lp.ext ((cirClosedEnergyGraph_priceShift_component_ae hν hr j (d n) heavy 0 u).trans
      (cirPriceShiftLp_ae hν hr j (d n) heavy (S u)).symm)
  have ht : Tendsto (fun n => F (w n)) atTop
      (𝓝 (∫ z, S u z*((-fderiv ℝ φ.val z (1,0))/weight z) ∂μ)) := by
    refine ((tendsto_cirPriceShift_difference_pairing hν hr j heavy (S u) φ).comp hd₀).congr fun n => ?_
    rw [hF,hS]
    rfl
  exact (hF v).symm.trans (tendsto_nhds_unique (hkLim F) (ht.comp hk.tendsto_atTop))

end DufetelleMath.MathematicalFinance
