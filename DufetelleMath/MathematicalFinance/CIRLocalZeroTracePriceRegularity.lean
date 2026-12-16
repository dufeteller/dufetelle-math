import DufetelleMath.MathematicalFinance.CIRPriceEvolutionGraphRegularity
import DufetelleMath.MathematicalFinance.CIRPhysicalBochnerFluxIncrement
import DufetelleMath.MathematicalFinance.CIRPhysicalPriceIncrement

/-! First price regularity in the zero-trace physical local CIR evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalZeroTraceRegularityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalZeroTraceRegularityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirLocalZeroTraceRegularityFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)

/-- A local physical evolution driven by a normalized flux pair has a weak
price derivative in the same zero-trace graph. The six coefficient
increments are measured in essential supremum, and the data increment
in its Bochner flux-pair norm. -/
theorem exists_cirLocalEvolutionZeroTracePriceDerivative_of_fluxIncrement
    (a D c L σ q : ℝ → B) (hL : Continuous L) (hσ : Continuous σ) (M Λ : ℝ≥0)
    (hM : ∀ᵐ t ∂τ, ‖(a t,D t,c t)‖ ≤ M ∧ ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M)
    (hInc : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᵐ t ∂τ,
      ∀ b ∈ ({a t,D t,c t,L t,σ t,q t} : Set B),
        ‖cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d heavy b-b‖ ≤ Λ*d)
    (f : Lp (H × H) 2 τ) (Cdata : ℝ)
    (hf : ∀ᶠ d : ℝ in 𝓝[>] 0, ‖(cirPriceShiftFluxPair hν hr j d heavy).compLpL 2 τ f-f‖ ≤ Cdata*d) :
    let A (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
      cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t)
    let η : ∀ᵐ t ∂τ, ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M := hM.mono fun _ ht => ht.2
    let F := cirBochnerPhysicalFluxSource hν hr j heavy L σ hL hσ M η f
    let K := cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
      (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) ((M : ℝ)+1)*((Λ : ℝ)+1)*Real.exp (1/2)
    let C₁ := cirPhysicalFluxPairSourceBound hν hr j heavy (M+1)
    let C₂ := ‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*((Λ : ℝ)+1)+
      ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*Λ
    ∀ (hA : AEStronglyMeasurable A τ) (C : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C)
      (g : zeroTraceTimeGraph (μ := τ) J 0) (_hg : zeroTraceEvolutionOperator J A hA C hC g = F)
      (E : ℝ) (_hE : 0 ≤ E) (_hG : ∀ u, ‖u‖ ≤ E*‖zeroTraceEvolutionOperator J A hA C hC u‖),
    ∃ v : zeroTraceTimeGraph (μ := τ) J 0, ‖v‖ ≤ E*((C₁ : ℝ)*Cdata+C₂*‖f‖+K*‖g.val.1‖) ∧
      ∀ φ : cirInteriorTests,
        (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ v.val.1 =
          (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ g.val.1 := by
  intro A η F K C₁ C₂ hA C hC g hg E hE hG
  have hK₀ : 0 ≤ K := by
    have hc := cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j heavy
      (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) (show 0 ≤ (M : ℝ)+1 by positivity)
    dsimp only [K]
    positivity
  have hδ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left]
      with d h₀ h₁
    exact ⟨h₀,h₁.le⟩
  have hComm : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᵐ t ∂τ,
      ‖(A t).comp (cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy)-
        (cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).comp (A t)‖ ≤ K*d := by
    filter_upwards [hInc,hδ] with d hd hsmall
    filter_upwards [hd,hM] with t ht hm
    have hAbs : |d| = d := abs_of_pos hsmall.1
    exact (norm_cirLocalSpatialForm_priceCommutator_le_of_increment hν hr ξ j d heavy
      (a t) (D t) (c t) (L t) (σ t) (q t) M.coe_nonneg Λ.coe_nonneg (hAbs.symm ▸ hsmall.2)
      hm.1 hm.2.1 (by simpa only [hAbs] using ht)).trans_eq (by rw [hAbs])
  have hSource : ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖(cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).compLpL 2 τ F-F‖ ≤
        ((C₁ : ℝ)*Cdata+C₂*‖f‖)*d := by
    filter_upwards [hInc,hδ,hf] with d hd hsmall hf₀
    have hAbs : |d| = d := abs_of_pos hsmall.1
    have hScores : ∀ᵐ t ∂τ,
        let P := cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d heavy
        ‖P (L t)-L t‖ ≤ Λ*|d| ∧ ‖P (σ t)-σ t‖ ≤ Λ*|d| := by
      filter_upwards [hd] with t ht
      rw [hAbs]
      exact ⟨ht (L t) (by simp),ht (σ t) (by simp)⟩
    have hB := norm_cirBochnerPhysicalFluxSource_priceShift_sub_le hν hr j heavy L σ hL hσ M Λ η f d
      (hAbs.symm ▸ hsmall.2) hScores
    change ‖(cirClosedEnergyGraph_priceShiftDual hν hr j d heavy).compLpL 2 τ F-F‖ ≤
      (C₁ : ℝ)*‖(cirPriceShiftFluxPair hν hr j d heavy).compLpL 2 τ f-f‖+C₂ * |d| * ‖f‖ at hB
    refine hB.trans ((add_le_add (mul_le_mul_of_nonneg_left hf₀ C₁.coe_nonneg) le_rfl).trans_eq ?_)
    rw [hAbs]
    ring
  exact exists_cirEvolutionZeroTracePriceDerivative hν hr j heavy A hA C hC g hE hK₀ hG hComm
    (by rwa [hg])

end

end DufetelleMath.MathematicalFinance
