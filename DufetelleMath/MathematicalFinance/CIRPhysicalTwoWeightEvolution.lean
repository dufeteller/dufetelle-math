import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalEvolution
import DufetelleMath.MathematicalFinance.CIRHeavyRankSourcePairing
import Foundations.Analysis.EvolutionHeavyLift

/-! Assemble the heavier local CIR evolution from a light solution. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTwoWeightGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTwoWeightGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirTwoWeightFormNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μt" => volume.restrict (Ioc 0 T)
local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "V₁" => (cirClosedEnergyGraph ν rate μ₁ : Type)
local notation "J₀" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₀ 0)
local notation "J₁" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₁ 0)

/-- The heavier local evolution is solved with the rank-one load computed
from a light solution. Its restriction is that light solution when the
base sources agree on divided tests and the local light operator is injective. -/
theorem exists_cirPhysicalHeavyEvolution_of_light
    (a₀ D₀ c₀ L₀ q₀ : ℝ → Lp ℝ ⊤ μ₀) (a₁ D₁ c₁ L₁ σ₁ q₁ : ℝ → Lp ℝ ⊤ μ₁) :
    let A₀ (t : ℝ) : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := cirLinearizedSpatialForm hν hr ξ j false (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t)
    let R₀ (t : ℝ) : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := cirPhysicalRankOneSource hν hr j false (a₀ t) (D₀ t) (c₀ t) (L₀ t)
    let A₁ (t : ℝ) : V₁ →L[ℝ] V₁ →L[ℝ] ℝ := cirLocalSpatialForm hν hr ξ j true (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
    let R₁ (t : ℝ) : V₀ →L[ℝ] V₁ →L[ℝ] ℝ := cirLightToHeavyPhysicalRankSource hν hr j (a₁ t) (D₁ t) (c₁ t) (L₁ t)
    let h : μ₀ ≤ (1 : ℝ≥0∞) • μ₁ := by rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top h
    ∀ (hA₀ : AEStronglyMeasurable A₀ μt) (hR₀ : AEStronglyMeasurable R₀ μt)
      (hA₁ : AEStronglyMeasurable A₁ μt) (hR₁ : AEStronglyMeasurable R₁ μt)
      (C₀ Cᵣ C₁ Cₕ : ℝ≥0) (hC₀ : ∀ᵐ t ∂μt, ‖A₀ t‖ ≤ C₀) (hCᵣ : ∀ᵐ t ∂μt, ‖R₀ t‖ ≤ Cᵣ)
      (hC₁ : ∀ᵐ t ∂μt, ‖A₁ t‖ ≤ C₁) (hCₕ : ∀ᵐ t ∂μt, ‖R₁ t‖ ≤ Cₕ),
    let hCL : ∀ᵐ t ∂μt, ‖(A₀+R₀) t‖ ≤ (C₀+Cᵣ : ℝ≥0) := by
      filter_upwards [hC₀,hCᵣ] with t h₀ hᵣ
      change ‖A₀ t+R₀ t‖ ≤ (C₀ : ℝ)+(Cᵣ : ℝ)
      exact (norm_add_le (A₀ t) (R₀ t)).trans (add_le_add h₀ hᵣ)
    ∀ (g₀ : zeroTraceTimeGraph (μ := μt) J₀ 0)
      (F₀ : Lp (V₀ →L[ℝ] ℝ) 2 μt) (F₁ : Lp (V₁ →L[ℝ] ℝ) 2 μt)
      (_hg₀ : zeroTraceEvolutionOperator J₀ A₀ hA₀ C₀ hC₀ g₀ = F₀)
      (E₁ : zeroTraceTimeGraph (μ := μt) J₁ 0 ≃L[ℝ] Lp (V₁ →L[ℝ] ℝ) 2 μt)
      (_hE₁ : E₁.toContinuousLinearMap = zeroTraceEvolutionOperator J₁ A₁ hA₁ C₁ hC₁)
      (_hInj : Function.Injective (zeroTraceEvolutionOperator J₀ (A₀+R₀) (hA₀.add hR₀) (C₀+Cᵣ) hCL)),
      (∀ᵐ t ∂μt, (a₁ t =ᵐ[μ₀] a₀ t) ∧ (D₁ t =ᵐ[μ₀] D₀ t) ∧ (c₁ t =ᵐ[μ₀] c₀ t) ∧
        (L₁ t =ᵐ[μ₀] L₀ t) ∧ (q₁ t =ᵐ[μ₀] q₀ t) ∧ (σ₁ t =ᵐ[μ₁] fun z => (1+z.2)⁻¹)) →
      (∀ v : cirInteriorTests, ∀ᵐ t ∂μt,
        F₀ t (cirInteriorTestOnGraph ν rate μ₀ v) =
          F₁ t (cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest v))) →
    let FH := F₁+lpOperatorFamily (p := 2) R₁ hR₁ Cₕ hCₕ g₀.val.1
    ∃ g₁ : zeroTraceTimeGraph (μ := μt) J₁ 0,
      zeroTraceEvolutionOperator J₁ A₁ hA₁ C₁ hC₁ g₁ = FH ∧ Q.compLpL 2 μt g₁.val.1 = g₀.val.1 ∧
      ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖FH‖ := by
  intro A₀ R₀ A₁ R₁ h Q hA₀ hR₀ hA₁ hR₁ C₀ Cᵣ C₁ Cₕ hC₀ hCᵣ hC₁ hCₕ hCL
    g₀ F₀ F₁ hg₀ E₁ hE₁ hInj hCoef hBase FH
  have hDense : ∃ v : ℕ → cirInteriorTests, DenseRange (fun n => cirInteriorTestOnGraph ν rate μ₀ (v n)) :=
    exists_dense_cirInteriorTest_sequence ν rate μ₀
  let v := hDense.choose
  let v₀ (n : ℕ) := cirInteriorTestOnGraph ν rate μ₀ (v n)
  let v₁ (n : ℕ) := cirInteriorTestOnGraph ν rate μ₁ (cirHeavyDividedInteriorTest (v n))
  have hv : DenseRange v₀ := hDense.choose_spec
  have hM (n : ℕ) (u : V₁) : J₀ (Q u) (v₀ n) = J₁ u (v₁ n) :=
    (cirHeavyPivotMass_dividedTest hν hr j u (v n)).symm
  have hForm (n : ℕ) : ∀ᵐ t ∂μt, ∀ u : V₁, (A₀ t+R₀ t) (Q u) (v₀ n) = A₁ t u (v₁ n) := by
    filter_upwards [hCoef] with t ht
    obtain ⟨ha,hD,hc,hL,hq,hσ⟩ := ht
    intro u
    have he : A₀ t+R₀ t = cirLocalSpatialForm hν hr ξ j false (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t) :=
      (cirLocalSpatialForm_eq_linearized_add_rankOne hν hr ξ j false (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t)).symm
    rw [he]
    exact (cirLocalSpatialForm_heavy_light_pairing hν hr ξ j
      (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
      (a₀ t) (D₀ t) (c₀ t) (L₀ t) (q₀ t) ha hD hc hL hq hσ u (v n)).symm
  let U := g₀.val.1
  let G₀ := lpOperatorFamily (p := 2) R₀ hR₀ Cᵣ hCᵣ U
  let G₁ := lpOperatorFamily (p := 2) R₁ hR₁ Cₕ hCₕ U
  have hSrc (n : ℕ) : ∀ᵐ t ∂μt, (F₀+G₀) t (v₀ n) = FH t (v₁ n) := by
    filter_upwards [hCoef,hBase (v n),lpOperatorFamily_coe R₀ hR₀ Cᵣ hCᵣ U,
      lpOperatorFamily_coe R₁ hR₁ Cₕ hCₕ U,Lp.coeFn_add F₀ G₀,Lp.coeFn_add F₁ G₁]
      with t ht hF h₀ h₁ hs₀ hs₁
    obtain ⟨ha,hD,hc,hL,-,-⟩ := ht
    have hR : R₀ t (U t) (v₀ n) = R₁ t (U t) (v₁ n) :=
      (cirLightToHeavyPhysicalRankSource_dividedTest hν hr j
        (a₁ t) (D₁ t) (c₁ t) (L₁ t) (a₀ t) (D₀ t) (c₀ t) (L₀ t) ha hD hc hL (U t) (v n)).symm
    change G₀ t = R₀ t (U t) at h₀
    change G₁ t = R₁ t (U t) at h₁
    change FH t = _ at hs₁
    change F₀ t (v₀ n) = F₁ t (v₁ n) at hF
    rw [hs₀,hs₁,Pi.add_apply,Pi.add_apply,add_apply,add_apply,h₀,h₁,hF,hR]
  let N₀ : NormedAddCommGroup V₀ := (cirClosedEnergyGraph ν rate μ₀).normedAddCommGroup
  let N₁ : NormedAddCommGroup V₁ := (cirClosedEnergyGraph ν rate μ₁).normedAddCommGroup
  let M₀ : @NormedSpace ℝ V₀ _ N₀.toSeminormedAddCommGroup := (cirClosedEnergyGraph ν rate μ₀).normedSpace
  let M₁ : @NormedSpace ℝ V₁ _ N₁.toSeminormedAddCommGroup := (cirClosedEnergyGraph ν rate μ₁).normedSpace
  exact @exists_heavyEvolution_of_local_and_rank_sources V₀ V₁ N₀ M₀ N₁ M₁ T Q J₀ J₁ A₀ R₀ A₁
    hA₀ hR₀ hA₁ C₀ Cᵣ C₁ hC₀ hCᵣ hC₁ g₀ F₀ FH hg₀ E₁ hE₁ hInj v₀ v₁ hv hM hForm hSrc

end

end DufetelleMath.MathematicalFinance
