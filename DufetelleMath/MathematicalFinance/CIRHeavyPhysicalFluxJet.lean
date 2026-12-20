import DufetelleMath.MathematicalFinance.CIRHeavyRankOrbitFromGraph

/-! A contractive transfer of light time-graph jets to the heavy rank source. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyPhysicalFluxJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyPhysicalFluxJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "Uc" => (Lp Vc 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d false
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "Gc" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)
local notation "I" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)

omit [IsLocallyFiniteMeasure μ₁] in
/-- The heavy local load combines the original flux and the known light-state
rank term. Every price jet has a common budget derived from the two inputs. -/
theorem cirHeavyPhysicalFluxJet_of_centeredGraph (a D c : W) (f : F) (g : Gc)
    {n : ℕ} {d K B₀ Bf : ℝ} (hK₀ : 0 ≤ K) (hB₀ : 0 ≤ B₀)
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c))
    (hf : ContDiff ℝ n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t f))
    (hg : ContDiff ℝ n (fun t => cirCenteredZeroTracePriceShift hν hr j false t g))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun t => S t a) d‖ ≤ K ∧
      ‖iteratedDeriv k (fun t => S t D) d‖ ≤ K ∧ ‖iteratedDeriv k (fun t => S t c) d‖ ≤ K)
    (hB : ∀ k ≤ n, ‖iteratedDeriv k (fun t => cirCenteredZeroTracePriceShift hν hr j false t g) d‖ ≤ B₀)
    (hBf : ∀ k ≤ n, ‖iteratedDeriv k (fun t => cirBochnerPriceShiftFluxPair hν hr j true t f) d‖ ≤ Bf) :
    let r := cirBochnerHeavyRankFluxPair hν hr j a D c ((I).compLpL 2 τ g.val.1)
    let u : ℝ → F := fun t => cirBochnerPriceShiftFluxPair hν hr j true t (f+r)
    ContDiff ℝ n u ∧ ∀ k ≤ n, ‖iteratedDeriv k u d‖ ≤ Bf+(2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*B₀ := by
  intro r u
  let u₀ (t : ℝ) : F := cirBochnerPriceShiftFluxPair hν hr j true t f
  let u₁ (t : ℝ) : F := cirBochnerPriceShiftFluxPair hν hr j true t r
  let x : U := (I).compLpL 2 τ g.val.1
  have h₀ : ContDiff ℝ n u₀ := hf
  have h₁ : ContDiff ℝ n u₁ := contDiff_cirBochnerHeavyRankFluxPairOrbit hν hr j a D c x ha hD hc
    (contDiff_cirUncenteredBochnerOrbit_of_centeredGraph hν hr j g hg)
  have he : u = u₀+u₁ := funext (fun t => map_add (cirBochnerPriceShiftFluxPair hν hr j true t) f r)
  refine ⟨he.symm ▸ h₀.add h₁,?_⟩
  intro k hk
  have h₀' : ContDiffAt ℝ k u₀ d := (h₀.of_le (by exact_mod_cast hk)).contDiffAt
  have h₁' : ContDiffAt ℝ k u₁ d := (h₁.of_le (by exact_mod_cast hk)).contDiffAt
  have hj : iteratedDeriv k u d = iteratedDeriv k u₀ d+iteratedDeriv k u₁ d :=
    (congrArg (fun w : ℝ → F => iteratedDeriv k w d) he).trans (iteratedDeriv_add h₀' h₁')
  have hR : ‖iteratedDeriv k u₁ d‖ ≤ (2 : ℝ)^k*cirRankOneFluxCoefficientBudget ν rate*K*B₀ :=
    norm_iteratedDeriv_cirBochnerHeavyRankFluxOrbit_of_centeredGraph_le hν hr j a D c g
      (ha.of_le (by exact_mod_cast hk)) (hD.of_le (by exact_mod_cast hk)) (hc.of_le (by exact_mod_cast hk))
      (hg.of_le (by exact_mod_cast hk)) (fun l hl => hK l (hl.trans hk)) (fun l hl => hB l (hl.trans hk))
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  have hR₀ : 0 ≤ cirRankOneFluxCoefficientBudget ν rate := by
    unfold cirRankOneFluxCoefficientBudget cirRankOneLiftBudget
    positivity
  have hPow : (2 : ℝ)^k ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hk
  calc
    _ = ‖iteratedDeriv k u₀ d+iteratedDeriv k u₁ d‖ := congrArg (fun z : F => ‖z‖) hj
    _ ≤ ‖iteratedDeriv k u₀ d‖+‖iteratedDeriv k u₁ d‖ := norm_add_le _ _
    _ ≤ Bf+(2 : ℝ)^k*cirRankOneFluxCoefficientBudget ν rate*K*B₀ := add_le_add (hBf k hk) hR
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hR₀) hK₀) hB₀) Bf

end DufetelleMath.MathematicalFinance
