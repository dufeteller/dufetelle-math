import DufetelleMath.MathematicalFinance.CIRContinuousFactorMomentBand
import Foundations.Analysis.SmoothClassEvolutionTransport

/-! Supremum control of the factor-moment price jets on fixed-width physical bands. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFactorMomentJetBandGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFactorMomentJetBandGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "I" => Icc j (j+1)
local notation "P" => cirZeroTracePriceShift (T := T) hν hr j heavy

private theorem mono_exists_norm_between {X : Type*} [Norm X] {p q : X → Prop} {A B : ℝ} (h : A ≤ B) :
    (∃ x, p x ∧ ‖x‖ ≤ A ∧ q x) → ∃ x, p x ∧ ‖x‖ ≤ B ∧ q x :=
  Exists.imp fun _ hx => ⟨hx.1,hx.2.1.trans h,hx.2.2⟩

/-- Every factor-moment derivative with one further price derivative has
a continuous band representative and inherits the uniform supremum bound. -/
theorem exists_cirContinuousFactorMomentJetBand (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : G) {n : ℕ}
    (hSmooth : ContDiff ℝ (n+1 : ℕ) (fun d => P d u))
    {B : ℝ} (hBudget : ∀ i ≤ n+1, ‖iteratedDeriv i (fun d => P d u) 0‖ ≤ B) :
    let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0
    let K := 2*(Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹*(Real.sqrt 2*Real.sqrt (∫ y, (ψ y)^2 ∂γ))
    ∀ i ≤ n, ∃ f : C(Icc (0 : ℝ) T,C(I,ℝ)),
      f ⟨0,le_rfl,hT.le⟩ = 0 ∧ ‖f‖ ≤ K*B ∧
      ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ∀ hx : x ∈ I,
        f (clampTimeInterval hT.le t) ⟨x,hx⟩ = M ((iteratedDeriv i (fun d => P d u) 0).val.1 t) x := by
  intro M K i hi
  let g (i : ℕ) := iteratedDeriv i (fun d => P d u) 0
  have hOrder : ((i+1 : ℕ) : ℕ∞ω) ≤ ((n+1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_le_succ hi
  have hD : HasDerivAt (fun d => P d (g i)) (g (i+1)) 0 :=
    hasDerivAt_iteratedDeriv_translationOrbit P (cirZeroTracePriceShift_add hν hr j heavy) u i (hSmooth.of_le hOrder)
  have hMax : max ‖g i‖ ‖g (i+1)‖ ≤ B :=
    max_le (hBudget i (hi.trans (Nat.le_succ n))) (hBudget (i+1) (Nat.succ_le_succ hi))
  have hK : 0 ≤ K := by positivity
  have hNorm : K*max ‖g i‖ ‖g (i+1)‖ ≤ K*B := mul_le_mul_of_nonneg_left hMax hK
  exact mono_exists_norm_between hNorm (exists_cirContinuousFactorMomentBand hν hr j heavy hT hψ (g i) (g (i+1)) hD)

end DufetelleMath.MathematicalFinance
