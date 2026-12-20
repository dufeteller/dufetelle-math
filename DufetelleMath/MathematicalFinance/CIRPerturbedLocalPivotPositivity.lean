import DufetelleMath.MathematicalFinance.CIRLocalFormNegativePartPositivity
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalNegativePart

/-! Nonnegative pivot traces for the local graph with perturbed vertical coefficients. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPerturbedLocalPositivityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPerturbedLocalPositivityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ 0)
local notation "U" => (Lp V 2 (volume : Measure ℝ) : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "D[" b "," σ "]" => fun t : ℝ => cirPerturbedVerticalEnergyForm hν hr j heavy (b t) (σ t)

/-- Under a common small vertical form budget, the perturbed homogeneous
weak evolution preserves nonnegativity at every time. -/
theorem ae_nonneg_cirPerturbedLocalEvolution_pivotTrace
    (A₀ : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (σ : ℝ → B) (b : ℝ → B × B × B) {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 0 ≤ k)
    (u₀ : V) (u : U) (tr : C(Icc (0 : ℝ) T,H))
    {w : ℝ → V →L[ℝ] ℝ} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    (hp : ∀ᵐ t ∂τ, J (u t-u₀) = ∫ s in 0..t, w s)
    (htr : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t))
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤ A₀ t v v + k/2*‖S v‖^2)
    (hSmall : ∀ᵐ t ∂τ, cirPerturbedVerticalFluxConstant ν rate*‖b t‖*
      (1+cirHardyMultiplierBudget ν rate false*‖σ t‖) ≤ κ/2)
    (hEq : ∀ᵐ t ∂τ, ∀ v : V, w t v + (A₀ t + D[b,σ] t) (u t) v = 0)
    (hBaseLocal : ∀ᵐ t ∂τ, ∀ v : V, let n := cirEnergyNegativePart j heavy v
      A₀ t v n = -A₀ t n n)
    (hInit : ∀ᵐ z ∂μ, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z) :
    ∀ t : Icc (0 : ℝ) T, ∀ᵐ z ∂μ, 0 ≤ tr t z := by
  let G (t : ℝ) := A₀ t + D[b,σ] t
  have hMargin : ∀ᵐ t ∂τ, ∀ v : V, κ/2*‖v‖^2 ≤ G t v v + k/2*‖S v‖^2 := by
    filter_upwards [hG,hSmall] with t ht htSmall v
    exact cirPerturbedVerticalEnergyForm_garding hν hr j heavy (A₀ t) (b t) (σ t) ht htSmall v
  have hLoc : ∀ᵐ t ∂τ, ∀ v : V, let n := cirEnergyNegativePart j heavy v
      G t v n = -G t n n := by
    filter_upwards [hBaseLocal] with t ht v
    let n := cirEnergyNegativePart j heavy v
    have h₀ := ht v
    have h₁ := cirPerturbedVerticalEnergyForm_negativePart hν hr j heavy (b t) (σ t) v
    change A₀ t v n = -A₀ t n n at h₀
    change D[b,σ] t v n = -D[b,σ] t n n at h₁
    change A₀ t v n + D[b,σ] t v n = -(A₀ t n n + D[b,σ] t n n)
    rw [h₀,h₁,neg_add]
  exact ae_nonneg_cirLocalForm_pivotTrace hν hr hT j heavy G (div_nonneg hκ (by norm_num)) hk
    u₀ u tr hw mw hp htr hMargin hEq hLoc hInit

end DufetelleMath.MathematicalFinance
