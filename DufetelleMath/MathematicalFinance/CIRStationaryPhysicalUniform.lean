import DufetelleMath.MathematicalFinance.CIRStationaryPhysicalGarding

/-! The light physical stationary inverse for a continuous coefficient family. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance
noncomputable section

local instance cirStationaryTrialNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

local instance cirStationaryTrialNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- A common coefficient envelope yields one Gårding bound for the physical
light stationary family at every time in the interval. -/
theorem cirStationaryLightPhysical_uniformFamilyGarding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a ξ r D₀ R₀ L₀ Q₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀)
    (hL₀ : 0 ≤ L₀) (hQ₀ : 0 ≤ Q₀)
    (D ρ L : Icc (0 : ℝ) T → ℝ → ℝ)
    (hD : ∀ t, ContDiff ℝ 1 (D t)) (hρ : ∀ t, ContDiff ℝ 1 (ρ t))
    (hL : ∀ t, Continuous (L t))
    (hDb : ∀ t x, |D t x|+|deriv (D t) x| ≤ D₀*a)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀)
    (hLb : ∀ t x, |L t x| ≤ L₀)
    (aLp : Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (DLp cLp LLp qLp : Icc (0 : ℝ) T → Lp ℝ ⊤ (cirEnergyMeasure ν rate j false))
    (haLp : aLp =ᵐ[cirEnergyMeasure ν rate j false] fun _ => a)
    (hDLp : ∀ t, DLp t =ᵐ[cirEnergyMeasure ν rate j false] fun z => D t z.1)
    (hcLp : ∀ t, cLp t =ᵐ[cirEnergyMeasure ν rate j false]
      fun z => ρ t z.1*Real.sqrt a*ξ*Real.sqrt (rate/ν))
    (hLLp : ∀ t, LLp t =ᵐ[cirEnergyMeasure ν rate j false] fun z => L t z.1)
    (hqLp : ∀ t, ∀ᵐ z ∂cirEnergyMeasure ν rate j false, |qLp t z| ≤ Q₀)
    :
    let x := (1-r)/2*((ν-1)/ν)
    let y := (1-r)/2*ξ^2
    let C₀ := R₀ * |ξ| * Real.sqrt (rate/ν)
    let H₀ := (D₀*rate/ν+C₀*rate)/2
    let H₁ := L₀^2*(rate/ν)/(4*(x/4))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/2))
    let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
    a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2 →
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ t (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false)),
      cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false
        aLp (DLp t) (cLp t) (LLp t) 0 (qLp t) u u +
        β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 u‖^2 := by
  intro x y C₀ H₀ H₁ H₂ ha₂
  let M₀ := C₀*ν/2*(1+1/ν)
  let M₁ := C₀*ν/2
  let M₂ := ((ν/2)*C₀*(Real.sqrt (ν/(ν-1))+1)+D₀)^2*(1+1/ν)/x
  let M₃ := L₀*ν*C₀
  let M₄ := L₀*(D₀+(ν/2)*C₀)*(1+1/ν)+Q₀
  let κ := min (a*(x/2)) ((y/2)/2)
  let β := M₀+M₁+M₂+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*ν/rate)+κ
  have hG₀ (t : Icc (0 : ℝ) T) (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
      (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
      0 < κ ∧ 0 ≤ β ∧ κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false
        aLp (DLp t) (cLp t) (LLp t) 0 (qLp t) u u +
        β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 u‖^2 :=
    (cirStationaryLightPhysical_garding hν hr j ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀ hQ₀
      (D t) (ρ t) (L t) (hD t) (hρ t) (hL t) (hDb t) (hρb t) (hρd t) (hLb t)
      aLp (DLp t) (cLp t) (LLp t) (qLp t) haLp (hDLp t) (hcLp t) (hLLp t) (hqLp t) u hu).2 ha₂
  have h₀ := hG₀ ⟨0, le_rfl, hT⟩ 0 (map_zero _)
  exact ⟨κ, β, h₀.1, h₀.2.1, fun t u hu => (hG₀ t u hu).2.2⟩

end

end DufetelleMath.MathematicalFinance
