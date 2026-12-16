import DufetelleMath.MathematicalFinance.CIRLocalPhysicalGarding

/-! The physical local CIR Gårding estimate uniform in time. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.MathematicalFinance

/-- Common CIR coefficient envelopes give a single local Gårding bound
throughout the interval at either stationary factor weight. -/
theorem cirStationaryLocalPhysical_uniformFamilyGarding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a ξ r D₀ R₀ L₀ Q₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀)
    (hL₀ : 0 ≤ L₀) (hQ₀ : 0 ≤ Q₀)
    (D ρ L : Icc (0 : ℝ) T → ℝ → ℝ)
    (hD : ∀ t, ContDiff ℝ 1 (D t)) (hρ : ∀ t, ContDiff ℝ 1 (ρ t))
    (hL : ∀ t, Continuous (L t))
    (hDb : ∀ t x, |D t x|+|deriv (D t) x| ≤ D₀*a)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀)
    (hLb : ∀ t x, |L t x| ≤ L₀)
    (aLp σLp : Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (DLp cLp LLp qLp : Icc (0 : ℝ) T → Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy))
    (haLp : aLp =ᵐ[cirEnergyMeasure ν rate j heavy] fun _ => a)
    (hDLp : ∀ t, DLp t =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => D t z.1)
    (hcLp : ∀ t, cLp t =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => ρ t z.1*Real.sqrt a*ξ*Real.sqrt (rate/ν))
    (hLLp : ∀ t, LLp t =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => L t z.1)
    (hσLp : σLp =ᵐ[cirEnergyMeasure ν rate j heavy] fun z => if heavy then (1+z.2)⁻¹ else 0)
    (hqLp : ∀ t, ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, |qLp t z| ≤ Q₀) :
    let x := (1-r)/2
    let y := (1-r)/2*ξ^2
    let C₀ := R₀* |ξ| * Real.sqrt (rate/ν)
    let H₀ := (D₀*rate/ν+C₀*rate)/2
    let H₁ := L₀^2*(rate/ν)/(4*(x/2))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/4))
    let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
    a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2 →
    ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧
      ∀ t (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)),
        κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy aLp (DLp t) (cLp t) (LLp t) σLp (qLp t) u u +
          β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2 := by
  intro x y C₀ H₀ H₁ H₂ ha₂
  let M₁ := C₀*ν/2
  let M₃ := L₀*ν*C₀
  let M₄ := Q₀+ξ^4/(64*(y/4))
  let κ := min (a*(x/2)) ((y/2)/2)
  let β := M₁+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*(if heavy then ν+1 else ν)/rate)+κ
  have hG (t : Icc (0 : ℝ) T) (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
      0 < κ ∧ 0 ≤ β ∧
      κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy aLp (DLp t) (cLp t) (LLp t) σLp (qLp t) u u +
        β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2 :=
    (cirStationaryLocalPhysical_garding hν hr j heavy ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀ hQ₀
      (D t) (ρ t) (L t) (hD t) (hρ t) (hL t) (hDb t) (hρb t) (hρd t) (hLb t)
      aLp (DLp t) (cLp t) (LLp t) σLp (qLp t) haLp (hDLp t) (hcLp t) (hLLp t) hσLp (hqLp t) u).2 ha₂
  have h₀ := hG ⟨0,le_rfl,hT⟩ 0
  exact ⟨κ,β,h₀.1,h₀.2.1,fun t u => (hG t u).2.2⟩

end DufetelleMath.MathematicalFinance
