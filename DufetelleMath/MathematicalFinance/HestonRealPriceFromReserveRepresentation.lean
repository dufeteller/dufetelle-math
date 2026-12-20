import DufetelleMath.MathematicalFinance.HestonAveragedRealReserveLaw

/-! Transfer from an actual Heston increment representation to its real price. -/

open Filter MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- An actual pair of log increments represented by independent standard
normal reserves has the real bidisk price for every bounded Borel payoff. -/
theorem integral_hestonRealPrice_of_reserve_representation
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → Θ) (hY : Measurable Y) (Z : Ω → ℝ × ℝ) (hZ : Measurable Z)
    (hInd : IndepFun Y Z μ) (hLaw : μ.map Z = (gaussianReal 0 1).prod (gaussianReal 0 1))
    {ρ a b B : ℝ} (hρ : 0 < 1-ρ^2) (ha : 0 < a) (hb : 0 < b)
    {A₁ A₂ Z₁ Z₂ : Θ → ℝ}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ.map Y, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ.map Y, 0 < A₂ w)
    (X : Ω → ℝ × ℝ)
    (hX : X =ᵐ[μ] fun w => hestonRealReserveIncrements ρ a b A₁ A₂ Z₁ Z₂ (Y w) (Z w))
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ z, ‖φ z‖ ≤ B) :
    (∫ w, φ (X w) ∂μ) = ∫ y, hestonConditionalIncrementProductPayoff φ ρ
      (A₁ y) (A₂ y) (Z₁ y) (Z₂ y) (a : ℂ) (b : ℂ) ∂μ.map Y := by
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let F (z : Θ × (ℝ × ℝ)) := φ (hestonRealReserveIncrements ρ a b A₁ A₂ Z₁ Z₂ z.1 z.2)
  let H (w : Ω) : Θ × (ℝ × ℝ) := (Y w,Z w)
  have hF : Measurable F := by
    apply hφ.comp
    unfold hestonRealReserveIncrements
    fun_prop
  have hH : Measurable H := hY.prodMk hZ
  have hJoint : μ.map H = (μ.map Y).prod ν := by
    rw [show ν = μ.map Z from hLaw.symm]
    exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hInd
  have hPrice := integral_hestonBidiskPrice_ofReal_eq_independent_reserve (μ := μ.map Y)
    hρ ha hb hA₁ hA₂ hZ₁ hZ₂ hPos₁ hPos₂ φ hφ hB
  calc
    _ = ∫ w, F (H w) ∂μ := integral_congr_ae (hX.mono fun _ h => congrArg φ h)
    _ = ∫ z, F z ∂μ.map H := (integral_map hH.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(μ.map Y).prod ν := by rw [hJoint]
    _ = _ := hPrice.symm

end DufetelleMath.MathematicalFinance
