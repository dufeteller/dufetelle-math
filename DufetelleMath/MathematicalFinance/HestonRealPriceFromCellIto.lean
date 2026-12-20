import DufetelleMath.MathematicalFinance.HestonIndependentCellReserves
import DufetelleMath.MathematicalFinance.HestonRealPriceFromReserveRepresentation

/-! Real Heston cell prices from the independent Brownian Itô integrals. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- The measured Heston log-increment pair, written using its finite-energy
independent Brownian cell integrals, has the real conditional product price.
The product Gaussian law follows from the actual cell integrals. -/
theorem integral_hestonRealPrice_of_cellIto
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : Fin 2 → Icc (0 : ℝ) d.T)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : Icc (0 : ℝ) d.T → A → ℝ) (hqm : Measurable (Function.uncurry q))
    (Q : A → ℝ) (hqB : ∀ t x, q t x ∈ Icc 0 (Q x))
    (J : Fin 2 → Icc (0 : ℝ) d.T → A × Ω → ℝ)
    (hJm : ∀ k t, Measurable (J k t)) (hJc : ∀ k, ∀ᵐ z ∂ν.prod μ, Continuous (J k · z))
    (Z₁ Z₂ : A → ℝ) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    {ρ r₁ r₂ B : ℝ} (hρ : 0 < 1-ρ^2) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (X : A × Ω → ℝ × ℝ) (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ z, ‖φ z‖ ≤ B) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q s x)) t
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q (cl s) x
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    (∀ k, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) (revealedFactorFiltration ℱ)
      (fun t (z : A × Ω) => W t z.2) (fun s z => V k (cl s) z.1) (J k)) →
    (∀ᵐ x ∂ν, ∀ k, 0 < clock x k) →
    (X =ᵐ[ν.prod μ] fun z =>
      (r₁*ρ*Z₁ z.1-r₁^2*clock z.1 0/2+r₁*Real.sqrt (1-ρ^2)*J 0 tT z,
        r₂*ρ*Z₂ z.1-r₂^2*clock z.1 1/2+r₂*Real.sqrt (1-ρ^2)*J 1 tT z)) →
    (∫ z, φ (X z) ∂ν.prod μ) =
      ∫ x, hestonConditionalIncrementProductPayoff φ ρ (clock x 0) (clock x 1)
        (Z₁ x) (Z₂ x) (r₁ : ℂ) (r₂ : ℂ) ∂ν := by
  intro I cl V clock tT hJ hMass hX
  obtain ⟨R,hRm,hLaw,hInd,hRep⟩ := exists_hestonIndependentCellReserves d hT ν μ ℱ W hW hQ hWg hWc a b hCells
    q hqm Q hqB J hJm hJc hJ hMass
  have hQm : Measurable (fun z : A × ℝ => q (cl z.2) z.1) :=
    hqm.comp ((cl.measurable.comp measurable_snd).prodMk measurable_fst)
  have hCm (k : Fin 2) : Measurable (fun x => clock x k) :=
    (hQm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (a k).val (b k).val))).measurable
  have hFst : MeasurePreserving (Prod.fst : A × Ω → A) (ν.prod μ) ν := measurePreserving_fst
  have hPos (k : Fin 2) : ∀ᵐ x ∂(ν.prod μ).map Prod.fst, 0 < clock x k := by
    rw [hFst.map_eq]
    exact hMass.mono (fun _ hx => hx k)
  have hLog : X =ᵐ[ν.prod μ] fun z => hestonRealReserveIncrements ρ r₁ r₂
      (fun x => clock x 0) (fun x => clock x 1) Z₁ Z₂ z.1 (R z) := by
    filter_upwards [hX,hRep] with z hZ hR
    have hNoise (k : Fin 2) (r : ℝ) (u : ℝ) (hu : J k tT z = Real.sqrt (clock z.1 k)*u) :
        r*Real.sqrt (1-ρ^2)*J k tT z = r*Real.sqrt ((1-ρ^2)*clock z.1 k)*u := by
      rw [hu,Real.sqrt_mul hρ.le]
      ring
    have hFirst := hNoise 0 r₁ (R z).1 hR.1
    have hSecond := hNoise 1 r₂ (R z).2 hR.2
    exact hZ.trans (Prod.ext (congrArg (fun u => r₁*ρ*Z₁ z.1-r₁^2*clock z.1 0/2+u) hFirst)
      (congrArg (fun u => r₂*ρ*Z₂ z.1-r₂^2*clock z.1 1/2+u) hSecond))
  have h := integral_hestonRealPrice_of_reserve_representation (μ := ν.prod μ) (Y := Prod.fst)
    measurable_fst R hRm hInd hLaw hρ hr₁ hr₂ (hCm 0) (hCm 1) hZ₁ hZ₂ (hPos 0) (hPos 1) X hLog φ hφ hB
  exact h.trans (congrArg (fun m => ∫ x, hestonConditionalIncrementProductPayoff φ ρ (clock x 0) (clock x 1)
    (Z₁ x) (Z₂ x) (r₁ : ℂ) (r₂ : ℂ) ∂m) hFst.map_eq)

end DufetelleMath.MathematicalFinance
