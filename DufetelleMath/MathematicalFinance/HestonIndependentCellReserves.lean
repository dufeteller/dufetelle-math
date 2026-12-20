import DufetelleMath.MathematicalFinance.FactorItoConditionalReserves
import DufetelleMath.MathematicalFinance.VarianceClockCellGaussianReserves

/-! Independent standard Gaussian reserves for the two actual Heston cell integrals. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- The two normalized reserve integrals have product standard normal law
and are independent of the whole revealed factor input. The normalization
is the original integrated variance on each fixing cell. -/
theorem exists_hestonIndependentCellReserves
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
    (hJm : ∀ k t, Measurable (J k t)) (hJc : ∀ k, ∀ᵐ z ∂ν.prod μ, Continuous (J k · z)) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q s x)) t
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q (cl s) x
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    (∀ k, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) (revealedFactorFiltration ℱ)
      (fun t (z : A × Ω) => W t z.2) (fun s z => V k (cl s) z.1) (J k)) →
    (∀ᵐ x ∂ν, ∀ k, 0 < clock x k) →
    ∃ Z : A × Ω → ℝ × ℝ, Measurable Z ∧
      (ν.prod μ).map Z = (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      IndepFun Prod.fst Z (ν.prod μ) ∧
      ∀ᵐ z ∂ν.prod μ, J 0 tT z = Real.sqrt (clock z.1 0)*(Z z).1 ∧
        J 1 tT z = Real.sqrt (clock z.1 1)*(Z z).2 := by
  intro I cl V clock tT hJ hMass
  have hVm (k : Fin 2) : Measurable (Function.uncurry (V k)) := by
    have hs := Real.continuous_sqrt.measurable.comp hqm
    have hSet : MeasurableSet ((Prod.fst : I × A → I) ⁻¹' Ioc (a k) (b k)) :=
      measurable_fst measurableSet_Ioc
    convert hs.indicator hSet using 1
    funext z
    change V k z.1 z.2 = _
    by_cases hz : z.1 ∈ Ioc (a k) (b k)
    · rw [show V k z.1 z.2 = _ from indicator_of_mem hz _,
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (a k) (b k) from hz)]
      rfl
    · rw [show V k z.1 z.2 = 0 from indicator_of_notMem hz _,
        indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (a k) (b k) from hz)]
  have hVb (x : A) (k : Fin 2) (t : I) : |V k t x| ≤ Real.sqrt (Q x) := by
    by_cases ht : t ∈ Ioc (a k) (b k)
    · simpa only [V,indicator_of_mem ht,abs_of_nonneg (Real.sqrt_nonneg _)] using
        Real.sqrt_le_sqrt (hqB t x).2
    · simpa only [V,indicator_of_notMem ht,abs_zero] using Real.sqrt_nonneg (Q x)
  have hOrth (x : A) (j k : Fin 2) (hjk : j ≠ k) (t : I) : V j t x*V k t x = 0 := by
    by_cases hj : t ∈ Ioc (a j) (b j)
    · rw [show V k t x = 0 from indicator_of_notMem
        (fun hk => Set.disjoint_left.mp (hCells j k hjk) hj hk) _,mul_zero]
    · rw [show V j t x = 0 from indicator_of_notMem hj _,zero_mul]
  have hEnergy (x : A) (k : Fin 2) :
      (∫ s in Ioc 0 d.T,(V k (cl s) x)^2) = clock x k :=
    varianceClock_cell_gaussian_energy hT.le (a k) (b k) (fun t => q t x) (fun s => (hqB s x).1)
  obtain ⟨Z,R,hZm,_,hZ,hLaw,hInd,_⟩ := exists_factor_Ito_orthogonal_reserves d hT ν μ ℱ W
    hW hQ hWg hWc V hVm (fun x _ => Real.sqrt (Q x)) (fun _ _ => Real.sqrt_nonneg _) hVb
    J hJm hJc hJ (id : Fin 2 → Fin 2) hOrth
    (hMass.mono (fun x hx k => (hEnergy x k).symm ▸ hx k))
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  let P := e ∘ Z
  have hPm : Measurable P := e.measurable.comp hZm
  refine ⟨P,hPm,?_,?_,?_⟩
  · rw [show P = e ∘ Z from rfl,← Measure.map_map e.measurable hZm,hLaw]
    exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  · have hComp : IndepFun P Prod.fst (ν.prod μ) :=
      hInd.comp e.measurable (measurable_fst : Measurable (Prod.fst : A × (Fin 2 → C(I,ℝ)) → A))
    exact hComp.symm
  have hMassProd : ∀ᵐ z : A × Ω ∂ν.prod μ, ∀ k, 0 < clock z.1 k :=
    (measurePreserving_fst (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hMass
  filter_upwards [hMassProd] with z hz
  have hZk (k : Fin 2) : Z z k = J k tT z/Real.sqrt (clock z.1 k) := by
    have h := hZ z k
    change Z z k = J k tT z/Real.sqrt (∫ s in Ioc 0 d.T,(V k (cl s) z.1)^2) at h
    exact h.trans (congrArg (fun r : ℝ => J k tT z/Real.sqrt r) (hEnergy z.1 k))
  have hRep (k : Fin 2) : J k tT z = Real.sqrt (clock z.1 k)*Z z k := by
    rw [hZk,mul_div_cancel₀ _ (Real.sqrt_pos.2 (hz k)).ne']
  exact ⟨hRep 0,hRep 1⟩

end DufetelleMath.MathematicalFinance
