/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FactorItoConditionalReserves
import DufetelleMath.MathematicalFinance.VarianceClockCellGaussianReserves
import DufetelleMath.MathematicalFinance.FiniteEnergyItoCellIncrements
import Foundations.MeasureTheory.ContinuousFiberAgreement

/-! Independent reserves for the actual variance-clock noise on disjoint fixing cells. -/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators Interval

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- The actual independent-factor noise on disjoint variance-clock cells
has independent standard reserves. Its only loading in each cell is the
weighted prefix of that cell's clock. -/
theorem exists_factor_varianceClock_cell_gaussian_reserves
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E] [Fintype K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : K → Icc (0 : ℝ) d.T)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : Icc (0 : ℝ) d.T → A → ℝ) (hqm : Measurable (Function.uncurry q))
    (Q : A → ℝ) (hqB : ∀ t x, q t x ∈ Icc 0 (Q x))
    (u : E → Icc (0 : ℝ) d.T → A → ℝ) (hum : ∀ e, Measurable (Function.uncurry (u e)))
    (H : E → A → ℝ) (hH : ∀ e x, 0 ≤ H e x) (hUB : ∀ e t x, |u e t x| ≤ H e x) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q s x)) t
    let U := fun e k t x => (Ioc (a k) (b k)).indicator (fun s => u e s x*Real.sqrt (q s x)) t
    let f : (E × K ⊕ K) → I → A → ℝ := Sum.elim (fun i => U i.1 i.2) V
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q (cl s) x
    let loading := fun e k (t : I) x =>
      (∫ s in Ioc (a k).val (min t.val (b k).val),u e (cl s) x*q (cl s) x)/Real.sqrt (clock x k)
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    ∀ J : (E × K ⊕ K) → I → A × Ω → ℝ,
    (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ z ∂ν.prod μ, Continuous (J i · z)) →
    (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) (revealedFactorFiltration ℱ)
      (fun t (z : A × Ω) => W t z.2) (fun s z => f i (cl s) z.1) (J i)) →
    (∀ᵐ x ∂ν, ∀ k, 0 < clock x k) →
    ∃ (Z : A × Ω → K → ℝ) (R : A × Ω → E × K → C(I,ℝ)),
      Measurable Z ∧ Measurable R ∧
      (∀ z k, Z z k = J (.inr k) tT z/Real.sqrt (clock z.1 k)) ∧
      (ν.prod μ).map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧
      IndepFun Z (fun z => (z.1,R z)) (ν.prod μ) ∧
      ∀ᵐ x ∂ν, ∀ᵐ ω ∂μ, ∀ e k t, J (.inl (e,k)) t (x,ω) =
        R (x,ω) (e,k) t + loading e k t x*Z (x,ω) k := by
  classical
  intro I cl V U f clock loading tT J hJm hJc hJ hMass
  let C := fun x => Sum.elim (fun i : E × K => H i.1 x*Real.sqrt (Q x)) (fun _ : K => Real.sqrt (Q x))
  have hC (x : A) (i : E × K ⊕ K) : 0 ≤ C x i := by
    cases i with
    | inl p => exact mul_nonneg (hH p.1 x) (Real.sqrt_nonneg _)
    | inr k => exact Real.sqrt_nonneg _
  have hm (i : E × K ⊕ K) : Measurable (Function.uncurry (f i)) := by
    have hS := Real.continuous_sqrt.measurable.comp hqm
    cases i with
    | inl p =>
      change Measurable (fun z : I × A => U p.1 p.2 z.1 z.2)
      have hCell : MeasurableSet ((Prod.fst : I × A → I) ⁻¹' Ioc (a p.2) (b p.2)) :=
        measurable_fst measurableSet_Ioc
      have h := ((hum p.1).mul hS).indicator hCell
      convert h using 1
      funext z
      by_cases hz : z.1 ∈ Ioc (a p.2) (b p.2)
      · rw [show U p.1 p.2 z.1 z.2 = _ from indicator_of_mem hz _,
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (a p.2) (b p.2) from hz)]
        rfl
      · rw [show U p.1 p.2 z.1 z.2 = 0 from indicator_of_notMem hz _,
          indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (a p.2) (b p.2) from hz)]
    | inr k =>
      change Measurable (fun z : I × A => V k z.1 z.2)
      have hCell : MeasurableSet ((Prod.fst : I × A → I) ⁻¹' Ioc (a k) (b k)) :=
        measurable_fst measurableSet_Ioc
      have h := hS.indicator hCell
      convert h using 1
      funext z
      by_cases hz : z.1 ∈ Ioc (a k) (b k)
      · rw [show V k z.1 z.2 = _ from indicator_of_mem hz _,
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (a k) (b k) from hz)]
        rfl
      · rw [show V k z.1 z.2 = 0 from indicator_of_notMem hz _,
          indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (a k) (b k) from hz)]
  have hFb (x : A) (i : E × K ⊕ K) (t : I) : |f i t x| ≤ C x i := by
    have hsq := Real.sqrt_le_sqrt (hqB t x).2
    cases i with
    | inl p =>
      change |U p.1 p.2 t x| ≤ H p.1 x*Real.sqrt (Q x)
      by_cases ht : t ∈ Ioc (a p.2) (b p.2)
      · dsimp only [U]
        rw [indicator_of_mem ht,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (hUB p.1 t x) hsq (Real.sqrt_nonneg _) (hH _ _)
      · simpa only [U,indicator_of_notMem ht,abs_zero] using mul_nonneg (hH p.1 x) (Real.sqrt_nonneg _)
    | inr k =>
      change |V k t x| ≤ Real.sqrt (Q x)
      by_cases ht : t ∈ Ioc (a k) (b k)
      · simpa only [V,indicator_of_mem ht,abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
      · simpa only [V,indicator_of_notMem ht,abs_zero] using Real.sqrt_nonneg (Q x)
  have hZero {j k : K} (hjk : j ≠ k) (v w : I → ℝ) (s : I) :
      (Ioc (a j) (b j)).indicator v s*(Ioc (a k) (b k)).indicator w s = 0 := by
    by_cases hs : s ∈ Ioc (a j) (b j)
    · rw [indicator_of_notMem (fun hk => Set.disjoint_left.mp (hCells j k hjk) hs hk),mul_zero]
    · rw [indicator_of_notMem hs,zero_mul]
  have hEnergy (x : A) (k : K) :
      (∫ s in Ioc 0 d.T,(V k (scalarTimeClamp d.T hT.le s) x)^2) = clock x k :=
    varianceClock_cell_gaussian_energy hT.le (a k) (b k) (fun t => q t x) (fun s => (hqB s x).1)
  obtain ⟨Z,R,hmZ,hmR,hZ,hLaw,hInd,hRep⟩ := exists_factor_Ito_orthogonal_reserves
    d hT ν μ ℱ W hW hQ hWg hWc f hm C hC hFb J hJm hJc hJ Sum.inr
    (fun x j k hjk s => by
      simpa only [f,Sum.elim_inr,V] using
        hZero hjk (fun s => Real.sqrt (q s x)) (fun s => Real.sqrt (q s x)) s)
    (hMass.mono (fun x hx k => (hEnergy x k).symm ▸ hx k))
  let D (r : (E × K ⊕ K) → C(I,ℝ)) (i : E × K) := r (.inl i)
  have hmD : Measurable D := Measurable.of_eval (fun i => measurable_pi_apply (Sum.inl i : E × K ⊕ K))
  have hiD : Measurable (fun p : A × ((E × K ⊕ K) → C(I,ℝ)) => (p.1,D p.2)) :=
    measurable_fst.prodMk (hmD.comp measurable_snd)
  refine ⟨Z,D ∘ R,hmZ,hmD.comp hmR,?_ ,hLaw,hInd.comp measurable_id hiD,?_⟩
  · intro z k
    simpa only [f,Sum.elim_inr,hEnergy] using hZ z k
  filter_upwards [hRep] with x hx
  filter_upwards [hx] with ω hω
  intro e k t
  have hWork := hω (.inl (e,k)) t
  simp only [f,Sum.elim_inr,Sum.elim_inl,hEnergy] at hWork
  rw [Finset.sum_eq_single k] at hWork
  · have hL : (∫ s in Ioc 0 t.val,U e k (scalarTimeClamp d.T hT.le s) x*
        V k (scalarTimeClamp d.T hT.le s) x) =
        ∫ s in Ioc (a k).val (min t.val (b k).val),u e (cl s) x*q (cl s) x :=
      varianceClock_cell_gaussian_loading hT.le (a k) (b k) t
        (fun s => u e s x) (fun s => q s x) (fun s => (hqB s x).1)
    simpa only [loading,D,Function.comp_apply,hL] using hWork
  · intro j _ hj
    have hOff : (∫ s in Ioc 0 t.val,U e k (scalarTimeClamp d.T hT.le s) x*
        V j (scalarTimeClamp d.T hT.le s) x) = 0 := by simp only [U,V,hZero hj.symm,integral_zero]
    rw [hOff,zero_div,zero_mul]
  · exact fun hk => (hk (mem_univ _)).elim

/-- Cellwise reserve decomposition with nonnegative factor clock density
and positive accumulated clock on each cell. -/
theorem exists_actual_varianceClock_cell_noise_family_decomposition_of_positive_clock
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E] [Fintype K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : K → Icc (0 : ℝ) d.T)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : A → C(Icc (0 : ℝ) d.T,ℝ)) (hqm : Measurable q) (hq : ∀ x t, 0 ≤ q x t)
    (u : E → C(Icc (0 : ℝ) d.T,ℝ)) (N : E → A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (z : A × Ω) => W t z.2
    let f := fun e t (x : A) => u e t*Real.sqrt (q x t)
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q x s)) t
    let U := fun e k t x => (Ioc (a k) (b k)).indicator (fun s => f e s x) t
    let F : (E × K ⊕ K) → I → A → ℝ := Sum.elim (fun i => U i.1 i.2) V
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q x (cl s)
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    let loading := fun e k (t : I) x =>
      (∫ s in Ioc (a k).val (min t.val (b k).val),u e (cl s)*q x (cl s))/Real.sqrt (clock x k)
    (∀ x k, 0 < clock x k) →
    (∀ e, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => f e (cl s) z.1) (fun t z => N e z t)) →
    (∀ e, Martingale (fun t z => N e z t) 𝒢 (ν.prod μ)) →
    ∀ J : (E × K ⊕ K) → I → A × Ω → ℝ,
    (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ z ∂ν.prod μ, Continuous (J i · z)) →
    (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => F i (cl s) z.1) (J i)) →
    (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    ∃ (Z : A × Ω → K → ℝ) (R : A × Ω → E × K → C(I,ℝ)), Measurable Z ∧ Measurable R ∧
      (∀ z k, Z z k = J (.inr k) tT z/Real.sqrt (clock z.1 k)) ∧
      (ν.prod μ).map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧
      IndepFun Z (fun z => (z.1,R z)) (ν.prod μ) ∧
      ∀ᵐ z ∂ν.prod μ, ∀ e k t, t ∈ Icc (a k) (b k) →
        N e z t-N e z (a k) = R z (e,k) t + Z z k*loading e k t z.1 := by
  intro I cl 𝒢 Wp f V U F clock tT loading hMass hN hNM J hJm hJc hJ hJM
  have hWp : Martingale Wp 𝒢 (ν.prod μ) := martingale_revealedFactorFiltration ν μ ℱ hW
  have hQp : Martingale (fun t z => (Wp t z)^2-t.val) 𝒢 (ν.prod μ) :=
    martingale_revealedFactorFiltration ν μ ℱ hQ
  have hW₂ (t : I) : MemLp (Wp t) 2 (ν.prod μ) :=
    ((hWg.hasGaussianLaw_eval t).memLp_two).comp_measurePreserving measurePreserving_snd
  have hmEval : Measurable (fun z : I × A => q z.2 z.1) :=
    continuous_eval.measurable.comp ((hqm.comp measurable_snd).prodMk measurable_fst)
  obtain ⟨Z,R,hmZ,hmR,hZ,hLaw,hInd,hRep⟩ := exists_factor_varianceClock_cell_gaussian_reserves
    d hT ν μ ℱ W hW hQ hWg hWc a b hCells (fun t x => q x t) hmEval
    (fun x => ‖q x‖) (fun t x => ⟨hq x t,(le_abs_self _).trans ((q x).norm_coe_le_norm t)⟩)
    (fun e t _ => u e t) (fun e => (u e).continuous.measurable.comp measurable_fst)
    (fun e _ => ‖u e‖) (fun _ _ => norm_nonneg _) (fun e t _ => (u e).norm_coe_le_norm t)
    J hJm hJc hJ (ae_of_all _ hMass)
  refine ⟨Z,R,hmZ,hmR,hZ,hLaw,hInd,?_⟩
  have hIncr (e : E) (k : K) : ∀ᵐ z ∂ν.prod μ, ∀ t ∈ Icc (a k) (b k),
      N e z t-N e z (a k) = J (.inl (e,k)) t z := by
    refine finiteEnergyIto_increment_eq_cell (hT := hT) (hN e) (hJ (.inl (e,k))) (hNM e) (hJM (.inl (e,k)))
      hWp hQp hW₂ (a k) (b k) ?_ ?_ (ae_of_all _ fun z => (N e z).continuous) (hJc (.inl (e,k)))
    · intro s hs z
      have hVal := scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2.trans (a k).2.2⟩
      have hnot : cl s ∉ Ioc (a k) (b k) := by
        intro h
        have hh : (a k).val < (cl s).val := h.1
        rw [hVal] at hh
        exact (not_lt_of_ge hs.2) hh
      change (Ioc (a k) (b k)).indicator (fun t => f e t z.1) (cl s) = (0 : ℝ)
      exact indicator_of_notMem hnot _
    · intro s hs z
      have hVal := scalarTimeClamp_value d.T hT.le s
        ⟨(a k).2.1.trans hs.1.le,hs.2.trans (b k).2.2⟩
      have hIn : cl s ∈ Ioc (a k) (b k) := by
        change (a k).val < (cl s).val ∧ (cl s).val ≤ (b k).val
        rwa [hVal]
      change f e (cl s) z.1 = (Ioc (a k) (b k)).indicator (fun t => f e t z.1) (cl s)
      exact (indicator_of_mem hIn (fun t => f e t z.1)).symm
  have hRes (e : E) (k : K) : ∀ᵐ z ∂ν.prod μ, ∀ t ∈ Icc (a k) (b k),
      J (.inl (e,k)) t z = R z (e,k) t+loading e k t z.1*Z z k := by
    let B := Icc (a k) (b k)
    let X := fun (t : B) z => J (.inl (e,k)) t.val z
    let Y := fun (t : B) (z : A × Ω) => R z (e,k) t.val + loading e k t.val z.1 * Z z k
    have hLoadm (t : B) : Measurable (fun x => loading e k t.val x) := by
      let g := fun (x : A × ℝ) => u e (cl x.2)*q x.1 (cl x.2)
      have hmCl : Measurable cl := cl.continuous.measurable
      have hmq : Measurable (fun x : A × ℝ => q x.1 (cl x.2)) := continuous_eval.measurable.comp
        ((hqm.comp measurable_fst).prodMk (hmCl.comp measurable_snd))
      have hmg : Measurable g := ((u e).continuous.measurable.comp (hmCl.comp measurable_snd)).mul hmq
      have hPre {f : A × ℝ → ℝ} (hf : Measurable f) (b' : ℝ) :
          Measurable (fun x => ∫ s in Ioc (a k).val b',f (x,s)) := by
        have hB : MeasurableSet ((Prod.snd : A × ℝ → ℝ) ⁻¹' Ioc (a k).val b') :=
          measurable_snd measurableSet_Ioc
        have hInt := ((hf.indicator hB).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
        convert hInt using 1
        funext x
        rw [← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        exact ae_of_all _ fun s => by
          change (Ioc (a k).val b').indicator (fun r => f (x,r)) s =
            (Prod.snd ⁻¹' Ioc (a k).val b').indicator f (x,s)
          by_cases h : s ∈ Ioc (a k).val b'
          · rw [indicator_of_mem h,indicator_of_mem (show (x,s) ∈ _ from h)]
          · rw [indicator_of_notMem h,indicator_of_notMem (show (x,s) ∉ _ from h)]
      exact (hPre hmg (min t.val.val (b k).val)).div (Real.continuous_sqrt.measurable.comp
        (hPre hmq (b k).val))
    have hmY (t : B) : Measurable (Y t) := by
      have hr := (ContinuousMap.measurable_eval t.val).comp ((measurable_pi_apply (e,k)).comp hmR)
      exact hr.add (((hLoadm t).comp measurable_fst).mul ((measurable_pi_apply k).comp hmZ))
    have hcX : ∀ᵐ z ∂ν.prod μ, Continuous (X · z) :=
      (hJc (.inl (e,k))).mono (fun _ h => h.comp continuous_subtype_val)
    have hcY (z : A × Ω) : Continuous (Y · z) := by
      have hg : Continuous (fun s : ℝ => u e (cl s)*q z.1 (cl s)) :=
        ((u e).continuous.comp cl.continuous).mul ((q z.1).continuous.comp cl.continuous)
      have hPrim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hg.intervalIntegrable a b) (a k).val
      have hC : Continuous (fun t : B => (∫ s in (a k).val..t.val.val,u e (cl s)*q z.1 (cl s))/
          Real.sqrt (clock z.1 k)) :=
        (hPrim.comp (continuous_subtype_val.comp continuous_subtype_val)).div_const _
      have he (t : B) : (∫ s in (a k).val..t.val.val,u e (cl s)*q z.1 (cl s))/
          Real.sqrt (clock z.1 k) = loading e k t.val z.1 := by
        simp only [loading,min_eq_left (show t.val.val ≤ (b k).val from t.2.2),intervalIntegral.integral_of_le t.2.1]
      simp_rw [he] at hC
      exact ((R z (e,k)).continuous.comp continuous_subtype_val).add (hC.mul continuous_const)
    have hEq : ∀ᵐ x ∂ν, ∀ᵐ ω ∂μ, ∀ t, X t (x,ω) = Y t (x,ω) := by
      filter_upwards [hRep] with x hx
      filter_upwards [hx] with ω hω
      exact fun t => hω e k t.val
    have hE := DufetelleMath.MeasureTheory.ae_prod_continuous_eq_of_ae_fiber_continuous_eq ν μ X Y
      (fun t => hJm (.inl (e,k)) t.val) hmY hcX (ae_of_all _ hcY) hEq
    exact hE.mono (fun z hz t ht => hz ⟨t,ht⟩)
  have hi : ∀ᵐ z ∂ν.prod μ, ∀ e k t, t ∈ Icc (a k) (b k) →
      N e z t-N e z (a k) = J (.inl (e,k)) t z :=
    ae_all_iff.mpr (fun e => ae_all_iff.mpr (hIncr e))
  have hr : ∀ᵐ z ∂ν.prod μ, ∀ e k t, t ∈ Icc (a k) (b k) →
      J (.inl (e,k)) t z = R z (e,k) t+loading e k t z.1*Z z k :=
    ae_all_iff.mpr (fun e => ae_all_iff.mpr (hRes e))
  filter_upwards [hi,hr] with z hIz hRz
  intro e k t ht
  rw [hIz e k t ht,hRz e k t ht,mul_comm]

/-- A countable family of actual variance-clock noises has common cell
reserves. The whole vector of reserves is independent of the factor
and all residual paths, and the loading is linear in the height. -/
theorem exists_actual_varianceClock_cell_noise_family_decomposition
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E] [Fintype K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : K → Icc (0 : ℝ) d.T) (hab : ∀ k, a k < b k)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : A → C(Icc (0 : ℝ) d.T,ℝ)) (hqm : Measurable q) (hq : ∀ x t, 0 < q x t)
    (u : E → C(Icc (0 : ℝ) d.T,ℝ)) (N : E → A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (z : A × Ω) => W t z.2
    let f := fun e t (x : A) => u e t*Real.sqrt (q x t)
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q x s)) t
    let U := fun e k t x => (Ioc (a k) (b k)).indicator (fun s => f e s x) t
    let F : (E × K ⊕ K) → I → A → ℝ := Sum.elim (fun i => U i.1 i.2) V
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q x (cl s)
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    let loading := fun e k (t : I) x =>
      (∫ s in Ioc (a k).val (min t.val (b k).val),u e (cl s)*q x (cl s))/Real.sqrt (clock x k)
    (∀ e, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => f e (cl s) z.1) (fun t z => N e z t)) →
    (∀ e, Martingale (fun t z => N e z t) 𝒢 (ν.prod μ)) →
    ∀ J : (E × K ⊕ K) → I → A × Ω → ℝ,
    (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ z ∂ν.prod μ, Continuous (J i · z)) →
    (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => F i (cl s) z.1) (J i)) →
    (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    ∃ (Z : A × Ω → K → ℝ) (R : A × Ω → E × K → C(I,ℝ)), Measurable Z ∧ Measurable R ∧
      (∀ z k, Z z k = J (.inr k) tT z/Real.sqrt (clock z.1 k)) ∧
      (ν.prod μ).map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧
      IndepFun Z (fun z => (z.1,R z)) (ν.prod μ) ∧
      ∀ᵐ z ∂ν.prod μ, ∀ e k t, t ∈ Icc (a k) (b k) →
        N e z t-N e z (a k) = R z (e,k) t + Z z k*loading e k t z.1 := by
  intro I cl 𝒢 Wp f V U F clock tT loading
  have hMass (x : A) (k : K) : 0 < clock x k := by
    have hk : (a k).val < (b k).val := hab k
    have hCont : Continuous (fun s => q x (cl s)) := (q x).continuous.comp cl.continuous
    have h := intervalIntegral.intervalIntegral_pos_of_pos (hCont.intervalIntegrable (μ := volume) _ _)
      (fun s => hq x (cl s)) hk
    rwa [intervalIntegral.integral_of_le hk.le] at h
  exact exists_actual_varianceClock_cell_noise_family_decomposition_of_positive_clock
    d hT ν μ ℱ W hW hQ hWg hWc a b hCells q hqm (fun x t => (hq x t).le) u N hMass

/-- The independent-driver increments of the actual variance-clock noise
are a continuous residual plus a single standard Gaussian reserve on
each cell. The vector of reserves is independent of the factor and of
the residuals jointly. -/
theorem exists_actual_varianceClock_cell_noise_decomposition
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Fintype K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : K → Icc (0 : ℝ) d.T) (hab : ∀ k, a k < b k)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : A → C(Icc (0 : ℝ) d.T,ℝ)) (hqm : Measurable q) (hq : ∀ x t, 0 < q x t)
    (u : C(Icc (0 : ℝ) d.T,ℝ)) (N : A × Ω → C(Icc (0 : ℝ) d.T,ℝ)) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let 𝒢 := revealedFactorFiltration (A := A) ℱ
    let Wp := fun t (z : A × Ω) => W t z.2
    let f := fun t (x : A) => u t*Real.sqrt (q x t)
    let V := fun k t x => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q x s)) t
    let U := fun k t x => (Ioc (a k) (b k)).indicator (fun s => f s x) t
    let F : (Unit × K ⊕ K) → I → A → ℝ := Sum.elim (fun i => U i.2) V
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q x (cl s)
    let loading := fun k (t : I) x =>
      (∫ s in Ioc (a k).val (min t.val (b k).val),u (cl s)*q x (cl s))/Real.sqrt (clock x k)
    (d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => f (cl s) z.1) (fun t z => N z t)) →
    (Martingale (fun t z => N z t) 𝒢 (ν.prod μ)) →
    ∀ J : (Unit × K ⊕ K) → I → A × Ω → ℝ,
    (∀ i t, Measurable (J i t)) → (∀ i, ∀ᵐ z ∂ν.prod μ, Continuous (J i · z)) →
    (∀ i, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) 𝒢 Wp
      (fun s z => F i (cl s) z.1) (J i)) →
    (∀ i, Martingale (J i) 𝒢 (ν.prod μ)) →
    ∃ (Z : A × Ω → K → ℝ) (R : A × Ω → K → C(I,ℝ)), Measurable Z ∧ Measurable R ∧
      (ν.prod μ).map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧
      IndepFun Z (fun z => (z.1,R z)) (ν.prod μ) ∧
      ∀ᵐ z ∂ν.prod μ, ∀ k t, t ∈ Icc (a k) (b k) →
        N z t-N z (a k) = R z k t + Z z k*loading k t z.1 := by
  intro I cl 𝒢 Wp f V U F clock loading hN hNM J hJm hJc hJ hJM
  obtain ⟨Z,R,hmZ,hmR,_,hLaw,hInd,hEq⟩ := exists_actual_varianceClock_cell_noise_family_decomposition
    d hT ν μ ℱ W hW hQ hWg hWc a b hab hCells q hqm hq
    (fun (_ : Unit) => u) (fun _ => N) (fun _ => hN) (fun _ => hNM) J hJm hJc hJ hJM
  let select (r : Unit × K → C(I,ℝ)) (k : K) := r ((),k)
  have hmSelect : Measurable select := Measurable.of_eval (fun k => measurable_pi_apply ((),k))
  have hmBackground : Measurable (fun z : A × (Unit × K → C(I,ℝ)) => (z.1,select z.2)) :=
    measurable_fst.prodMk (hmSelect.comp measurable_snd)
  exact ⟨Z,select ∘ R,hmZ,hmSelect.comp hmR,hLaw,hInd.comp measurable_id hmBackground,
    hEq.mono (fun _ h => h ())⟩

/-- A finite family of noise decompositions gives the decomposition of
every linear combination on the same full-measure set. The reserves
remain fixed when the height coefficients vary. -/
theorem ae_varianceClock_cell_noise_linear_combinations
    {A Ω E K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Fintype E]
    (ν : Measure (A × Ω)) {T : ℝ} (hT : 0 ≤ T)
    (a b : K → Icc (0 : ℝ) T)
    (q : A → C(Icc (0 : ℝ) T,ℝ)) (u : E → C(Icc (0 : ℝ) T,ℝ))
    (N : E → A × Ω → C(Icc (0 : ℝ) T,ℝ)) (Z : A × Ω → K → ℝ)
    (R : A × Ω → E × K → C(Icc (0 : ℝ) T,ℝ)) :
    let cl := projIcc 0 T hT
    let clock := fun x k => ∫ s in Ioc (a k).val (b k).val,q x (cl s)
    (∀ᵐ z ∂ν, ∀ e k t, t ∈ Icc (a k) (b k) →
        N e z t-N e z (a k) = R z (e,k) t + Z z k*
          ((∫ s in Ioc (a k).val t.val,u e (cl s)*q z.1 (cl s))/Real.sqrt (clock z.1 k))) →
    ∀ᵐ z ∂ν, ∀ (c : E → ℝ) k t, t ∈ Icc (a k) (b k) →
      (∑ e,c e*(N e z t-N e z (a k))) = (∑ e,c e*R z (e,k) t) +
        Z z k*((∫ s in Ioc (a k).val t.val,(∑ e,c e*u e (cl s))*q z.1 (cl s))/Real.sqrt (clock z.1 k)) := by
  classical
  intro cl clock hEq
  filter_upwards [hEq] with z hz
  intro c k t ht
  let f := fun e : E => fun s : ℝ => c e*(u e (cl s)*q z.1 (cl s))
  let σ := volume.restrict (Ioc (a k).val t.val)
  have hf (e : E) : Integrable (f e) σ := by
    have hc : Continuous (f e) := continuous_const.mul (((u e).continuous.comp continuous_projIcc).mul
      ((q z.1).continuous.comp continuous_projIcc))
    exact hc.integrableOn_Ioc
  have he₁ : (∑ e,∫ s,f e s ∂σ) = ∫ s,(∑ e,c e*u e (cl s))*q z.1 (cl s) ∂σ := by
    rw [← integral_finsetSum _ (fun e _ => hf e)]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by simp only [f,Finset.sum_mul,mul_assoc])
  calc
    _ = ∑ e,c e*(R z (e,k) t + Z z k*
        ((∫ s in Ioc (a k).val t.val,u e (cl s)*q z.1 (cl s))/Real.sqrt (clock z.1 k))) :=
      Finset.sum_congr rfl (fun e _ => by rw [hz e k t ht])
    _ = (∑ e,c e*R z (e,k) t) + Z z k*((∑ e,∫ s,f e s ∂σ)/Real.sqrt (clock z.1 k)) := by
      simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [f,σ,integral_const_mul]
      ring
    _ = _ := by rw [he₁]

end DufetelleMath.MathematicalFinance
