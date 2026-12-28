/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DeterministicItoGaussianReserves
import LSV.ScalarPathBracketTime

/-! Gaussian reserve loadings on the disjoint cells of a deterministic variance clock. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open LSV

/-- The covariance with the reserve on one clock cell is the cumulative
clock weighted by height, stopped at the end of the cell. -/
theorem varianceClock_cell_gaussian_loading {T : ℝ} (hT : 0 ≤ T)
    (a b t : Icc (0 : ℝ) T) (u q : Icc (0 : ℝ) T → ℝ) (hq : ∀ s, 0 ≤ q s) :
    let cl := scalarTimeClamp T hT
    let R := (Ioc a b).indicator (fun s => Real.sqrt (q s))
    let U := (Ioc a b).indicator (fun s => u s*Real.sqrt (q s))
    (∫ s in Ioc 0 t.val,U (cl s)*R (cl s)) =
      ∫ s in Ioc a.val (min t.val b.val),u (cl s)*q (cl s) := by
  intro cl R U
  let G := fun s => u (cl s)*q (cl s)
  have hEq : (∫ s in Ioc 0 t.val,U (cl s)*R (cl s)) =
      ∫ s in Ioc 0 t.val,(Ioc a.val b.val).indicator G s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hcl : (cl s).val = s :=
      scalarTimeClamp_value T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
    have hmem : cl s ∈ Ioc a b ↔ s ∈ Ioc a.val b.val := by
      change (a.val < (cl s).val ∧ (cl s).val ≤ b.val) ↔ _
      rw [hcl]
      rfl
    by_cases h : s ∈ Ioc a.val b.val
    · simp only [U,R,indicator_of_mem (hmem.mpr h),indicator_of_mem h,G]
      rw [mul_assoc,Real.mul_self_sqrt (hq _)]
    · simp only [U,R,indicator_of_notMem (hmem.not.mpr h),indicator_of_notMem h,zero_mul]
  rw [hEq,setIntegral_indicator measurableSet_Ioc,Set.Ioc_inter_Ioc,max_eq_right a.2.1]

/-- The reserve energy on a cell is its clock mass. -/
theorem varianceClock_cell_gaussian_energy {T : ℝ} (hT : 0 ≤ T)
    (a b : Icc (0 : ℝ) T) (q : Icc (0 : ℝ) T → ℝ) (hq : ∀ s, 0 ≤ q s) :
    let cl := scalarTimeClamp T hT
    let R := (Ioc a b).indicator (fun s => Real.sqrt (q s))
    (∫ s in Ioc 0 T,(R (cl s))^2) = ∫ s in Ioc a.val b.val,q (cl s) := by
  simpa only [one_mul,pow_two,min_eq_right b.2.2] using
    varianceClock_cell_gaussian_loading hT a b ⟨T,hT,le_rfl⟩ (fun _ => 1) q hq

/-- On disjoint clock cells a vector of independent standard Gaussians
drives the reserved part of the actual Itô noises. Each cell's loading
depends only on the weighted clock accumulated within that cell. -/
theorem exists_varianceClock_cell_gaussian_reserves
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω E K : Type*} [MeasurableSpace Ω] [Fintype K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (a b : K → Icc (0 : ℝ) d.T)
    (hCells : ∀ j k, j ≠ k → Disjoint (Ioc (a j) (b j)) (Ioc (a k) (b k)))
    (q : Icc (0 : ℝ) d.T → ℝ) (hq : Measurable q) (Q : ℝ)
    (hqBounds : ∀ s, q s ∈ Icc 0 Q)
    (u : E → Icc (0 : ℝ) d.T → ℝ) (hu : ∀ e, Measurable (u e)) (H : E → ℝ)
    (hH : ∀ e, 0 ≤ H e) (huBound : ∀ e s, |u e s| ≤ H e)
    (hA : ∀ k, 0 < ∫ s in Ioc (a k).val (b k).val, q (scalarTimeClamp d.T hT.le s)) :
    let I := Icc (0 : ℝ) d.T
    let cl := scalarTimeClamp d.T hT.le
    let U := fun (e : E) k => (Ioc (a k) (b k)).indicator (fun s => u e s*Real.sqrt (q s))
    let V := fun k => (Ioc (a k) (b k)).indicator (fun s => Real.sqrt (q s))
    let A := fun k => ∫ s in Ioc (a k).val (b k).val,q (cl s)
    let B := fun (e : E) k (t : I) =>
      ∫ s in Ioc (a k).val (min t.val (b k).val),u e (cl s)*q (cl s)
    ∃ (J : E → K → I → Ω → ℝ) (G : K → I → Ω → ℝ) (Z : Ω → K → ℝ)
        (R : Ω → E × K → C(I,ℝ)),
      (∀ e k, d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => U e k (cl s)) (J e k)) ∧
      (∀ k, d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => V k (cl s)) (G k)) ∧
      (∀ ω k, Z ω k = G k ⟨d.T,hT.le,le_rfl⟩ ω/Real.sqrt (A k)) ∧
      μ.map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧ Measurable R ∧ IndepFun Z R μ ∧
      ∀ e k, ∀ᵐ ω ∂μ, ∀ t, J e k t ω = R ω (e,k) t+B e k t/Real.sqrt (A k)*Z ω k := by
  classical
  intro I cl U V A B
  let f : (E × K ⊕ K) → I → ℝ := Sum.elim (fun i => U i.1 i.2) V
  let C : (E × K ⊕ K) → ℝ :=
    Sum.elim (fun i => H i.1*Real.sqrt Q) (fun _ => Real.sqrt Q)
  have hS : Measurable (fun s => Real.sqrt (q s)) := Real.continuous_sqrt.measurable.comp hq
  have hf (i : E × K ⊕ K) : Measurable (f i) := by
    cases i with
    | inl p => exact ((hu p.1).mul hS).indicator measurableSet_Ioc
    | inr k => exact hS.indicator measurableSet_Ioc
  have hC (i : E × K ⊕ K) : 0 ≤ C i := by
    cases i with
    | inl p => exact mul_nonneg (hH p.1) (Real.sqrt_nonneg _)
    | inr k => exact Real.sqrt_nonneg _
  have hBound (i : E × K ⊕ K) (s : I) : |f i s| ≤ C i := by
    have hsq := Real.sqrt_le_sqrt (hqBounds s).2
    cases i with
    | inl p =>
      change |U p.1 p.2 s| ≤ H p.1*Real.sqrt Q
      by_cases hs : s ∈ Ioc (a p.2) (b p.2)
      · dsimp only [U]
        rw [indicator_of_mem hs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul (huBound p.1 s) hsq (Real.sqrt_nonneg _) (hH _)
      · simpa only [U,indicator_of_notMem hs,abs_zero] using mul_nonneg (hH p.1) (Real.sqrt_nonneg Q)
    | inr k =>
      change |V k s| ≤ Real.sqrt Q
      by_cases hs : s ∈ Ioc (a k) (b k)
      · simpa only [V,indicator_of_mem hs,abs_of_nonneg (Real.sqrt_nonneg _)] using hsq
      · simpa only [V,indicator_of_notMem hs,abs_zero] using Real.sqrt_nonneg Q
  have hZero {j k : K} (hjk : j ≠ k) (v w : I → ℝ) (s : I) :
      (Ioc (a j) (b j)).indicator v s*(Ioc (a k) (b k)).indicator w s = 0 := by
    by_cases hs : s ∈ Ioc (a j) (b j)
    · exact by rw [indicator_of_notMem (fun hk => Set.disjoint_left.mp (hCells j k hjk) hs hk),mul_zero]
    · rw [indicator_of_notMem hs,zero_mul]
  have hMass (k : K) : (∫ s in Ioc 0 d.T,(V k (scalarTimeClamp d.T hT.le s))^2) = A k :=
    varianceClock_cell_gaussian_energy hT.le (a k) (b k) q (fun s => (hqBounds s).1)
  obtain ⟨J,Z,R,hJ,_,hZ,hLaw,hmR,hInd,hRep⟩ := exists_deterministic_Ito_orthogonal_reserves
    d hT μ ℱ W hW hQ hWg hWc f hf C hC hBound Sum.inr
    (fun k => (hMass k).symm ▸ hA k)
    (fun j k hjk s => by
      simpa only [f,Sum.elim_inr,V] using
        hZero hjk (fun s => Real.sqrt (q s)) (fun s => Real.sqrt (q s)) s)
  let D (r : (E × K ⊕ K) → C(I,ℝ)) (i : E × K) := r (.inl i)
  have hmD : Measurable D := Measurable.of_eval (fun i => measurable_pi_apply (Sum.inl i : E × K ⊕ K))
  refine ⟨fun e k => J (.inl (e,k)),fun k => J (.inr k),Z,D ∘ R,
    fun e k => (hJ (.inl (e,k))).2.2,fun k => (hJ (.inr k)).2.2,?_ ,
    hLaw,hmD.comp hmR,hInd.comp measurable_id hmD,?_⟩
  · intro ω k
    simpa only [f,Sum.elim_inr,hMass] using hZ ω k
  · intro e k
    filter_upwards [hRep (.inl (e,k))] with ω hω
    intro t
    have hB : (∫ s in Ioc 0 t.val,
        U e k (scalarTimeClamp d.T hT.le s)*V k (scalarTimeClamp d.T hT.le s)) = B e k t :=
      varianceClock_cell_gaussian_loading hT.le (a k) (b k) t (u e) q (fun s => (hqBounds s).1)
    have hSame := hω t
    simp only [f,Sum.elim_inr,Sum.elim_inl,hMass] at hSame
    rw [Finset.sum_eq_single k] at hSame
    · simpa only [hB,D,Function.comp_apply] using hSame
    · intro j _ hj
      have hz : (∫ s in Ioc 0 t.val,U e k (cl s)*V j (cl s)) = 0 := by
        simp only [U,V,hZero hj.symm,integral_zero]
      rw [hz,zero_div,zero_mul]
    · exact fun hk => (hk (mem_univ _)).elim

end DufetelleMath.MathematicalFinance
