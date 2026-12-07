import Foundations.MeasureTheory.HalfOpenCellColumns
import Foundations.MeasureTheory.HalfOpenCellIntegral
import Foundations.Optimization.AffineDomination

/-! From physical one-fixing laws to point, lateral and tail columns. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

namespace HalfOpenPartition

variable {I : Type*} (P : DufetelleMath.MeasureTheory.HalfOpenPartition I)

/-- The cells of the outer program exclude the physical value at the left endpoint. -/
def openPart (i : I) : Set ℝ := {x | x ∈ P.cell i} \ {(P.cell i).lower}

theorem measurableSet_openPart (i : I) : MeasurableSet (openPart P i) :=
  (P.cell i).measurableSet.diff (measurableSet_singleton _)

end HalfOpenPartition

/-- A payoff gives a point value and a one-sided affine piece on every cell. -/
structure OneFixingAffinePieces (I : Type*) where
  point : I → ℝ
  openLine : I → AffineLine ℝ

namespace OneFixingAffinePieces

variable {I : Type*} (P : HalfOpenPartition I)

def Compatible (f : ℝ → ℝ) (p : OneFixingAffinePieces I) : Prop :=
  (∀ i, f (P.cell i).lower = p.point i) ∧
  ∀ i x, x ∈ HalfOpenPartition.openPart P i → f x = (p.openLine i).eval x

/-- The coefficient of a point mass, an endpoint limit or the recession column. -/
noncomputable def columnValue (p : OneFixingAffinePieces I) : I ⊕ (I × Bool) → ℝ
  | .inl i => p.point i
  | .inr (i, b) => (p.openLine i).intercept * (P.cell i).columnMass b +
      (p.openLine i).slope * (P.cell i).columnMoment b

end OneFixingAffinePieces

namespace OneFixingOuterColumns

variable {I : Type*} [Fintype I] (P : HalfOpenPartition I)

/-- The physical atoms at the cuts and the moment coordinates on every open cell. -/
noncomputable def weights (μ : Measure ℝ) : I ⊕ (I × Bool) → ℝ
  | .inl i => μ.real {(P.cell i).lower}
  | .inr (i, b) =>
    let s := HalfOpenPartition.openPart P i
    (P.cell i).columnAmount (μ.real s) (∫ x in s, x ∂μ) b

omit [Fintype I] in
private theorem valid_openPart (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Integrable (id : ℝ → ℝ) μ) (i : I) :
    (P.cell i).ValidMoments (μ.real (HalfOpenPartition.openPart P i))
      (∫ x in HalfOpenPartition.openPart P i, x ∂μ) :=
  HalfOpenCell.validMoments_of_integral h.restrict
    ((ae_restrict_iff' (HalfOpenPartition.measurableSet_openPart P i)).mpr
      (Filter.Eventually.of_forall fun _ h => h.1))

omit [Fintype I] in
theorem weights_nonnegative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Integrable (id : ℝ → ℝ) μ) (c : I ⊕ (I × Bool)) :
    0 ≤ weights P μ c := by
  rcases c with i | ⟨i, b⟩
  · exact measureReal_nonneg
  · exact (P.cell i).columnAmount_nonneg (valid_openPart P μ h i) b

private theorem sum_integral_cells (μ : Measure ℝ) (hn : ∀ᵐ x ∂μ, 0 ≤ x)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∑ i, ∫ x in {x | x ∈ P.cell i}, f x ∂μ = ∫ x, f x ∂μ := by
  classical
  let C (i : I) := {x : ℝ | x ∈ P.cell i}
  have hm (i : I) : MeasurableSet (C i) := (P.cell i).measurableSet
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hxi hxj =>
      hij ((P.index_eq_of_mem hxi).symm.trans (P.index_eq_of_mem hxj))
  have hu : (⋃ i, C i) = Ici 0 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici]
    exact ⟨fun ⟨i, hi⟩ => (P.nonnegative i).trans hi.1,
      fun hx => ⟨P.index x, P.mem_index hx⟩⟩
  change (∑ i, ∫ x in C i, f x ∂μ) = ∫ x, f x ∂μ
  rw [← integral_iUnion_fintype hm hd (fun _ => hf.restrict), hu]
  rw [Measure.restrict_eq_self_of_ae_mem (s := Ici (0 : ℝ)) hn]

/-- Every payoff compatible with the split grid has the same value after
aggregation, with the physical atoms identified separately from one-sided limits. -/
theorem integral_eq_dot_weights (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) (hi : Integrable (id : ℝ → ℝ) μ)
    (f : ℝ → ℝ) (hf : Integrable f μ) (p : OneFixingAffinePieces I)
    (hp : p.Compatible P f) :
    ∫ x, f x ∂μ = dot (p.columnValue P) (weights P μ) := by
  classical
  rw [← sum_integral_cells P μ hn hf]
  have hcell (i : I) :
      ∫ x in {x | x ∈ P.cell i}, f x ∂μ =
        p.point i * μ.real {(P.cell i).lower} +
          ∑ b, p.columnValue P (.inr (i, b)) * weights P μ (.inr (i, b)) := by
    let s := HalfOpenPartition.openPart P i
    have hu : {(P.cell i).lower} ∪ s = {x | x ∈ P.cell i} := by
      ext x
      by_cases h : x = (P.cell i).lower
      · subst x
        simp [s, HalfOpenPartition.openPart, HalfOpenCell.lower_mem]
      · simp [s, HalfOpenPartition.openPart, h]
    have hdis : Disjoint ({(P.cell i).lower} : Set ℝ) s :=
      disjoint_sdiff_right
    have hlin : (∫ x in s, f x ∂μ) = ∫ x in s, (p.openLine i).eval x ∂μ := by
      exact setIntegral_congr_fun (HalfOpenPartition.measurableSet_openPart P i) (hp.2 i)
    rw [← hu, setIntegral_union hdis (HalfOpenPartition.measurableSet_openPart P i)
      hf.restrict hf.restrict, Measure.restrict_singleton, integral_smul_measure,
      integral_dirac, hp.1, hlin]
    simp only [OneFixingAffinePieces.columnValue, weights,
      (P.cell i).sum_columnAffine_mul_amount (valid_openPart P μ hi i)]
    unfold AffineLine.eval
    have hm : IntegrableOn (fun x : ℝ => (p.openLine i).slope * x) s μ := hi.restrict.const_mul _
    rw [integral_add hm (integrable_const _), integral_const_mul, setIntegral_const]
    simp only [Measure.real, smul_eq_mul, s]
    ring
  simp only [hcell, dot, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
    OneFixingAffinePieces.columnValue, weights]

end OneFixingOuterColumns

end DufetelleMath.MathematicalFinance
