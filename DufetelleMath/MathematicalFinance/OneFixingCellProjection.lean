/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutButterfly
import Mathlib.Order.Filter.Finite

/-!
# Projection of a physical one-fixing cell to its endpoints

Project the mass in the open cell, leaving the measure on its complement.
This preserves probability, the first moment and the expectation of
every payoff affine on the closed cell, including every exterior put.
-/

open MeasureTheory Set

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private noncomputable def cellMass (μ : Measure ℝ) (l r : ℝ) : ℝ :=
  μ.real (Ioo l r)

private noncomputable def cellMoment (μ : Measure ℝ) (l r : ℝ) : ℝ :=
  ∫ x in Ioo l r, x ∂μ

/-- Collapse the open cell barycentrically, keeping its boundary atoms and the outside law. -/
noncomputable def projectOpenCell (μ : Measure ℝ) (l r : ℝ) : Measure ℝ :=
  μ.restrict (Ioo l r)ᶜ +
    (ENNReal.ofReal (lowerAtomMass l r (cellMass μ l r) (cellMoment μ l r)) • Measure.dirac l +
    ENNReal.ofReal (upperAtomMass l r (cellMass μ l r) (cellMoment μ l r)) • Measure.dirac r)

private theorem cell_moment_bounds {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (l r : ℝ) :
    l * cellMass μ l r ≤ cellMoment μ l r ∧ cellMoment μ l r ≤ r * cellMass μ l r := by
  have ha := ae_restrict_mem (μ := μ) (measurableSet_Ioo (a := l) (b := r))
  have hl : (fun _ : ℝ => l) ≤ᵐ[μ.restrict (Ioo l r)] id := ha.mono fun _ hx => hx.1.le
  have hr : id ≤ᵐ[μ.restrict (Ioo l r)] (fun _ : ℝ => r) := ha.mono fun _ hx => hx.2.le
  constructor
  · simpa [cellMass, cellMoment, setIntegral_const, smul_eq_mul, mul_comm] using
      integral_mono_ae (integrable_const l) hμ.restrict hl
  · simpa [cellMass, cellMoment, setIntegral_const, smul_eq_mul, mul_comm] using
      integral_mono_ae hμ.restrict (integrable_const r) hr

theorem integrable_projectOpenCell {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (l r : ℝ) :
    Integrable f (projectOpenCell μ l r) := by
  have hil : Integrable f (Measure.dirac l) := integrable_dirac (by finiteness)
  have hir : Integrable f (Measure.dirac r) := integrable_dirac (by finiteness)
  exact hf.restrict.add_measure ((hil.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hir.smul_measure ENNReal.ofReal_ne_top))

/-- Projection preserves the integral of each affine-on-cell payoff under the original law. -/
theorem integral_projectOpenCell_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {l r : ℝ} (hlr : l ≤ r)
    (hμ : Integrable (id : ℝ → ℝ) μ) {f : ℝ → ℝ} (hf : Integrable f μ) (a b : ℝ)
    (hcell : ∀ x ∈ Icc l r, f x = a + b * x) :
    ∫ x, f x ∂projectOpenCell μ l r = ∫ x, f x ∂μ := by
  let n := cellMass μ l r
  let z := cellMoment μ l r
  let p := lowerAtomMass l r n z
  let q := upperAtomMass l r n z
  have hn : 0 ≤ n := measureReal_nonneg
  have hmoment := cell_moment_bounds hμ l r
  have hp : 0 ≤ p := lowerAtomMass_nonneg hlr hn hmoment.2
  have hq : 0 ≤ q := upperAtomMass_nonneg hlr hmoment.1
  have hm : p + q = n := atomMass_sum _ _ _ _
  have hz : l * p + r * q = z := atomMass_moment hmoment.1 hmoment.2
  have hil : Integrable f (Measure.dirac l) := integrable_dirac (by finiteness)
  have hir : Integrable f (Measure.dirac r) := integrable_dirac (by finiteness)
  have hleft := hil.smul_measure (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hright := hir.smul_measure (c := ENNReal.ofReal q) ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(μ.restrict (Ioo l r)ᶜ +
    (ENNReal.ofReal p • Measure.dirac l + ENNReal.ofReal q • Measure.dirac r))) =
      ∫ x, f x ∂μ
  rw [integral_add_measure hf.restrict (hleft.add_measure hright), integral_add_measure hleft hright,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
  have hlocal : ∫ x in Ioo l r, f x ∂μ = a * n + b * z := by
    have he : f =ᵐ[μ.restrict (Ioo l r)] fun x => a + b * x :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hcell _ ⟨hx.1.le, hx.2.le⟩
    rw [integral_congr_ae he]
    have hsplit := integral_add (μ := μ.restrict (Ioo l r))
      (integrable_const a) ((hμ.restrict (s := Ioo l r)).const_mul b)
    have hconst : ∫ _ in Ioo l r, a ∂μ = a * n := by
      simp [smul_eq_mul, mul_comm, n, cellMass]
    have hscaled : ∫ x in Ioo l r, b * id x ∂μ = b * z := integral_const_mul b id
    exact hsplit.trans (congrArg₂ (· + ·) hconst hscaled)
  rw [← integral_add_compl measurableSet_Ioo hf, hlocal, hcell l ⟨le_rfl, hlr⟩,
    hcell r ⟨hlr, le_rfl⟩]
  linear_combination a * hm + b * hz

theorem projectOpenCell_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {l r : ℝ} (hlr : l ≤ r) (hμ : Integrable (id : ℝ → ℝ) μ) :
    IsProbabilityMeasure (projectOpenCell μ l r) := by
  let n := cellMass μ l r
  let z := cellMoment μ l r
  let p := lowerAtomMass l r n z
  let q := upperAtomMass l r n z
  have hmoment := cell_moment_bounds hμ l r
  have hp : 0 ≤ p := lowerAtomMass_nonneg hlr measureReal_nonneg hmoment.2
  have hq : 0 ≤ q := upperAtomMass_nonneg hlr hmoment.1
  constructor
  change (μ.restrict (Ioo l r)ᶜ + (ENNReal.ofReal p • Measure.dirac l +
    ENNReal.ofReal q • Measure.dirac r)) univ = 1
  simp only [Measure.add_apply, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hp hq, atomMass_sum, show n = (μ (Ioo l r)).toReal from rfl,
    ENNReal.ofReal_toReal (measure_ne_top _ _), add_comm, measure_add_measure_compl measurableSet_Ioo,
    measure_univ]

/-- Every put with strike outside the open cell has the same price after projection. -/
theorem integral_put_projectOpenCell {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l r k : ℝ} (hlr : l ≤ r) (hμ : Integrable (id : ℝ → ℝ) μ) (hk : k ≤ l ∨ r ≤ k) :
    ∫ x, putPayoff k x ∂projectOpenCell μ l r = ∫ x, putPayoff k x ∂μ := by
  obtain hk | hk := hk
  · apply integral_projectOpenCell_eq hlr hμ (integrable_putPayoff hμ k) 0 0
    intro x hx
    simp [putPayoff, max_eq_right (sub_nonpos.mpr (hk.trans hx.1))]
  · apply integral_projectOpenCell_eq hlr hμ (integrable_putPayoff hμ k) k (-1)
    intro x hx
    change max (k - x) 0 = k + (-1) * x
    rw [max_eq_left (sub_nonneg.mpr (hx.2.trans hk))]
    ring

/-- A projected open cell contains no mass. -/
theorem projectOpenCell_openCell_zero (μ : Measure ℝ) (l r : ℝ) :
    projectOpenCell μ l r (Ioo l r) = 0 := by
  simp [projectOpenCell, Measure.restrict_apply measurableSet_Ioo, Measure.dirac_apply',
    measurableSet_Ioo]

/-- Projection leaves sets disjoint from the cell and its endpoints unchanged. -/
theorem projectOpenCell_apply_of_disjoint (μ : Measure ℝ) {l r : ℝ} {S : Set ℝ}
    (hs : MeasurableSet S) (hd : Disjoint S (Ioo l r))
    (hl : l ∉ S) (hr : r ∉ S) :
    projectOpenCell μ l r S = μ S := by
  have hS : S ∩ (Ioo l r)ᶜ = S :=
    inter_eq_left.mpr fun _ hx => disjoint_left.mp hd hx
  simp [projectOpenCell, Measure.restrict_apply hs, Measure.dirac_apply' _ hs, hl, hr, hS]

/-- Apply the open-cell projection to a finite list of cells. -/
noncomputable def projectOpenCells (μ : Measure ℝ) : List (ℝ × ℝ) → Measure ℝ
  | [] => μ
  | c :: tail => projectOpenCells (projectOpenCell μ c.1 c.2) tail

theorem integrable_projectOpenCells {μ : Measure ℝ} {cells : List (ℝ × ℝ)} {f : ℝ → ℝ}
    (hf : Integrable f μ) : Integrable f (projectOpenCells μ cells) := by
  induction cells generalizing μ with
  | nil => exact hf
  | cons c tail ih => exact ih (integrable_projectOpenCell hf _ _)

theorem projectOpenCells_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cells : List (ℝ × ℝ)} (hμ : Integrable (id : ℝ → ℝ) μ)
    (horder : ∀ c ∈ cells, c.1 ≤ c.2) : IsProbabilityMeasure (projectOpenCells μ cells) := by
  induction cells generalizing μ with
  | nil => exact inferInstanceAs (IsProbabilityMeasure μ)
  | cons c tail ih =>
    let _ : IsProbabilityMeasure (projectOpenCell μ c.1 c.2) :=
      projectOpenCell_probability (horder c (by simp)) hμ
    exact ih (integrable_projectOpenCell hμ _ _) (fun d hd => horder d (by simp [hd]))

/-- An iterated projection preserves the integral of each payoff affine on all its cells. -/
theorem integral_projectOpenCells_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cells : List (ℝ × ℝ)} {f : ℝ → ℝ} (hμ : Integrable (id : ℝ → ℝ) μ) (hf : Integrable f μ)
    (horder : ∀ c ∈ cells, c.1 ≤ c.2)
    (hcell : ∀ c ∈ cells, ∃ a b : ℝ, ∀ x ∈ Icc c.1 c.2, f x = a + b * x) :
    ∫ x, f x ∂projectOpenCells μ cells = ∫ x, f x ∂μ := by
  induction cells generalizing μ with
  | nil => rfl
  | cons c tail ih =>
    let _ : IsProbabilityMeasure (projectOpenCell μ c.1 c.2) :=
      projectOpenCell_probability (horder c (by simp)) hμ
    obtain ⟨a, b, hab⟩ := hcell c (by simp)
    exact (ih (integrable_projectOpenCell hμ _ _) (integrable_projectOpenCell hf _ _)
      (fun d hd => horder d (by simp [hd])) (fun d hd => hcell d (by simp [hd]))).trans
      (integral_projectOpenCell_eq (horder c (by simp)) hμ hf a b hab)

/-- With noninterfering cells, the whole projection removes every listed open cell. -/
theorem projectOpenCells_apply_zero (μ : Measure ℝ) {cells : List (ℝ × ℝ)} (target : ℝ × ℝ)
    (hdisj : ∀ c ∈ cells, c = target ∨
      (Disjoint (Ioo target.1 target.2) (Ioo c.1 c.2) ∧
        c.1 ∉ Ioo target.1 target.2 ∧ c.2 ∉ Ioo target.1 target.2))
    (hmem : target ∈ cells ∨ μ (Ioo target.1 target.2) = 0) :
    projectOpenCells μ cells (Ioo target.1 target.2) = 0 := by
  induction cells generalizing μ with
  | nil => exact hmem.resolve_left (by simp)
  | cons c tail ih =>
    refine ih (projectOpenCell μ c.1 c.2) (fun d hd => hdisj d (by simp [hd])) ?_
    rcases hdisj c (by simp) with rfl | ⟨hd, hl, hr⟩
    · exact Or.inr (projectOpenCell_openCell_zero μ _ _)
    · rcases hmem with hmem | hz
      · rcases List.mem_cons.mp hmem with hc | htail
        · subst c
          exact Or.inr (projectOpenCell_openCell_zero μ _ _)
        · exact Or.inl htail
      · exact Or.inr ((projectOpenCell_apply_of_disjoint μ measurableSet_Ioo hd hl hr).trans hz)

/-- Once adjacent cells have been projected away, the expected hat is exactly the atom mass. -/
theorem integral_putButterfly_eq_atom {μ : Measure ℝ} {l k r : ℝ} (hl : l < k) (hr : k < r)
    (hLeft : μ (Ioo l k) = 0) (hRight : μ (Ioo k r) = 0) :
    ∫ x, putButterfly l k r x ∂μ = μ.real {k} := by
  have hnl : ∀ᵐ x ∂μ, x ∉ Ioo l k := by
    apply ae_iff.mpr
    simp only [not_not]
    change μ (Ioo l k) = 0
    exact hLeft
  have hnr : ∀ᵐ x ∂μ, x ∉ Ioo k r := by
    apply ae_iff.mpr
    simp only [not_not]
    change μ (Ioo k r) = 0
    exact hRight
  have hEq : putButterfly l k r =ᵐ[μ] ({k} : Set ℝ).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hnl, hnr] with x hxl hxr
    rw [putButterfly_eq_hat hl hr]
    by_cases h₁ : x ≤ l
    · simp [h₁, (h₁.trans_lt hl).ne]
    by_cases h₂ : x ≤ k
    · have he : x = k := le_antisymm h₂ (le_of_not_gt fun hlt => hxl ⟨lt_of_not_ge h₁, hlt⟩)
      subst x
      simp [hl.not_ge, sub_ne_zero.mpr hl.ne']
    · have hge : r ≤ x := le_of_not_gt fun hlt => hxr ⟨lt_of_not_ge h₂, hlt⟩
      rcases hge.eq_or_lt with he | hlt
      · subst x
        simp [h₁, h₂, hr.ne']
      · simp [h₁, h₂, hlt.not_ge, ((lt_of_not_ge h₂).ne').symm]
  rw [integral_congr_ae hEq, integral_indicator (measurableSet_singleton k)]
  simp [Measure.real]

/-- Puts at grid strikes are unchanged by every projection whose open cell excludes the strike. -/
theorem integral_put_projectOpenCells {μ : Measure ℝ} [IsProbabilityMeasure μ] {cells : List (ℝ × ℝ)}
    (hμ : Integrable (id : ℝ → ℝ) μ) (k : ℝ)
    (horder : ∀ c ∈ cells, c.1 ≤ c.2)
    (hk : ∀ c ∈ cells, k ≤ c.1 ∨ c.2 ≤ k) :
    ∫ x, putPayoff k x ∂projectOpenCells μ cells = ∫ x, putPayoff k x ∂μ := by
  apply integral_projectOpenCells_eq hμ (integrable_putPayoff hμ k) horder
  intro c hc
  rcases hk c hc with hleft | hright
  · exact ⟨0, 0, fun x hx => by
      simp [putPayoff, max_eq_right (sub_nonpos.mpr (hleft.trans hx.1))]⟩
  · exact ⟨k, -1, fun x hx => by
      change max (k - x) 0 = k + (-1) * x
      rw [max_eq_left (sub_nonneg.mpr (hx.2.trans hright))]
      ring⟩

/-- After projecting the two adjacent open cells, the atom at their common vertex
has the mass of its normalized put butterfly under the original market law. -/
theorem projectOpenCells_atom_eq_putButterfly {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cells : List (ℝ × ℝ)} {l k r : ℝ} (hl : l < k) (hr : k < r)
    (hμ : Integrable (id : ℝ → ℝ) μ) (horder : ∀ c ∈ cells, c.1 ≤ c.2)
    (hgrid : ∀ c ∈ cells, ∀ strike ∈ ({l, k, r} : Set ℝ), strike ≤ c.1 ∨ c.2 ≤ strike)
    (hLeft : projectOpenCells μ cells (Ioo l k) = 0)
    (hRight : projectOpenCells μ cells (Ioo k r) = 0) :
    (projectOpenCells μ cells).real {k} = ∫ x, putButterfly l k r x ∂μ := by
  let _ : IsProbabilityMeasure (projectOpenCells μ cells) := projectOpenCells_probability hμ horder
  have hi := integrable_projectOpenCells (cells := cells) hμ
  rw [← integral_putButterfly_eq_atom hl hr hLeft hRight, integral_putButterfly _ hi,
    integral_putButterfly _ hμ,
    integral_put_projectOpenCells hμ l horder (fun d hd => hgrid d hd l (by simp)),
    integral_put_projectOpenCells hμ k horder (fun d hd => hgrid d hd k (by simp)),
    integral_put_projectOpenCells hμ r horder (fun d hd => hgrid d hd r (by simp))]

private theorem projectOpenCell_nonnegative {μ : Measure ℝ} {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) : ∀ᵐ x ∂projectOpenCell μ l r, 0 ≤ x := by
  rw [projectOpenCell, ae_add_measure_iff, ae_add_measure_iff]
  exact ⟨ae_restrict_of_ae hμ,
    Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hl) _,
    Measure.ae_smul_measure ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hr) _⟩

private theorem projectOpenCells_nonnegative {μ : Measure ℝ} {cells : List (ℝ × ℝ)}
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hcell : ∀ c ∈ cells, 0 ≤ c.1 ∧ 0 ≤ c.2) :
    ∀ᵐ x ∂projectOpenCells μ cells, 0 ≤ x := by
  induction cells generalizing μ with
  | nil => exact hμ
  | cons c tail ih =>
    have hc := hcell c (by simp)
    exact ih (projectOpenCell_nonnegative hc.1 hc.2 hμ) (fun d hd => hcell d (by simp [hd]))

namespace OneFixingMarket

variable {K : Type*} (market : OneFixingMarket K)

/-- Project to the endpoints of the chosen cells without changing the mean, the puts or the outside law. -/
noncomputable def projectGrid (μ : market.Law) (cells : List (ℝ × ℝ))
    (horder : ∀ c ∈ cells, c.1 ≤ c.2) (hleft : ∀ c ∈ cells, 0 ≤ c.1)
    (hstrikes : ∀ c ∈ cells, ∀ k, market.strikes k ≤ c.1 ∨ c.2 ≤ market.strikes k) :
    market.Law := by
  let ν := projectOpenCells (μ.val : Measure ℝ) cells
  have hp : IsProbabilityMeasure ν := projectOpenCells_probability μ.2.2.1 horder
  refine ⟨⟨ν, hp⟩, ?_, ?_, ?_, ?_⟩
  · exact projectOpenCells_nonnegative μ.2.1
      (fun c hc => ⟨hleft c hc, (hleft c hc).trans (horder c hc)⟩)
  · exact integrable_projectOpenCells μ.2.2.1
  · have hm := integral_projectOpenCells_eq μ.2.2.1 μ.2.2.1 horder
      (fun _ _ => ⟨0, 1, fun _ _ => by simp⟩)
    exact hm.trans μ.2.2.2.1
  · intro k
    change (market.quotes k).Contains (∫ x, putPayoff (market.strikes k) x ∂ν)
    dsimp only [ν]
    rw [integral_put_projectOpenCells μ.2.2.1 (market.strikes k) horder (fun d hd => hstrikes d hd k)]
    exact μ.2.2.2.2 k

theorem projectGrid_toMeasure (μ : market.Law) (cells : List (ℝ × ℝ))
    (horder : ∀ c ∈ cells, c.1 ≤ c.2) (hleft : ∀ c ∈ cells, 0 ≤ c.1)
    (hstrikes : ∀ c ∈ cells, ∀ k, market.strikes k ≤ c.1 ∨ c.2 ≤ market.strikes k) :
    ((market.projectGrid μ cells horder hleft hstrikes).val : Measure ℝ) =
      projectOpenCells (μ.val : Measure ℝ) cells := rfl

/-- A payoff vanishing outside cells emptied by projection has price zero under the projected law. -/
theorem projectGrid_price_eq_zero {μ : market.Law} {cells : List (ℝ × ℝ)}
    (horder : ∀ c ∈ cells, c.1 ≤ c.2) (hleft : ∀ c ∈ cells, 0 ≤ c.1)
    (hstrikes : ∀ c ∈ cells, ∀ k, market.strikes k ≤ c.1 ∨ c.2 ≤ market.strikes k)
    (hdisj : ∀ target ∈ cells, ∀ c ∈ cells, c = target ∨
      (Disjoint (Ioo target.1 target.2) (Ioo c.1 c.2) ∧ c.1 ∉ Ioo target.1 target.2 ∧
        c.2 ∉ Ioo target.1 target.2))
    (f : ℝ → ℝ) (hf : ∀ x, (∀ c ∈ cells, x ∉ Ioo c.1 c.2) → f x = 0) :
    market.price (market.projectGrid μ cells horder hleft hstrikes) f = 0 := by
  unfold price
  rw [market.projectGrid_toMeasure]
  classical
  have hae : ∀ᵐ x ∂projectOpenCells (μ.val : Measure ℝ) cells, ∀ c ∈ cells, x ∉ Ioo c.1 c.2 := by
    simp_rw [← List.mem_toFinset, Filter.eventually_all_finset]
    intro d hd
    have hmem : d ∈ cells := List.mem_toFinset.mp hd
    have hz := projectOpenCells_apply_zero (μ.val : Measure ℝ) d
      (hdisj d hmem) (Or.inl hmem)
    apply ae_iff.mpr
    simp only [not_not]
    change projectOpenCells (μ.val : Measure ℝ) cells (Ioo d.1 d.2) = 0
    exact hz
  rw [integral_congr_ae (hae.mono fun x hx => hf x hx)]
  simp

end OneFixingMarket

end DufetelleMath.MathematicalFinance
