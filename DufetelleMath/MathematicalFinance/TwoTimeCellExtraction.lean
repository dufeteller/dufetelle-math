import Foundations.MeasureTheory.HalfOpenCellIntegral
import DufetelleMath.MathematicalFinance.TwoTimeCellCompression
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Cell moments of an integrable two-time law

Measurable cell indices are functions of their respective observations.
The conditional-mean equation gives the first moment on each initial cell.
-/

open scoped BigOperators
open MeasureTheory

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private theorem sum_setIntegral_fibres {Ω K : Type*} [MeasurableSpace Ω]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    {label : Ω → K} (hl : Measurable label) :
    ∑ k : K, ∫ ω in label ⁻¹' {k}, f ω ∂μ = ∫ ω, f ω ∂μ := by
  classical
  have hm (k : K) : MeasurableSet (label ⁻¹' {k}) :=
    hl (measurableSet_singleton k)
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun k _ => hf.indicator (hm k))]
  apply integral_congr_ae
  filter_upwards with ω
  rw [Finset.sum_eq_single (label ω)]
  · simp
  · intro j _ hj
    exact Set.indicator_of_notMem (by simpa [eq_comm] using hj) _
  · simp

private theorem sum_rect_integral {Ω K : Type*} [MeasurableSpace Ω]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ)
    {label : Ω → K} (hl : Measurable label) :
    ∀ s : Set Ω, (∑ k : K, ∫ ω in s ∩ label ⁻¹' {k}, f ω ∂μ) = ∫ ω in s, f ω ∂μ := by
  intro s
  simpa only [Measure.restrict_restrict (hl (measurableSet_singleton _)), Set.inter_comm] using
    sum_setIntegral_fibres (μ := μ.restrict s) hf.restrict hl

namespace TwoTimeCellMoments

variable {Ω H I J : Type*} [MeasurableSpace Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  (initialCell : I → HalfOpenCell ℝ) (terminalCell : J → HalfOpenCell ℝ)
  (rowIndex : ℝ → I) (colIndex : ℝ → J)
  (X Y : H → Ω → ℝ) (μ : H → Measure Ω)

/-- Cell integrals for a family of two-time laws. -/
noncomputable def ofLaws : TwoTimeCellMoments ℝ H I J where
  initialCell := initialCell
  terminalCell := terminalCell
  mass h i j := (μ h).real ((rowIndex ∘ X h) ⁻¹' {i} ∩ (colIndex ∘ Y h) ⁻¹' {j})
  moment h i j := ∫ ω in (rowIndex ∘ X h) ⁻¹' {i} ∩ (colIndex ∘ Y h) ⁻¹' {j}, Y h ω ∂μ h

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem ofLaws_rowMass (h : H) (i : I) [IsFiniteMeasure (μ h)]
    (hcol : Measurable (colIndex ∘ Y h)) :
    (ofLaws initialCell terminalCell rowIndex colIndex X Y μ).rowMass h i =
      (μ h).real ((rowIndex ∘ X h) ⁻¹' {i}) := by
  simpa [ofLaws, rowMass, setIntegral_const] using
    sum_rect_integral (μ := μ h) (integrable_const (1 : ℝ)) hcol ((rowIndex ∘ X h) ⁻¹' {i})

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem ofLaws_rowMoment (h : H) (i : I) (hY : Integrable (Y h) (μ h))
    (hcol : Measurable (colIndex ∘ Y h)) :
    (ofLaws initialCell terminalCell rowIndex colIndex X Y μ).rowMoment h i =
      ∫ ω in (rowIndex ∘ X h) ⁻¹' {i}, Y h ω ∂μ h :=
  sum_rect_integral hY hcol _

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem ofLaws_colMass (h : H) (j : J) [IsFiniteMeasure (μ h)]
    (hrow : Measurable (rowIndex ∘ X h)) :
    (∑ i, (ofLaws initialCell terminalCell rowIndex colIndex X Y μ).mass h i j) =
      (μ h).real ((colIndex ∘ Y h) ⁻¹' {j}) := by
  simpa [ofLaws, Set.inter_comm, setIntegral_const] using
    sum_rect_integral (μ := μ h) (integrable_const (1 : ℝ)) hrow ((colIndex ∘ Y h) ⁻¹' {j})

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem ofLaws_colMoment (h : H) (j : J) (hY : Integrable (Y h) (μ h))
    (hrow : Measurable (rowIndex ∘ X h)) :
    (∑ i, (ofLaws initialCell terminalCell rowIndex colIndex X Y μ).moment h i j) =
      ∫ ω in (colIndex ∘ Y h) ⁻¹' {j}, Y h ω ∂μ h := by
  simpa only [ofLaws, Set.inter_comm] using
    sum_rect_integral hY hrow ((colIndex ∘ Y h) ⁻¹' {j})

theorem ofLaws_valid [∀ h, IsProbabilityMeasure (μ h)]
    (hX : ∀ h, Measurable (X h)) (hY : ∀ h, Measurable (Y h))
    (hrow : Measurable rowIndex) (hcol : Measurable colIndex)
    (hiX : ∀ h, Integrable (X h) (μ h)) (hiY : ∀ h, Integrable (Y h) (μ h))
    (hCX : ∀ h, ∀ᵐ ω ∂μ h, X h ω ∈ initialCell (rowIndex (X h ω)))
    (hCY : ∀ h, ∀ᵐ ω ∂μ h, Y h ω ∈ terminalCell (colIndex (Y h ω)))
    (hmean : ∀ h, ∫ ω, Y h ω ∂μ h = 1)
    (hM : ∀ h, (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h) :
    (ofLaws initialCell terminalCell rowIndex colIndex X Y μ).Valid := by
  have hrow_meas h : Measurable (rowIndex ∘ X h) := hrow.comp (hX h)
  have hcol_meas h : Measurable (colIndex ∘ Y h) := hcol.comp (hY h)
  constructor
  · intro h i j
    apply HalfOpenCell.validMoments_of_integral (hiY h).restrict
    have hc : MeasurableSet ((rowIndex ∘ X h) ⁻¹' {i} ∩ (colIndex ∘ Y h) ⁻¹' {j}) :=
      (hrow_meas h (measurableSet_singleton i)).inter (hcol_meas h (measurableSet_singleton j))
    filter_upwards [ae_restrict_of_ae (hCY h), ae_restrict_mem hc] with ω hω hmem
    have hj : colIndex (Y h ω) = j := hmem.2
    simpa [ofLaws, hj] using hω
  constructor
  · intro h i
    rw [ofLaws_rowMass _ _ _ _ _ _ _ h i (hcol_meas h),
      ofLaws_rowMoment _ _ _ _ _ _ _ h i (hiY h) (hcol_meas h)]
    have hs : MeasurableSet[MeasurableSpace.comap (X h) inferInstance] ((rowIndex ∘ X h) ⁻¹' {i}) :=
      ⟨rowIndex ⁻¹' {i}, hrow (measurableSet_singleton i), rfl⟩
    rw [← setIntegral_condExp (hX h).comap_le (hiY h) hs,
      setIntegral_congr_ae ((hX h).comap_le _ hs) ((hM h).mono fun _ hh _ => hh)]
    apply HalfOpenCell.validMoments_of_integral (hiX h).restrict
    filter_upwards [ae_restrict_of_ae (hCX h), ae_restrict_mem (hrow_meas h (measurableSet_singleton i))]
      with ω hω hmem
    have hi : rowIndex (X h ω) = i := hmem
    simpa [ofLaws, hi] using hω
  · intro h
    constructor
    · simp_rw [ofLaws_rowMass _ _ _ _ _ _ _ h _ (hcol_meas h)]
      simpa [setIntegral_const] using
        sum_setIntegral_fibres (μ := μ h) (integrable_const (1 : ℝ)) (hrow_meas h)
    · simp_rw [ofLaws_rowMoment _ _ _ _ _ _ _ h _ (hiY h) (hcol_meas h)]
      rw [sum_setIntegral_fibres (hiY h) (hrow_meas h), hmean h]

private theorem marginal_cell_eq {Z W : Ω → ℝ} {μ₁ μ₂ : Measure Ω}
    (hZ : Measurable Z) (hW : Measurable W) (heq : μ₁.map Z = μ₂.map W)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ₁.real (Z ⁻¹' s) = μ₂.real (W ⁻¹' s) ∧
      (∫ ω in Z ⁻¹' s, Z ω ∂μ₁) = ∫ ω in W ⁻¹' s, W ω ∂μ₂ := by
  constructor
  · rw [← map_measureReal_apply hZ hs, ← map_measureReal_apply hW hs, heq]
  · have hId : StronglyMeasurable (id : ℝ → ℝ) := continuous_id.stronglyMeasurable
    change (∫ ω in Z ⁻¹' s, id (Z ω) ∂μ₁) = ∫ ω in W ⁻¹' s, id (W ω) ∂μ₂
    rw [← setIntegral_map hs hId.aestronglyMeasurable hZ.aemeasurable,
      ← setIntegral_map hs hId.aestronglyMeasurable hW.aemeasurable, heq]

/-- Equality of physical marginals implies equality of the four marginal cell statistics. -/
theorem ofLaws_common_moments (h k : H) [IsFiniteMeasure (μ h)] [IsFiniteMeasure (μ k)]
    (hx : Measurable (X h)) (hx' : Measurable (X k))
    (hy : Measurable (Y h)) (hy' : Measurable (Y k))
    (hrow : Measurable rowIndex) (hcol : Measurable colIndex)
    (hiY : Integrable (Y h) (μ h)) (hiY' : Integrable (Y k) (μ k))
    (hM : (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h)
    (hM' : (μ k)[Y k | MeasurableSpace.comap (X k) inferInstance] =ᵐ[μ k] X k)
    (hfirst : (μ h).map (X h) = (μ k).map (X k))
    (hlast : (μ h).map (Y h) = (μ k).map (Y k)) :
    let D := ofLaws initialCell terminalCell rowIndex colIndex X Y μ
    (∀ i, D.rowMass h i = D.rowMass k i) ∧
    (∀ i, D.rowMoment h i = D.rowMoment k i) ∧
    (∀ j, ∑ i, D.mass h i j = ∑ i, D.mass k i j) ∧
    (∀ j, ∑ i, D.moment h i j = ∑ i, D.moment k i j) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [ofLaws_rowMass _ _ _ _ _ _ _ _ _ (hcol.comp hy),
      ofLaws_rowMass _ _ _ _ _ _ _ _ _ (hcol.comp hy')]
    exact (marginal_cell_eq hx hx' hfirst (hrow (measurableSet_singleton i))).1
  · intro i
    rw [ofLaws_rowMoment _ _ _ _ _ _ _ _ _ hiY (hcol.comp hy),
      ofLaws_rowMoment _ _ _ _ _ _ _ _ _ hiY' (hcol.comp hy')]
    have hs : MeasurableSet (rowIndex ⁻¹' {i}) := hrow (measurableSet_singleton i)
    have hsh : MeasurableSet[MeasurableSpace.comap (X h) inferInstance] ((rowIndex ∘ X h) ⁻¹' {i}) :=
      ⟨_, hs, rfl⟩
    have hsk : MeasurableSet[MeasurableSpace.comap (X k) inferInstance] ((rowIndex ∘ X k) ⁻¹' {i}) :=
      ⟨_, hs, rfl⟩
    rw [← setIntegral_condExp hx.comap_le hiY hsh, ← setIntegral_condExp hx'.comap_le hiY' hsk,
      setIntegral_congr_ae (hx.comap_le _ hsh) (hM.mono fun _ hh _ => hh),
      setIntegral_congr_ae (hx'.comap_le _ hsk) (hM'.mono fun _ hh _ => hh)]
    exact (marginal_cell_eq hx hx' hfirst hs).2
  · intro j
    rw [ofLaws_colMass _ _ _ _ _ _ _ _ _ (hrow.comp hx),
      ofLaws_colMass _ _ _ _ _ _ _ _ _ (hrow.comp hx')]
    exact (marginal_cell_eq hy hy' hlast (hcol (measurableSet_singleton j))).1
  · intro j
    rw [ofLaws_colMoment _ _ _ _ _ _ _ _ _ hiY (hrow.comp hx),
      ofLaws_colMoment _ _ _ _ _ _ _ _ _ hiY' (hrow.comp hx')]
    exact (marginal_cell_eq hy hy' hlast (hcol (measurableSet_singleton j))).2

section Payoff

variable {μ' : Measure Ω} [IsFiniteMeasure μ'] {x y : Ω → ℝ}
  (hx : Measurable x) (hy : Measurable y) (hiX : Integrable x μ') (hiY : Integrable y μ')
  (hrow : Measurable rowIndex) (hcol : Measurable colIndex)
  (hCX : ∀ᵐ ω ∂μ', x ω ∈ initialCell (rowIndex (x ω)))
  (hCY : ∀ᵐ ω ∂μ', y ω ∈ terminalCell (colIndex (y ω)))
  (p : PayoffPieces ℝ I J) (payoff : ℝ → ℝ → ℝ)
  (hpay : ∀ i j a b, a ∈ initialCell i → b ∈ terminalCell j →
    payoff a b = p.constant i + p.initialSlope i * a +
      (p.terminalConstant i j + p.terminalSlope i j * b))

private def piece (i : I) (j : J) (ω : Ω) : ℝ :=
  p.constant i + p.initialSlope i * x ω + (p.terminalConstant i j + p.terminalSlope i j * y ω)

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
include hiX hiY in
private theorem integrable_piece (i : I) (j : J) :
    Integrable (piece (x := x) (y := y) p i j : Ω → ℝ) μ' := by
  change Integrable (fun ω : Ω => p.constant i + p.initialSlope i * x ω +
    (p.terminalConstant i j + p.terminalSlope i j * y ω)) μ'
  exact ((integrable_const _).add (hiX.const_mul _)).add
    ((integrable_const _).add (hiY.const_mul _))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsFiniteMeasure μ'] in
include hCX hCY hpay in
private theorem payoff_ae_eq_on_rect (i : I) (j : J)
    {s : Set Ω} (hs : MeasurableSet s)
    (hmem : ∀ ω ∈ s, rowIndex (x ω) = i ∧ colIndex (y ω) = j) :
    (fun ω => payoff (x ω) (y ω)) =ᵐ[μ'.restrict s] piece (x := x) (y := y) p i j := by
  filter_upwards [ae_restrict_of_ae hCX, ae_restrict_of_ae hCY, ae_restrict_mem hs] with ω hωx hωy hω
  obtain ⟨hi, hj⟩ := hmem ω hω
  rw [hi] at hωx
  rw [hj] at hωy
  exact hpay i j _ _ hωx hωy

include hx hy hiX hiY hrow hcol hCX hCY hpay in
/-- Affine pieces with finite cell partitions are integrable under every integrable two-time law. -/
theorem integrable_payoff_of_pieces : Integrable (fun ω => payoff (x ω) (y ω)) μ' := by
  classical
  let rect (ij : I × J) := ((rowIndex ∘ x) ⁻¹' {ij.1}) ∩ ((colIndex ∘ y) ⁻¹' {ij.2})
  have hrect (ij : I × J) : MeasurableSet (rect ij) :=
    ((hrow.comp hx) (measurableSet_singleton ij.1)).inter
      ((hcol.comp hy) (measurableSet_singleton ij.2))
  refine (integrable_finsetSum (Finset.univ : Finset (I × J)) (fun ij _ =>
    (integrable_piece hiX hiY p ij.1 ij.2).indicator (hrect ij))).congr ?_
  filter_upwards [hCX, hCY] with ω hωx hωy
  rw [Finset.sum_eq_single (rowIndex (x ω), colIndex (y ω))]
  · rw [Set.indicator_of_mem (by simp [rect, Function.comp_apply])]
    exact (hpay _ _ _ _ hωx hωy).symm
  · intro ij _ hij
    apply Set.indicator_of_notMem
    intro hm
    have hr : rowIndex (x ω) = ij.1 := hm.1
    have hc : colIndex (y ω) = ij.2 := hm.2
    exact hij ((Prod.ext hr hc).symm)
  · simp

theorem ofLaws_integral_payoff (h : H) [IsFiniteMeasure (μ h)]
    (hx : Measurable (X h)) (hy : Measurable (Y h))
    (hrow : Measurable rowIndex) (hcol : Measurable colIndex)
    (hiX : Integrable (X h) (μ h)) (hiY : Integrable (Y h) (μ h))
    (hCX : ∀ᵐ ω ∂μ h, X h ω ∈ initialCell (rowIndex (X h ω)))
    (hCY : ∀ᵐ ω ∂μ h, Y h ω ∈ terminalCell (colIndex (Y h ω)))
    (hM : (μ h)[Y h | MeasurableSpace.comap (X h) inferInstance] =ᵐ[μ h] X h)
    (p : PayoffPieces ℝ I J) (payoff : ℝ → ℝ → ℝ)
    (hpay : ∀ i j a b, a ∈ initialCell i → b ∈ terminalCell j →
      payoff a b = p.constant i + p.initialSlope i * a +
        (p.terminalConstant i j + p.terminalSlope i j * b)) :
    let D := ofLaws initialCell terminalCell rowIndex colIndex X Y μ
    ∫ ω, payoff (X h ω) (Y h ω) ∂μ h =
      ∑ i, ((p.constant i * D.rowMass h i + p.initialSlope i * D.rowMoment h i) +
        ∑ j, (p.terminalConstant i j * D.mass h i j + p.terminalSlope i j * D.moment h i j)) := by
  dsimp only
  let a := rowIndex ∘ X h
  let b := colIndex ∘ Y h
  have ha : Measurable a := hrow.comp hx
  have hb : Measurable b := hcol.comp hy
  have hf := integrable_payoff_of_pieces initialCell terminalCell rowIndex colIndex
    hx hy hiX hiY hrow hcol hCX hCY p payoff hpay
  rw [← sum_setIntegral_fibres hf (ha.prodMk hb), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hcell (j : J) :
      ∫ ω in (fun ω => (a ω, b ω)) ⁻¹' {(i, j)}, payoff (X h ω) (Y h ω) ∂μ h =
        ∫ ω in a ⁻¹' {i} ∩ b ⁻¹' {j}, piece (x := X h) (y := Y h) p i j ω ∂μ h := by
    have heq : (fun ω => (a ω, b ω)) ⁻¹' {(i, j)} = a ⁻¹' {i} ∩ b ⁻¹' {j} := by
      ext ω
      simp [Prod.mk.injEq]
    rw [heq]
    apply integral_congr_ae
    exact payoff_ae_eq_on_rect initialCell terminalCell rowIndex colIndex hCX hCY p payoff hpay _ _
      ((ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton j)))
      (fun _ hw => ⟨hw.1, hw.2⟩)
  simp_rw [hcell]
  have hsplit (j : J) :
      ∫ ω in a ⁻¹' {i} ∩ b ⁻¹' {j}, piece (x := X h) (y := Y h) p i j ω ∂μ h =
        (p.constant i * (μ h).real (a ⁻¹' {i} ∩ b ⁻¹' {j}) +
          p.initialSlope i * (∫ ω in a ⁻¹' {i} ∩ b ⁻¹' {j}, X h ω ∂μ h)) +
        (p.terminalConstant i j * (μ h).real (a ⁻¹' {i} ∩ b ⁻¹' {j}) +
          p.terminalSlope i j * (∫ ω in a ⁻¹' {i} ∩ b ⁻¹' {j}, Y h ω ∂μ h)) := by
    let r := a ⁻¹' {i} ∩ b ⁻¹' {j}
    have h0 : IntegrableOn (fun _ : Ω => p.constant i) r (μ h) := integrable_const _
    have h1 : IntegrableOn (fun ω => p.initialSlope i * X h ω) r (μ h) :=
      hiX.restrict.const_mul _
    have h2 : IntegrableOn (fun _ : Ω => p.terminalConstant i j) r (μ h) := integrable_const _
    have h3 : IntegrableOn (fun ω => p.terminalSlope i j * Y h ω) r (μ h) :=
      hiY.restrict.const_mul _
    have hadd := (integral_add (h0.add h1) (h2.add h3)).trans
      (congrArg₂ (· + ·) (integral_add h0 h1) (integral_add h2 h3))
    simpa [piece, Pi.add_apply, setIntegral_const, integral_const_mul, integral_mul_const, mul_comm, r] using hadd
  simp only [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmass : ∑ j, (μ h).real (a ⁻¹' {i} ∩ b ⁻¹' {j}) = (μ h).real (a ⁻¹' {i}) := by
    simpa [setIntegral_const] using sum_rect_integral (μ := μ h) (integrable_const (1 : ℝ)) hb
      (a ⁻¹' {i})
  have hrow_mean : ∫ ω in a ⁻¹' {i}, X h ω ∂μ h = ∫ ω in a ⁻¹' {i}, Y h ω ∂μ h := by
    have hs : MeasurableSet[MeasurableSpace.comap (X h) inferInstance] (a ⁻¹' {i}) :=
      ⟨rowIndex ⁻¹' {i}, hrow (measurableSet_singleton i), rfl⟩
    rw [← setIntegral_condExp hx.comap_le hiY hs,
      setIntegral_congr_ae (hx.comap_le _ hs) (hM.mono fun _ hh _ => hh)]
  rw [hmass, sum_rect_integral hiX hb, hrow_mean, ofLaws_rowMass _ _ _ _ _ _ _ h i hb,
    ofLaws_rowMoment _ _ _ _ _ _ _ h i hiY hb]
  rfl

end Payoff

end TwoTimeCellMoments

end DufetelleMath.MathematicalFinance
