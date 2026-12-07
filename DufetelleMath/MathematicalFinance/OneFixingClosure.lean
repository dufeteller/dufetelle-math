import DufetelleMath.MathematicalFinance.OneFixingMarket
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Reconstruction with a strict anchor and a reserved tail atom for V13, Lemma 53.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace DufetelleMath.MathematicalFinance

/-- The anchor displacement stays in the constant-payoff tail even if the
lateral perturbation increases the first moment. -/
theorem closure_reserve_gt {r L h t gap error : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hh : 0 < h) (hg : 0 ≤ gap)
    (hsmall : |error| < t * h * (r - L)) :
    L < r + ((1 - t) * (gap - error)) / (t * h) := by
  have he : -|error| ≤ gap - error := by
    linarith [le_abs_self error]
  have hw : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hno : 0 ≤ |error| := abs_nonneg _
  have hm := mul_le_mul_of_nonneg_left he hw
  have hm' : (1 - t) * |error| ≤ |error| := by
    simpa using mul_le_mul_of_nonneg_right (show 1 - t ≤ (1 : ℝ) by linarith) hno
  have hg' : -(t * h * (r - L)) < (1 - t) * (gap - error) := by nlinarith
  have htpos : 0 < t * h := mul_pos ht hh
  have hd : L - r < ((1 - t) * (gap - error)) / (t * h) :=
    (lt_div_iff₀ htpos).mpr (by nlinarith)
  linarith

/-- The reserved first-moment transfer restores the desired forward exactly. -/
theorem closure_corrected_mean {F t g error : ℝ} (ht : t ≠ 0) :
    (1 - t) * (F - g + error) + t * (F + (1 - t) * (g - error) / t) = F := by
  field_simp
  ring

/-- Mixing with a strictly feasible anchor absorbs a perturbation smaller than
the induced margin, with the original closed price allowed to be at an endpoint. -/
theorem closure_quote_mem {l u price anchor shifted t δ : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hl : l ≤ price) (hu : price ≤ u)
    (hh : |shifted - price| ≤ δ) (hlo : δ ≤ t * (anchor - l)) (hhi : δ ≤ t * (u - anchor)) :
    l ≤ (1 - t) * shifted + t * anchor ∧ (1 - t) * shifted + t * anchor ≤ u := by
  have hcoef : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hh
  have hlow : l - δ ≤ shifted := by linarith [(abs_le.mp hh).1]
  have hhigh : shifted ≤ u + δ := by linarith [(abs_le.mp hh).2]
  have hslack : (1 - t) * δ ≤ δ := by
    simpa using mul_le_mul_of_nonneg_right (show 1 - t ≤ (1 : ℝ) by linarith) hδ
  constructor
  · have hbound := mul_le_mul_of_nonneg_left hlow hcoef
    nlinarith
  · have hbound := mul_le_mul_of_nonneg_left hhigh hcoef
    nlinarith

/-- Applying the common anchor to two laws contracts their quote difference.
Two lateral perturbations of size at most δ are absorbed by the acquired width. -/
theorem closure_signal_le {p q p' q' anchor w t δ : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hd : |p - q| ≤ w)
    (hp : |p' - p| ≤ δ) (hq : |q' - q| ≤ δ) (hslack : 2 * δ ≤ t * w) :
    |((1 - t) * p' + t * anchor) - ((1 - t) * q' + t * anchor)| ≤ w := by
  have hcoef : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum : |p' - q'| ≤ w + 2 * δ := by
    calc
      _ = |(p' - p) + (p - q) + -(q' - q)| := by congr 1; ring
      _ ≤ |(p' - p) + (p - q)| + |-(q' - q)| := abs_add_le _ _
      _ ≤ (|p' - p| + |p - q|) + |-(q' - q)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by rw [abs_neg]; linarith
  have he : (1 - t) * p' + t * anchor - ((1 - t) * q' + t * anchor) = (1 - t) * (p' - q') := by
    ring
  rw [he, abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ (1 - t) * (w + 2 * δ) := mul_le_mul_of_nonneg_left hsum hcoef
    _ ≤ w := by nlinarith [mul_nonneg ht ((abs_nonneg _).trans hp)]

end DufetelleMath.MathematicalFinance

namespace DufetelleMath.MathematicalFinance

/-- Replace all the probability at the reserve point by an atom of the same mass.
The original atom may coincide with the destination. -/
noncomputable def moveReserve (μ : Measure ℝ) (reserve destination : ℝ) : Measure ℝ :=
  μ.restrict ({reserve} : Set ℝ)ᶜ + μ {reserve} • Measure.dirac destination

private theorem reserve_split (μ : Measure ℝ) (reserve : ℝ) :
    μ = μ.restrict ({reserve} : Set ℝ)ᶜ + μ {reserve} • Measure.dirac reserve := by
  rw [← Measure.restrict_singleton, Measure.restrict_compl_add_restrict (measurableSet_singleton _)]

/-- Reserve replacement preserves total probability. -/
theorem moveReserve_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (r s : ℝ) :
    IsProbabilityMeasure (moveReserve μ r s) := by
  constructor
  have he : moveReserve μ r s Set.univ = μ Set.univ := by
    conv_rhs => rw [reserve_split μ r]
    simp [moveReserve]
  rw [he, measure_univ]

/-- A nonnegative reserve destination preserves the nonnegative support. -/
theorem moveReserve_nonnegative {μ : Measure ℝ} {r s : ℝ}
    (hμ : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) (hs : 0 ≤ s) :
    0 ≤ᵐ[moveReserve μ r s] (id : ℝ → ℝ) := by
  change ∀ᵐ x ∂moveReserve μ r s, 0 ≤ x
  rw [moveReserve, ae_add_measure_iff]
  exact ⟨ae_restrict_of_ae hμ, Measure.ae_smul_measure
    ((ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hs) _⟩

/-- Integrability survives movement of a finite reserve atom. -/
theorem integrable_moveReserve {μ : Measure ℝ} [IsFiniteMeasure μ] {r s : ℝ} {f : ℝ → ℝ}
    (h : Integrable f μ) : Integrable f (moveReserve μ r s) :=
  h.restrict.add_measure ((integrable_dirac (by finiteness)).smul_measure (measure_ne_top μ _))

/-- The expected payoff changes by its per-unit difference at the moved atom. -/
theorem integral_moveReserve {μ : Measure ℝ} [IsFiniteMeasure μ] {r s : ℝ} {f : ℝ → ℝ}
    (h : Integrable f μ) :
    ∫ x, f x ∂moveReserve μ r s = (∫ x, f x ∂μ) + μ.real {r} * (f s - f r) := by
  have hdir (a : ℝ) : Integrable f (μ {r} • Measure.dirac a) :=
    (integrable_dirac (by finiteness)).smul_measure (measure_ne_top μ _)
  have he : (∫ x, f x ∂μ) =
      (∫ x, f x ∂μ.restrict ({r} : Set ℝ)ᶜ) + μ.real {r} * f r := by
    conv_lhs => rw [reserve_split μ r]
    rw [integral_add_measure h.restrict (hdir _), integral_smul_measure, integral_dirac]
    rfl
  rw [moveReserve, integral_add_measure h.restrict (hdir _), integral_smul_measure, integral_dirac, he]
  change _ + μ.real {r} * f s = _
  ring

/-- Correction of the normalized mean by moving the reserve by the specified first moment. -/
theorem integral_id_moveReserve {μ : Measure ℝ} [IsFiniteMeasure μ] {r c : ℝ}
    (h : Integrable (id : ℝ → ℝ) μ) (hr : 0 < μ.real {r}) :
    ∫ x, x ∂moveReserve μ r (r + c / μ.real {r}) = (∫ x, x ∂μ) + c := by
  have he := integral_moveReserve (r := r) (s := r + c / μ.real {r}) h
  simp only [id_eq, add_sub_cancel_left] at he
  rw [mul_comm (μ.real {r}), div_mul_cancel₀ _ (ne_of_gt hr)] at he
  exact he

/-- Every payoff with the same value at the old and new reserve points keeps its price. -/
theorem integral_moveReserve_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {r s : ℝ} {f : ℝ → ℝ}
    (h : Integrable f μ) (hfs : f s = f r) :
    ∫ x, f x ∂moveReserve μ r s = ∫ x, f x ∂μ := by
  simp [integral_moveReserve h, hfs]

end DufetelleMath.MathematicalFinance

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.MathematicalFinance

variable {I : Type*} (market : OneFixingMarket I)

/-- Correct the mixed first moment by relocating the reserved anchor atom. -/
noncomputable def correctedAnchorDestination (anchor : Measure ℝ) (r t gap error : ℝ) : ℝ :=
  r + ((1 - t) * (gap - error)) / (t * anchor.real {r})

/-- The perturbed physical endpoint law is mixed with the strict anchor, whose
rightmost reserve point has been moved inside the constant-price tail. -/
noncomputable def correctedAnchorMix (seed anchor : ProbabilityMeasure ℝ)
    (r t gap error : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • (seed : Measure ℝ) +
    ENNReal.ofReal t • moveReserve (anchor : Measure ℝ) r
      (correctedAnchorDestination (anchor : Measure ℝ) r t gap error)

theorem correctedAnchorMix_probability (seed anchor : ProbabilityMeasure ℝ)
    (r gap error : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (correctedAnchorMix seed anchor r t gap error) := by
  let _ := moveReserve_probability (anchor : Measure ℝ) r
    (correctedAnchorDestination (anchor : Measure ℝ) r t gap error)
  constructor
  simp [correctedAnchorMix, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht]

theorem correctedAnchorMix_nonnegative (seed anchor : ProbabilityMeasure ℝ)
    {r t gap error : ℝ}
    (hseed : 0 ≤ᵐ[(seed : Measure ℝ)] (id : ℝ → ℝ))
    (hanchor : 0 ≤ᵐ[(anchor : Measure ℝ)] (id : ℝ → ℝ))
    (hpos : 0 ≤ correctedAnchorDestination (anchor : Measure ℝ) r t gap error) :
    0 ≤ᵐ[correctedAnchorMix seed anchor r t gap error] (id : ℝ → ℝ) := by
  change ∀ᵐ x ∂correctedAnchorMix seed anchor r t gap error, 0 ≤ x
  rw [correctedAnchorMix, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure hseed _,
    Measure.ae_smul_measure (moveReserve_nonnegative hanchor hpos) _⟩

theorem integrable_correctedAnchorMix (seed anchor : ProbabilityMeasure ℝ) (r t gap error : ℝ)
    {f : ℝ → ℝ} (hseed : Integrable f (seed : Measure ℝ)) (hanchor : Integrable f (anchor : Measure ℝ)) :
    Integrable f (correctedAnchorMix seed anchor r t gap error) :=
  (hseed.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_moveReserve hanchor).smul_measure ENNReal.ofReal_ne_top)

private theorem integral_correctedAnchorMix (seed anchor : ProbabilityMeasure ℝ) {r t gap error : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {f : ℝ → ℝ}
    (hseed : Integrable f (seed : Measure ℝ)) (hanchor : Integrable f (anchor : Measure ℝ)) :
    ∫ x, f x ∂correctedAnchorMix seed anchor r t gap error =
      (1 - t) * (∫ x, f x ∂(seed : Measure ℝ)) +
        t * (∫ x, f x ∂moveReserve (anchor : Measure ℝ) r
          (correctedAnchorDestination (anchor : Measure ℝ) r t gap error)) := by
  rw [correctedAnchorMix, integral_add_measure (hseed.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_moveReserve hanchor).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    ENNReal.toReal_ofReal ht, smul_eq_mul, smul_eq_mul]

/-- Every payoff constant between the two reserve locations has exactly the
convex combination of the two prices. -/
theorem integral_correctedAnchorMix_of_tail (seed anchor : ProbabilityMeasure ℝ) {r t gap error : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {f : ℝ → ℝ}
    (hseed : Integrable f (seed : Measure ℝ)) (hanchor : Integrable f (anchor : Measure ℝ))
    (hf : f (correctedAnchorDestination (anchor : Measure ℝ) r t gap error) = f r) :
    ∫ x, f x ∂correctedAnchorMix seed anchor r t gap error =
      (1 - t) * (∫ x, f x ∂(seed : Measure ℝ)) + t * (∫ x, f x ∂(anchor : Measure ℝ)) := by
  rw [integral_correctedAnchorMix seed anchor ht ht1 hseed hanchor, integral_moveReserve_eq hanchor hf]

/-- The reserve move exactly repairs the loss of first moment of the original closed
tail column and the first-moment change from the lateral displacements. -/
theorem correctedAnchorMix_mean (seed anchor : ProbabilityMeasure ℝ) {r t gap error F : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hr : 0 < (anchor : Measure ℝ).real {r})
    (hseed : Integrable (id : ℝ → ℝ) (seed : Measure ℝ))
    (hanchor : Integrable (id : ℝ → ℝ) (anchor : Measure ℝ))
    (hseedmean : ∫ x, x ∂(seed : Measure ℝ) = F - gap + error)
    (hanchormean : ∫ x, x ∂(anchor : Measure ℝ) = F) :
    ∫ x, x ∂correctedAnchorMix seed anchor r t gap error = F := by
  change (∫ x, id x ∂correctedAnchorMix seed anchor r t gap error) = _
  rw [integral_correctedAnchorMix seed anchor ht.le ht1 hseed hanchor]
  have hdest :
      correctedAnchorDestination (anchor : Measure ℝ) r t gap error =
        r + (((1 - t) * (gap - error)) / t) / (anchor : Measure ℝ).real {r} := by
    rw [correctedAnchorDestination, div_div]
  rw [hdest]
  simp only [id_eq]
  rw [integral_id_moveReserve hanchor hr, hseedmean, hanchormean]
  exact closure_corrected_mean ht.ne'

end DufetelleMath.MathematicalFinance.OneFixingMarket

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.MathematicalFinance DufetelleMath.Optimization

variable {I : Type*} (market : OneFixingMarket I)

/-- Repair a perturbed law by mixing it with the strict anchor and moving the
reserved atom. The market bands, nonnegative support and the forward then
hold for the actual measure, including when a closed price was at a boundary. -/
theorem admissible_correctedAnchorMix (seed : ProbabilityMeasure ℝ) (anchor : market.Law)
    {r L t gap error δ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hg : 0 ≤ gap)
    (hL : 0 ≤ L) (hLr : L ≤ r) (hr : 0 < (anchor.val : Measure ℝ).real {r})
    (hsmall : |error| < t * (anchor.val : Measure ℝ).real {r} * (r - L))
    (hseed : 0 ≤ᵐ[(seed : Measure ℝ)] (id : ℝ → ℝ)) (hi : Integrable (id : ℝ → ℝ) (seed : Measure ℝ))
    (hmean : ∫ x, x ∂(seed : Measure ℝ) = market.forward - gap + error)
    (lower upper closed : I → ℝ)
    (hband : ∀ i, market.quotes i = ⟨some (lower i), some (upper i)⟩)
    (hc : ∀ i, lower i ≤ closed i ∧ closed i ≤ upper i)
    (hstrike : ∀ i, market.strikes i ≤ L)
    (herr : ∀ i, |(∫ x, putPayoff (market.strikes i) x ∂(seed : Measure ℝ)) - closed i| ≤ δ)
    (hmargin : ∀ i,
      let a := market.putPrice anchor (market.strikes i)
      δ ≤ t * (a - lower i) ∧ δ ≤ t * (upper i - a)) :
    letI := correctedAnchorMix_probability seed anchor.val r gap error ht.le ht1
    market.Admissible (correctedAnchorMix seed anchor.val r t gap error).toProbabilityMeasure := by
  have hd : L < correctedAnchorDestination (anchor.val : Measure ℝ) r t gap error :=
    closure_reserve_gt ht ht1 hr hg hsmall
  refine ⟨correctedAnchorMix_nonnegative seed anchor.val hseed anchor.2.1 (hL.trans hd.le),
    integrable_correctedAnchorMix seed anchor.val r t gap error hi anchor.2.2.1,
    correctedAnchorMix_mean seed anchor.val ht ht1 hr hi anchor.2.2.1 hmean anchor.2.2.2.1, ?_⟩
  intro i
  have hput :
      putPayoff (market.strikes i) (correctedAnchorDestination (anchor.val : Measure ℝ) r t gap error) =
        putPayoff (market.strikes i) r := by
    have hdest := (hstrike i).trans hd.le
    have hinit := (hstrike i).trans hLr
    unfold putPayoff
    rw [max_eq_right (sub_nonpos.mpr hdest), max_eq_right (sub_nonpos.mpr hinit)]
  change (market.quotes i).Contains (∫ x, putPayoff (market.strikes i) x
    ∂correctedAnchorMix seed anchor.val r t gap error)
  have hprice := integral_correctedAnchorMix_of_tail seed anchor.val ht.le ht1
    (f := putPayoff (market.strikes i)) (integrable_putPayoff hi _) (integrable_putPayoff anchor.2.2.1 _) hput
  rw [hband i, hprice]
  exact closure_quote_mem ht.le ht1 (hc i).1 (hc i).2 (herr i) (hmargin i).1 (hmargin i).2

end DufetelleMath.MathematicalFinance.OneFixingMarket
