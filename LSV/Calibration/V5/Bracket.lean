/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SectionSlope
import LSV.Autonomous.Maximal
import LSV.StrongExistence.PriceComparisonBudget

/-!
# Local comparison of cash coefficients using relative variance
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}

variable {p : Cylinder → ℝ} {K δ : ℝ} {L : Set ℝ}

def Data.cash (d : Data) (p : Cylinder → ℝ) (w : Point) :=
  exp w.2.1 * sqrt (d.variance p w)

theorem Data.cash_measurable (d : Data) (hp : Measurable p) : Measurable (d.cash p) :=
  (measurable_fst.comp measurable_snd).exp.mul
    (((d.measurable_effective hp).comp measurable_cylinderPoint).sqrt)

theorem Data.cash_pos (A : Target d) (p : Cylinder → ℝ) {w : Point} (hw : w ∈ d.domain) :
    0 < d.cash p w := mul_pos (exp_pos _) (Real.sqrt_pos.mpr (d.effective_positive A p
      (z := cylinderPoint w) hw))

theorem Data.log_cash (A : Target d) (p : Cylinder → ℝ) {t x y : ℝ}
    (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) :
    log (d.cash p (t,x,y)) =
      x + (log (d.a (t,x)) + log (d.normalized (t,x,y)) - log (d.denominator p (t,x))) / 2 := by
  have ha := A.amin_pos.trans_le (A.bounds t ht x).1
  have hv := d.normalized_pos (w := (t,x,y)) ⟨ht,hy⟩
  have hm := d.denom_positive p (t,x)
  have he := div_pos (mul_pos ha hv) hm
  change log (exp x * sqrt (d.a (t,x)*d.normalized (t,x,y)/d.denominator p (t,x))) = _
  rw [Real.log_mul (exp_pos _).ne' (Real.sqrt_pos.mpr he).ne',log_exp,log_sqrt he.le,
    log_div (mul_pos ha hv).ne' hm.ne',log_mul ha.ne' hv.ne']

theorem cash_gap {v w : ℝ} (hw : 0 < w) (h : w ≤ v) :
    (v-w)^2 ≤ v^2 * |log v-log w| := by
  have hv := hw.trans_le h
  have hl := Real.log_le_sub_one_of_pos (div_pos hw hv)
  rw [log_div hw.ne' hv.ne',le_sub_iff_add_le,le_div_iff₀ hv] at hl
  have he : v-w ≤ v * |log v-log w| := by
    linarith only [hl,mul_le_mul_of_nonneg_left (le_abs_self (log v-log w)) hv.le]
  exact (show (v-w)^2 ≤ v*(v*|log v-log w|) by
    rw [sq]; exact mul_le_mul (by linarith) he (sub_nonneg.mpr h) hv.le).trans_eq (by ring)

private theorem ordered_gap {t y x z C G : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I)
    (hx : x ∈ Icc (-K) K) (hz : z ∈ Icc (-K) K)
    (hc : 0 ≤ C) (hg : 0 ≤ G)
    (ha : |log (d.a (t,x))-log (d.a (t,z))| ≤ |A.K|/A.amin * |x-z|)
    (hv : |log (d.normalized (t,x,y))-log (d.normalized (t,z,y))| ≤ C * |x-z|)
    (hm : |log (d.denominator p (t,x))-log (d.denominator p (t,z))| ≤ 4 * |x-z| * G)
    (ho : d.cash p (t,z,y) ≤ d.cash p (t,x,y)) :
    (d.cash p (t,x,y)-d.cash p (t,z,y))^2 ≤
      |exp x-exp z| * (|d.variance p (t,x,y)| *
        (exp K ^ 2 * exp K * (1 + (|A.K|/A.amin + C)/2 + 2*G))) := by
  let a := 1 + (|A.K|/A.amin+C)/2 + 2*G
  have h₀ := A.amin_pos
  have h₁ : 0 ≤ a := by unfold a; positivity
  have hl : |log (d.cash p (t,x,y))-log (d.cash p (t,z,y))| ≤ a * |x-z| := by
    rw [Data.log_cash A p ht hy,Data.log_cash A p ht hy]
    unfold a
    obtain ⟨ha',ha''⟩ := abs_le.mp ha
    obtain ⟨hv',hv''⟩ := abs_le.mp hv
    obtain ⟨hm',hm''⟩ := abs_le.mp hm
    obtain ⟨hx',hx''⟩ := abs_le.mp (le_refl |x-z|)
    apply abs_le.mpr
    constructor <;> linarith only [ha',ha'',hv',hv'',hm',hm'',hx',hx'']
  have hp : 0 < d.variance p (t,x,y) := d.effective_positive A p (z := ((t,x),y)) ⟨ht,hy⟩
  have hb : d.cash p (t,x,y)^2 ≤ exp K^2 * |d.variance p (t,x,y)| := by
    change (exp x * sqrt (d.variance p (t,x,y)))^2 ≤ _
    rw [mul_pow,Real.sq_sqrt hp.le,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hx.2) _) hp.le
  refine (cash_gap (Data.cash_pos A p (w := (t,z,y)) ⟨ht,hy⟩) ho).trans ?_
  have hd := log_price_distance_le_price_distance K x z hx.1 hz.1
  exact (mul_le_mul hb (hl.trans (mul_le_mul_of_nonneg_left hd h₁))
    (abs_nonneg _) (by positivity)).trans_eq (by unfold a; ring)


/-- Integrable deterministic envelope before applying calibration. -/
theorem Selected.bracket (h : Selected S) (hδ : 0 < δ) (hK : 0 < K)
    (hl : IsCompact L) (hi : L ⊆ d.I) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧ (∀ w, 0 ≤ G w) ∧
      Integrable G ((volume.restrict (Icc δ d.T)).prod (volume.restrict (Icc (-K) K))) ∧
      ∀ᵐ t ∂volume.restrict (Icc δ d.T), ∃ E : Set (ℝ × ℝ), (∀ᵐ z ∂d.scalarModel.plane, z ∈ E) ∧
        ∀ y ∈ L, ∀ x z, (x,y) ∈ E → (z,y) ∈ E → x ∈ Icc (-K) K → z ∈ Icc (-K) K →
          (d.cash S.p (t,x,y)-d.cash S.p (t,z,y))^2 ≤
            |exp x-exp z| * (|d.variance S.p (t,x,y)| * G (t,x) +
              |d.variance S.p (t,z,y)| * G (t,z)) := by
  obtain ⟨r,hr⟩ := B.some_exponent
  obtain ⟨g,hg,h₀,hg',hg''⟩ := (h.log_regular δ hδ K hK r hr).envelope hr.1 hK
  obtain ⟨C,hC,hv⟩ := B.logV_slope hl hi
  let c := 1 + (|A.K|/A.amin+C)/2
  have ha := A.amin_pos
  have hc : 0 ≤ c := by unfold c; positivity
  let G (w : ℝ × ℝ) := exp K ^ 2 * exp K * (c + 2*g w)
  have hn (w : ℝ × ℝ) : 0 ≤ G w := by unfold G; have := h₀ w; positivity
  refine ⟨G,by unfold G; fun_prop,hn,
    ((integrable_const c).fun_add (hg'.const_mul 2)).const_mul _,?_⟩
  have hsub : volume.restrict (Icc δ d.T) ≤ d.scalarModel.clock :=
    Measure.restrict_mono (Icc_subset_Icc hδ.le le_rfl) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc,hg'',ae_mono hsub B.price_times]
    with t ht he hreg
  have ht' : t ∈ Icc 0 d.T := ⟨hδ.le.trans ht.1,ht.2⟩
  obtain ⟨E,hE,hM⟩ := he
  obtain ⟨F,hF,hV⟩ := hv _ ht' hreg
  obtain ⟨J,hJ,hA⟩ := A.log_price_slope ht'
  let U := {z : ℝ × ℝ | z.1 ∈ E ∧ z ∈ F ∧ z.1 ∈ J}
  refine ⟨U,(Measure.quasiMeasurePreserving_fst.ae hE).and
    (hF.and (Measure.quasiMeasurePreserving_fst.ae hJ)),fun y hy x z hx hz hx' hz' => ?_⟩
  have aux (a b : ℝ) (ha : (a,y) ∈ U) (hb : (b,y) ∈ U)
      (ha' : a ∈ Icc (-K) K) (hb' : b ∈ Icc (-K) K)
      (ho : d.cash S.p (t,b,y) ≤ d.cash S.p (t,a,y)) :
      (d.cash S.p (t,a,y)-d.cash S.p (t,b,y))^2 ≤
      |exp a-exp b| * (|d.variance S.p (t,a,y)| * G (t,a) +
        |d.variance S.p (t,b,y)| * G (t,b)) :=
    (ordered_gap ht' (hi hy) ha' hb' hC (h₀ _) (hA _ ha.2.2 _ hb.2.2)
      (hV y hy a b ha.2.1 hb.2.1) (hM a ha.1 b hb.1 ha' hb') ho).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (abs_nonneg _) (hn _))) (abs_nonneg _))
  rcases le_total (d.cash S.p (t,z,y)) (d.cash S.p (t,x,y)) with ho|ho
  · exact aux x z hx hz hx' hz' ho
  rw [sub_sq_comm,abs_sub_comm,add_comm]
  exact aux z x hz hx hz' hx' ho

end
end LSV.Calibration.V5
