import Foundations.Optimization.AffineDomination
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Certified coupon envelopes

The exterior values at the endpoints give a secant. Two affine witness
values give a lower envelope. The bound and termination rate are those
of V13, Proposition 57.2.
-/

open Set

namespace DufetelleMath.Optimization.ConvexEnvelope


/-- Linear interpolation between two exterior values. -/
noncomputable def secant (l r Ul Ur t : ℝ) : ℝ :=
  ((r - t) * Ul + (t - l) * Ur) / (r - l)

private theorem interpolation_weights {l r t : ℝ} (hlr : l < r) (ht : t ∈ Icc l r) :
    let a := (r - t) / (r - l)
    let b := (t - l) / (r - l)
    0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * l + b * r = t := by
  dsimp only
  have hpos : 0 < r - l := sub_pos.mpr hlr
  refine ⟨div_nonneg (sub_nonneg.mpr ht.2) hpos.le,
    div_nonneg (sub_nonneg.mpr ht.1) hpos.le, ?_, ?_⟩
  · rw [← add_div, show r - t + (t - l) = r - l by ring, div_self hpos.ne']
  · field_simp
    ring

private theorem secant_eq_sum (l r Ul Ur t : ℝ) :
    secant l r Ul Ur t = (r - t) / (r - l) * Ul + (t - l) / (r - l) * Ur := by
  rw [secant, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- Every convex value function lies below its certified exterior chord. -/
theorem le_secant {V : ℝ → ℝ} {l r Ul Ur t : ℝ}
    (hV : ConvexOn ℝ (Icc l r) V) (hlr : l < r) (ht : t ∈ Icc l r)
    (hl : V l ≤ Ul) (hr : V r ≤ Ur) : V t ≤ secant l r Ul Ur t := by
  obtain ⟨ha, hb, hab, hs⟩ := interpolation_weights hlr ht
  change _ ≤ _ at ha hb
  calc
    V t ≤ ((r - t) / (r - l)) * V l + ((t - l) / (r - l)) * V r := by
      simpa only [smul_eq_mul, hs] using hV.2 (left_mem_Icc.mpr hlr.le)
        (right_mem_Icc.mpr hlr.le) ha hb hab
    _ ≤ _ := by
      rw [secant_eq_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hr hb)

/-- Combined inner and outer bounds on the entire coupon interval. -/
theorem bounds {V : ℝ → ℝ} (L R : AffineLine ℝ) {l r Ul Ur t : ℝ}
    (hV : ConvexOn ℝ (Icc l r) V) (hlr : l < r) (ht : t ∈ Icc l r)
    (hl : V l ≤ Ul) (hr : V r ≤ Ur)
    (hL : ∀ s ∈ Icc l r, L.eval s ≤ V s) (hR : ∀ s ∈ Icc l r, R.eval s ≤ V s) :
    max (L.eval t) (R.eval t) ≤ V t ∧ V t ≤ secant l r Ul Ur t :=
  ⟨max_le (hL t ht) (hR t ht), le_secant hV hlr ht hl hr⟩

private theorem eval_le_add_abs {L : AffineLine ℝ} {D x t : ℝ}
    (hL : |L.slope| ≤ D) : L.eval x ≤ L.eval t + D * |x - t| := by
  apply sub_le_iff_le_add'.mp
  rw [show L.eval x - L.eval t = L.slope * (x - t) by simp [AffineLine.eval]; ring]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hL (abs_nonneg _))

/-- The gap is bounded by the endpoint error plus D times half the interval length. -/
theorem width_le (L R : AffineLine ℝ) {l r Ul Ur D η t : ℝ}
    (hlr : l < r) (ht : t ∈ Icc l r) (hD : 0 ≤ D)
    (hL : |L.slope| ≤ D) (hR : |R.slope| ≤ D)
    (hl : Ul ≤ L.eval l + η) (hr : Ur ≤ R.eval r + η) :
    secant l r Ul Ur t - max (L.eval t) (R.eval t) ≤ η + D * (r - l) / 2 := by
  obtain ⟨ha, hb, hab, _⟩ := interpolation_weights hlr ht
  let a := (r - t) / (r - l)
  let b := (t - l) / (r - l)
  let m := max (L.eval t) (R.eval t)
  have hl' : Ul ≤ m + η + D * (t - l) := by
    have hh := eval_le_add_abs (x := l) (t := t) hL
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub] at hh
    linarith [le_max_left (L.eval t) (R.eval t)]
  have hr' : Ur ≤ m + η + D * (r - t) := by
    have hh := eval_le_add_abs (x := r) (t := t) hR
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
    linarith [le_max_right (L.eval t) (R.eval t)]
  have hsec :
      secant l r Ul Ur t ≤ a * (m + η + D * (t - l)) + b * (m + η + D * (r - t)) := by
    rw [secant_eq_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hl' ha) (mul_le_mul_of_nonneg_left hr' hb)
  have hturn : a * (t - l) + b * (r - t) ≤ (r - l) / 2 := by
    change (r - t) / (r - l) * (t - l) + (t - l) / (r - l) * (r - t) ≤ _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ (sub_pos.mpr hlr)]
    nlinarith [sq_nonneg ((r - t) - (t - l))]
  have hadd : a + b = 1 := hab
  calc
    _ ≤ (a * (m + η + D * (t - l)) + b * (m + η + D * (r - t))) - m :=
      sub_le_sub_right hsec _
    _ = η + D * (a * (t - l) + b * (r - t)) := by linear_combination (m + η) * hadd
    _ ≤ _ := by
      simpa [mul_div_assoc] using add_le_add_left (mul_le_mul_of_nonneg_left hturn hD) η

/-- With both children at most 3/4 as long as their parent, the uniform
width criterion must eventually hold on every branch. -/
theorem subdivision_terminates (length : ℕ → ℝ) {D η ε : ℝ}
    (hnonneg : 0 ≤ length 0) (hD : 0 ≤ D) (hgap : η < ε)
    (hstep : ∀ n, length (n + 1) ≤ (3 / 4 : ℝ) * length n) :
    ∃ n, η + D * length n / 2 ≤ ε := by
  have hlen (n : ℕ) : length n ≤ (3 / 4 : ℝ) ^ n * length 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let C := D * length 0 / 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hD hnonneg) (by norm_num)
  by_cases hz : C = 0
  · exact ⟨0, by change η + C ≤ ε; rw [hz, add_zero]; exact hgap.le⟩
  · have hc : 0 < C := lt_of_le_of_ne hC (Ne.symm hz)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hgap) hc)
      (show (3 / 4 : ℝ) < 1 by norm_num)
    have hbound := (lt_div_iff₀ hc).mp hn
    refine ⟨n, ?_⟩
    have hprod := mul_le_mul_of_nonneg_left (hlen n) hD
    have hs : D * length n / 2 ≤ (3 / 4 : ℝ) ^ n * C := by
      dsimp [C]
      rw [← mul_div_assoc, ← mul_left_comm D]
      exact div_le_div_of_nonneg_right hprod (by norm_num)
    linarith

private theorem eval_mono (L : AffineLine ℝ) (hs : 0 ≤ L.slope) : Monotone L.eval :=
  fun _ _ hab => add_le_add_left (mul_le_mul_of_nonneg_left hab hs) _

private theorem eval_antitone (L : AffineLine ℝ) (hs : L.slope ≤ 0) : Antitone L.eval :=
  fun _ _ hab => add_le_add_left (mul_le_mul_of_nonpos_left hab hs) _

private theorem min_width_le_mixed (A B : AffineLine ℝ) {l r bound t : ℝ}
    (ht : t ∈ Icc l r) (ha : 0 ≤ A.slope) (hb : B.slope ≤ 0) (hs : B.slope < A.slope)
    (hl : min (A.eval l) (B.eval l) ≤ bound) (hr : min (A.eval r) (B.eval r) ≤ bound)
    (hc : ∀ c ∈ Ioo l r, A.eval c = B.eval c → min (A.eval c) (B.eval c) ≤ bound) :
    min (A.eval t) (B.eval t) ≤ bound := by
  let c := (B.intercept - A.intercept) / (A.slope - B.slope)
  have hc' : c * (A.slope - B.slope) = B.intercept - A.intercept :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')
  have he : A.eval c = B.eval c := by
    unfold AffineLine.eval
    linear_combination hc'
  have hm := eval_mono A ha
  have hn := eval_antitone B hb
  by_cases hcl : c ≤ l
  · have hbAl : B.eval l ≤ A.eval l := (hn hcl).trans (he.ge.trans (hm hcl))
    exact (min_le_right _ _).trans ((hn ht.1).trans ((min_eq_right hbAl) ▸ hl))
  by_cases hrc : r ≤ c
  · have haBr : A.eval r ≤ B.eval r := (hm hrc).trans (he.le.trans (hn hrc))
    exact (min_le_left _ _).trans ((hm ht.2).trans ((min_eq_left haBr) ▸ hr))
  have hcb := hc c ⟨lt_of_not_ge hcl, lt_of_not_ge hrc⟩ he
  rcases le_total t c with htc | hct
  · exact (min_le_left _ _).trans ((hm htc).trans (by simpa [he] using hcb))
  · exact (min_le_right _ _).trans ((hn hct).trans (by simpa [he] using hcb))

private theorem min_width_le (A B : AffineLine ℝ) {l r bound t : ℝ} (ht : t ∈ Icc l r)
    (hl : min (A.eval l) (B.eval l) ≤ bound) (hr : min (A.eval r) (B.eval r) ≤ bound)
    (hc : ∀ c ∈ Ioo l r, A.slope ≠ B.slope → A.eval c = B.eval c →
      min (A.eval c) (B.eval c) ≤ bound) :
    min (A.eval t) (B.eval t) ≤ bound := by
  by_cases ha : 0 ≤ A.slope
  · by_cases hb : 0 ≤ B.slope
    · exact (min_le_min (eval_mono A ha ht.2) (eval_mono B hb ht.2)).trans hr
    · have hlt : B.slope < A.slope := (lt_of_not_ge hb).trans_le ha
      exact min_width_le_mixed A B ht ha (le_of_not_ge hb) hlt hl hr
        (fun c hmem => hc c hmem hlt.ne')
  · by_cases hb : 0 ≤ B.slope
    · have hlt : A.slope < B.slope := (lt_of_not_ge ha).trans_le hb
      rw [min_comm]
      exact min_width_le_mixed B A ht hb (le_of_not_ge ha) hlt
        (by rwa [min_comm]) (by rwa [min_comm])
        (fun c hmem heq => by simpa only [min_comm] using hc c hmem hlt.ne heq.symm)
    · exact (min_le_min (eval_antitone A (le_of_not_ge ha) ht.1)
        (eval_antitone B (le_of_not_ge hb) ht.1)).trans hl

private def difference (S L : AffineLine ℝ) : AffineLine ℝ :=
  ⟨S.slope - L.slope, S.intercept - L.intercept⟩

private theorem difference_eval (S L : AffineLine ℝ) (t : ℝ) :
    (difference S L).eval t = S.eval t - L.eval t := by
  simp [difference, AffineLine.eval]
  ring

private theorem sub_max_eq_min_sub (s l r : ℝ) : s - max l r = min (s - l) (s - r) := by
  rcases le_total l r with hl | hr
  · rw [max_eq_right hl, min_eq_right (sub_le_sub_left hl s)]
  · rw [max_eq_left hr, min_eq_left (sub_le_sub_left hr s)]

/-- To bound the gap between a chord and the larger of two witness lines,
test only the endpoints and the unique interior intersection, if it exists. -/
theorem affine_gap_le_of_endpoints_crossing (S L R : AffineLine ℝ) {l r bound t : ℝ}
    (ht : t ∈ Icc l r)
    (hl : S.eval l - max (L.eval l) (R.eval l) ≤ bound)
    (hr : S.eval r - max (L.eval r) (R.eval r) ≤ bound)
    (hc : ∀ c ∈ Ioo l r, L.slope ≠ R.slope → L.eval c = R.eval c →
      S.eval c - max (L.eval c) (R.eval c) ≤ bound) :
    S.eval t - max (L.eval t) (R.eval t) ≤ bound := by
  simp only [sub_max_eq_min_sub, ← difference_eval] at hl hr hc ⊢
  refine min_width_le (difference S L) (difference S R) ht hl hr ?_
  intro c hmem hs he
  apply hc c hmem
  · intro hsame
    apply hs
    simp [difference, hsame]
  · simp only [difference_eval] at he
    linarith

/-- Two distinct slopes have at most one intersection, so the interior test is a single point. -/
theorem unique_crossing (L R : AffineLine ℝ) (hLR : L.slope ≠ R.slope) :
    Set.Subsingleton {x | L.eval x = R.eval x} := by
  intro x hx y hy
  have hx' : L.eval x = R.eval x := hx
  have hy' : L.eval y = R.eval y := hy
  have hz : (L.slope - R.slope) * (x - y) = 0 := by
    unfold AffineLine.eval at hx' hy'
    linear_combination hx' - hy'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hLR))

/-- A rational segment with two exterior endpoint values and two interior witnesses. -/
structure SegmentCertificate where
  left : ℚ
  right : ℚ
  upperLeft : ℚ
  upperRight : ℚ
  lowerLeft : AffineLine ℚ
  lowerRight : AffineLine ℚ

namespace SegmentCertificate

/-- The chord through the exterior endpoint values, in slope-intercept form. -/
def upper (s : SegmentCertificate) : AffineLine ℚ :=
  ⟨(s.upperRight - s.upperLeft) / (s.right - s.left),
    (s.right * s.upperLeft - s.left * s.upperRight) / (s.right - s.left)⟩

/-- The crossing is used only when the two lower slopes are distinct. -/
def crossing (s : SegmentCertificate) : ℚ :=
  (s.lowerRight.intercept - s.lowerLeft.intercept) /
    (s.lowerLeft.slope - s.lowerRight.slope)

def gap (s : SegmentCertificate) (t : ℚ) : ℚ :=
  s.upper.eval t - max (s.lowerLeft.eval t) (s.lowerRight.eval t)

/-- Check the width at the endpoints and, for distinct slopes, at an interior crossing. -/
def verifyWidth (s : SegmentCertificate) (ε : ℚ) : Bool :=
  decide (s.left < s.right ∧ s.gap s.left ≤ ε ∧ s.gap s.right ≤ ε ∧
    (s.lowerLeft.slope ≠ s.lowerRight.slope ∧ s.left < s.crossing ∧ s.crossing < s.right →
      s.gap s.crossing ≤ ε))

theorem left_lt_right_of_verifyWidth {s : SegmentCertificate} {ε : ℚ}
    (h : s.verifyWidth ε = true) : s.left < s.right :=
  (of_decide_eq_true h).1

private theorem cast_gap (s : SegmentCertificate) (t : ℚ) :
    (s.gap t : ℝ) = s.upper.toReal.eval t -
      max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t) := by
  simp [gap, Rat.cast_max]

private theorem upper_eval_eq_secant (s : SegmentCertificate) (t : ℝ)
    (hlt : s.left < s.right) :
    s.upper.toReal.eval t = secant s.left s.right s.upperLeft s.upperRight t := by
  have hn : (s.right : ℝ) - s.left ≠ 0 := sub_ne_zero.mpr (Rat.cast_lt.mpr hlt).ne'
  simp only [upper, AffineLine.toReal, AffineLine.eval, secant, Rat.cast_sub,
    Rat.cast_div, Rat.cast_mul]
  field_simp
  ring

/-- Acceptance bounds the gap at every real parameter of the interval. -/
theorem verifyWidth_sound {s : SegmentCertificate} {ε : ℚ}
    (h : s.verifyWidth ε = true) {t : ℝ} (ht : t ∈ Icc (s.left : ℝ) s.right) :
    s.upper.toReal.eval t - max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t) ≤
      (ε : ℝ) := by
  obtain ⟨_, hl, hr, hc⟩ := of_decide_eq_true h
  apply affine_gap_le_of_endpoints_crossing s.upper.toReal s.lowerLeft.toReal s.lowerRight.toReal ht
  · rw [← s.cast_gap]
    exact Rat.cast_le.mpr hl
  · rw [← s.cast_gap]
    exact Rat.cast_le.mpr hr
  · intro c hmem hsl he
    have hne : s.lowerLeft.slope ≠ s.lowerRight.slope := by
      intro heq
      apply hsl
      simp [AffineLine.toReal, heq]
    have hn : (s.lowerLeft.slope : ℝ) - s.lowerRight.slope ≠ 0 :=
      sub_ne_zero.mpr hsl
    have hcross : s.lowerLeft.toReal.eval (s.crossing : ℝ) =
        s.lowerRight.toReal.eval (s.crossing : ℝ) := by
      unfold crossing AffineLine.eval AffineLine.toReal
      dsimp only
      push_cast
      field_simp
      ring
    have heq : c = (s.crossing : ℝ) :=
      unique_crossing s.lowerLeft.toReal s.lowerRight.toReal hsl he hcross
    subst c
    rw [← s.cast_gap]
    exact Rat.cast_le.mpr (hc ⟨hne, Rat.cast_lt.mp hmem.1, Rat.cast_lt.mp hmem.2⟩)

/-- The midpoint of an accepted segment guarantees half the declared width. -/
theorem verifyWidth_mark_sound {s : SegmentCertificate} {ε : ℚ} {V : ℝ → ℝ}
    (h : s.verifyWidth ε = true) (hV : ConvexOn ℝ (Icc (s.left : ℝ) s.right) V)
    (hleft : V s.left ≤ (s.upperLeft : ℝ)) (hright : V s.right ≤ (s.upperRight : ℝ))
    (hL : ∀ t ∈ Icc (s.left : ℝ) s.right, s.lowerLeft.toReal.eval t ≤ V t)
    (hR : ∀ t ∈ Icc (s.left : ℝ) s.right, s.lowerRight.toReal.eval t ≤ V t)
    {t : ℝ} (ht : t ∈ Icc (s.left : ℝ) s.right) :
    |V t - (s.upper.toReal.eval t +
      max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t)) / 2| ≤ (ε : ℝ) / 2 := by
  have hlr := left_lt_right_of_verifyWidth h
  have hb := bounds s.lowerLeft.toReal s.lowerRight.toReal hV (Rat.cast_lt.mpr hlr) ht
    hleft hright hL hR
  rw [← s.upper_eval_eq_secant t hlr] at hb
  have hwidth := verifyWidth_sound h ht
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

end SegmentCertificate

end DufetelleMath.Optimization.ConvexEnvelope
