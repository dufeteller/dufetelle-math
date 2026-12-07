import Foundations.Optimization.ConvexEnvelope

/-! Adaptive subdivision with a verified rational width test. -/

open Set

namespace DufetelleMath.Optimization.ConvexEnvelope

/-- The exterior value and the physical affine witness returned by a node oracle. -/
structure NodeBound where
  upper : ℚ
  lower : AffineLine ℚ

def segmentOf (sample : ℚ → NodeBound) (l r : ℚ) : SegmentCertificate where
  left := l
  right := r
  upperLeft := (sample l).upper
  upperRight := (sample r).upper
  lowerLeft := (sample l).lower
  lowerRight := (sample r).lower

/-- Use the crossing of the two lower witnesses, clipped to the middle half.
Parallel lines use the midpoint. Both children lose at least one quarter of the length. -/
def subdivisionPoint (s : SegmentCertificate) : ℚ :=
  let candidate := if s.lowerLeft.slope = s.lowerRight.slope then (s.left + s.right) / 2 else s.crossing
  min ((s.left + 3 * s.right) / 4) (max ((3 * s.left + s.right) / 4) candidate)

theorem subdivisionPoint_bounds (s : SegmentCertificate) (h : s.left < s.right) :
    s.left < subdivisionPoint s ∧ subdivisionPoint s < s.right ∧
      subdivisionPoint s - s.left ≤ (3 / 4) * (s.right - s.left) ∧
      s.right - subdivisionPoint s ≤ (3 / 4) * (s.right - s.left) := by
  have hl : (3 * s.left + s.right) / 4 ≤ subdivisionPoint s := by
    unfold subdivisionPoint
    exact le_min (by linarith) (le_max_left _ _)
  have hr : subdivisionPoint s ≤ (s.left + 3 * s.right) / 4 := min_le_left _ _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Subdivide only segments whose width test fails. The oracle can use an
external optimizer. An unsuccessful leaf returns none. -/
def adaptiveSegments (sample : ℚ → NodeBound) (tol : ℚ) : ℕ → ℚ → ℚ → Option (List SegmentCertificate)
  | fuel, l, r =>
    let s := segmentOf sample l r
    if s.verifyWidth tol then some [s] else
      match fuel with
      | 0 => none
      | k + 1 => do
        let t := subdivisionPoint s
        let a ← adaptiveSegments sample tol k l t
        let b ← adaptiveSegments sample tol k t r
        return a ++ b

/-- Returned certificates cover every real parameter between the endpoints
and individually pass the executable width test. -/
theorem adaptiveSegments_sound (sample : ℚ → NodeBound) (tol : ℚ) (fuel : ℕ)
    {l r : ℚ} (hlr : l < r) {segments : List SegmentCertificate}
    (h : adaptiveSegments sample tol fuel l r = some segments) :
    (∀ s ∈ segments, s.verifyWidth tol = true) ∧
      ∀ t : ℝ, t ∈ Icc (l : ℝ) r → ∃ s ∈ segments, t ∈ Icc (s.left : ℝ) s.right := by
  induction fuel generalizing l r segments with
  | zero =>
    by_cases htest : (segmentOf sample l r).verifyWidth tol = true
    · have he : segments = [segmentOf sample l r] := by simpa [adaptiveSegments, htest] using h.symm
      subst segments
      refine ⟨fun s hs => ?_, fun t ht => ⟨segmentOf sample l r, by simp, ht⟩⟩
      obtain rfl : s = segmentOf sample l r := List.mem_singleton.mp hs
      exact htest
    · simp [adaptiveSegments, htest] at h
  | succ k ih =>
    by_cases htest : (segmentOf sample l r).verifyWidth tol = true
    · have he : segments = [segmentOf sample l r] := by simpa [adaptiveSegments, htest] using h.symm
      subst segments
      refine ⟨fun s hs => ?_, fun t ht => ⟨segmentOf sample l r, by simp, ht⟩⟩
      obtain rfl : s = segmentOf sample l r := List.mem_singleton.mp hs
      exact htest
    let t := subdivisionPoint (segmentOf sample l r)
    have hb := subdivisionPoint_bounds (segmentOf sample l r) hlr
    have hl : l < t := hb.1
    have hr : t < r := hb.2.1
    have h' : (do
      let a ← adaptiveSegments sample tol k l t
      let b ← adaptiveSegments sample tol k t r
      return a ++ b) = some segments := by simpa only [adaptiveSegments, htest, Bool.false_eq_true, ite_false, t] using h
    cases ha : adaptiveSegments sample tol k l t with
    | none => simp [ha] at h'
    | some a =>
      cases hb' : adaptiveSegments sample tol k t r with
      | none => simp [ha, hb'] at h'
      | some b =>
        have he : a ++ b = segments := by simpa [ha, hb'] using h'
        subst segments
        obtain ⟨hchecka, hcovera⟩ := ih hl ha
        obtain ⟨hcheckb, hcoverb⟩ := ih hr hb'
        constructor
        · intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact hchecka s hs
          · exact hcheckb s hs
        · intro x hx
          by_cases hxt : x ≤ (t : ℝ)
          · obtain ⟨s, hs, hxs⟩ := hcovera x ⟨hx.1, hxt⟩
            exact ⟨s, List.mem_append_left _ hs, hxs⟩
          · obtain ⟨s, hs, hxs⟩ := hcoverb x ⟨(le_of_not_ge hxt), hx.2⟩
            exact ⟨s, List.mem_append_right _ hs, hxs⟩

private theorem verifyWidth_of_width_bound (s : SegmentCertificate) (tol : ℚ)
    (hlr : s.left < s.right)
    (hbound : ∀ t ∈ Icc (s.left : ℝ) s.right,
      s.upper.toReal.eval t - max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t) ≤ (tol : ℝ)) :
    s.verifyWidth tol = true := by
  have hRat (t : ℚ) (ht : t ∈ Icc s.left s.right) : s.gap t ≤ tol := by
    have hr : (s.gap t : ℝ) ≤ (tol : ℝ) := by
      simpa [SegmentCertificate.gap, Rat.cast_max] using
        hbound (t : ℝ) ⟨Rat.cast_le.mpr ht.1, Rat.cast_le.mpr ht.2⟩
    exact Rat.cast_le.mp hr
  exact decide_eq_true ⟨hlr, hRat s.left ⟨le_rfl, hlr.le⟩, hRat s.right ⟨hlr.le, le_rfl⟩,
    fun h => hRat s.crossing ⟨h.2.1.le, h.2.2.le⟩⟩

private theorem short_segment_verified (sample : ℚ → NodeBound) {tol D η l r : ℚ}
    (hlr : l < r) (hD : 0 ≤ D)
    (hsolve : ∀ x ∈ Icc l r, |(sample x).lower.slope| ≤ D ∧ (sample x).upper ≤ (sample x).lower.eval x + η)
    (hsmall : η + D * (r - l) / 2 ≤ tol) : (segmentOf sample l r).verifyWidth tol = true := by
  let s := segmentOf sample l r
  obtain ⟨hsl, hel⟩ := hsolve l ⟨le_rfl, hlr.le⟩
  obtain ⟨hsr, her⟩ := hsolve r ⟨hlr.le, le_rfl⟩
  have he (t : ℝ) : s.upper.toReal.eval t = secant l r s.upperLeft s.upperRight t := by
    have hn : (r : ℝ) - l ≠ 0 := sub_ne_zero.mpr (Rat.cast_lt.mpr hlr).ne'
    simp only [s, segmentOf, SegmentCertificate.upper, AffineLine.toReal, AffineLine.eval, secant,
      Rat.cast_sub, Rat.cast_div, Rat.cast_mul]
    field_simp [hn]
    ring
  refine verifyWidth_of_width_bound s tol hlr (fun t ht => ?_)
  rw [he]
  have hsl' : |s.lowerLeft.toReal.slope| ≤ (D : ℝ) := by
    change |((sample l).lower.slope : ℝ)| ≤ (D : ℝ)
    exact_mod_cast hsl
  have hsr' : |s.lowerRight.toReal.slope| ≤ (D : ℝ) := by
    change |((sample r).lower.slope : ℝ)| ≤ (D : ℝ)
    exact_mod_cast hsr
  have hel' : (s.upperLeft : ℝ) ≤ s.lowerLeft.toReal.eval l + (η : ℝ) := by
    have hh : ((sample l).upper : ℝ) ≤ (((sample l).lower.eval l + η : ℚ) : ℝ) := Rat.cast_le.mpr hel
    simpa [s, segmentOf] using hh
  have her' : (s.upperRight : ℝ) ≤ s.lowerRight.toReal.eval r + (η : ℝ) := by
    have hh : ((sample r).upper : ℝ) ≤ (((sample r).lower.eval r + η : ℚ) : ℝ) := Rat.cast_le.mpr her
    simpa [s, segmentOf] using hh
  have hwidth := width_le s.lowerLeft.toReal s.lowerRight.toReal (Rat.cast_lt.mpr hlr) ht
    (Rat.cast_nonneg.mpr hD) hsl' hsr' hel' her'
  exact hwidth.trans (by exact_mod_cast hsmall)

/-- A fuel budget sufficient to reduce the longest branch to the threshold
length guarantees that the solver-independent subdivision succeeds. -/
theorem adaptiveSegments_budget (sample : ℚ → NodeBound) {tol D η : ℚ} (hD : 0 ≤ D) (fuel : ℕ)
    {l r : ℚ} (hlr : l < r)
    (hsolve : ∀ x ∈ Icc l r, |(sample x).lower.slope| ≤ D ∧ (sample x).upper ≤ (sample x).lower.eval x + η)
    (hbudget : η + D * (3 / 4 : ℚ) ^ fuel * (r - l) / 2 ≤ tol) :
    (adaptiveSegments sample tol fuel l r).isSome := by
  induction fuel generalizing l r with
  | zero =>
    have ht := short_segment_verified sample hlr hD hsolve (by simpa using hbudget)
    simp [adaptiveSegments, ht]
  | succ k ih =>
    by_cases htest : (segmentOf sample l r).verifyWidth tol = true
    · simp [adaptiveSegments, htest]
    let t := subdivisionPoint (segmentOf sample l r)
    have hs := subdivisionPoint_bounds (segmentOf sample l r) hlr
    have hl : l < t := hs.1
    have hr : t < r := hs.2.1
    have hc : 0 ≤ D * (3 / 4 : ℚ) ^ k / 2 := by positivity
    have hlen (Δ : ℚ) (hΔ : Δ ≤ (3 / 4) * (r - l)) : η + D * (3 / 4 : ℚ) ^ k * Δ / 2 ≤ tol := by
      calc
        _ = η + (D * (3 / 4 : ℚ) ^ k / 2) * Δ := by ring
        _ ≤ η + (D * (3 / 4 : ℚ) ^ k / 2) * ((3 / 4) * (r - l)) :=
          add_le_add (le_refl η) (mul_le_mul_of_nonneg_left hΔ hc)
        _ = η + D * (3 / 4 : ℚ) ^ (k + 1) * (r - l) / 2 := by rw [pow_succ]; ring
        _ ≤ _ := hbudget
    have ha := ih hl (fun x hx => hsolve x ⟨hx.1, hx.2.trans hr.le⟩) (hlen _ hs.2.2.1)
    have hb := ih hr (fun x hx => hsolve x ⟨hl.le.trans hx.1, hx.2⟩) (hlen _ hs.2.2.2)
    obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
    simp only [adaptiveSegments, htest, Bool.false_eq_true, ite_false, ← show t = subdivisionPoint (segmentOf sample l r) from rfl,
      ha', hb']
    rfl

/-- A uniformly accurate node oracle with bounded slopes makes the adaptive
procedure terminate for every tolerance strictly above its node error. -/
theorem adaptiveSegments_terminates (sample : ℚ → NodeBound) {tol D η l r : ℚ}
    (hlr : l < r) (hD : 0 ≤ D) (hgap : η < tol)
    (hsolve : ∀ x ∈ Icc l r, |(sample x).lower.slope| ≤ D ∧ (sample x).upper ≤ (sample x).lower.eval x + η) :
    ∃ fuel, (adaptiveSegments sample tol fuel l r).isSome := by
  let length (n : ℕ) : ℝ := (3 / 4 : ℝ) ^ n * ((r : ℝ) - (l : ℝ))
  have hnon : 0 ≤ length 0 := by simp [length, sub_nonneg.mpr (Rat.cast_le.mpr hlr.le)]
  have hstep (n : ℕ) : length (n + 1) ≤ (3 / 4 : ℝ) * length n := by
    simp [length, pow_succ', mul_assoc]
  obtain ⟨n, hn⟩ := subdivision_terminates length hnon (Rat.cast_nonneg.mpr hD) (Rat.cast_lt.mpr hgap) hstep
  refine ⟨n, adaptiveSegments_budget sample hD n hlr hsolve ?_⟩
  have hc : (η : ℝ) + (D : ℝ) * (3 / 4 : ℝ) ^ n * ((r : ℝ) - (l : ℝ)) / 2 ≤ (tol : ℝ) := by
    simpa only [length, mul_assoc] using hn
  have hh : ((η + D * (3 / 4 : ℚ) ^ n * (r - l) / 2 : ℚ) : ℝ) ≤ (tol : ℝ) := by
    simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow] using hc
  exact Rat.cast_le.mp hh

end DufetelleMath.Optimization.ConvexEnvelope
