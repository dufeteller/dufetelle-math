import DufetelleMath.MathematicalFinance.PrescribedMixtureRegularity

/-! Accumulated variances for the three groups of the prescribed calendar. -/

open Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance

/-- Scalar variance level of a calendar block for the upper or lower component. -/
def publishedComponentVarianceRate (market block : Fin 3) (upper : Bool) : ℚ :=
  let daily := (publishedSquaredReturnCalendar 0 market block).daily
  252*daily.meanVariance*(1+(if upper then 1 else -1)*daily.localSpread)

private noncomputable def publishedBlockElapsed (t : ℝ) (i : Fin 3) : ℝ :=
  ![max 0 (min t (1/12)), max 0 (min t (1/2)-1/12), max 0 (min t 1-1/2)] i

/-- The two component accumulated variances over the quoted first month,
remainder of the first semester and second semester. -/
noncomputable def publishedAccumulatedVariance (market : Fin 3) (upper : Bool) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, (publishedComponentVarianceRate market i upper : ℝ) * publishedBlockElapsed t i

private theorem publishedBlockElapsed_nonneg (t : ℝ) (i : Fin 3) : 0 ≤ publishedBlockElapsed t i := by
  fin_cases i <;> exact le_max_left _ _

private theorem sum_publishedBlockElapsed {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∑ i : Fin 3, publishedBlockElapsed t i) = t := by
  simp only [Fin.sum_univ_three,publishedBlockElapsed,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,min_eq_left ht.2]
  by_cases h1 : t ≤ 1/12
  · rw [min_eq_left h1, min_eq_left (h1.trans (by norm_num)),
      max_eq_left (sub_nonpos.mpr h1),max_eq_left (sub_nonpos.mpr (h1.trans (by norm_num))),
      max_eq_right ht.1,add_zero,add_zero]
  by_cases h2 : t ≤ 1/2
  · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2,
      max_eq_right (by norm_num), max_eq_right (sub_nonneg.mpr (le_of_not_ge h1)),
      max_eq_left (sub_nonpos.mpr h2)]
    ring
  · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2),
      max_eq_right (by norm_num),max_eq_right (by norm_num),max_eq_right (sub_nonneg.mpr (le_of_not_ge h2))]
    ring

set_option maxRecDepth 12000 in
private theorem publishedComponentVarianceRate_bounds (market block : Fin 3) (upper : Bool) :
    ((9/250 : ℝ)*(189/200)) ≤ (publishedComponentVarianceRate market block upper : ℝ) ∧
      (publishedComponentVarianceRate market block upper : ℝ) ≤ ((11/250 : ℝ)*(211/200)) := by
  have h₁ : ((9/250 : ℚ)*(189/200)) ≤ publishedComponentVarianceRate market block upper := by
    fin_cases market <;> fin_cases block <;> cases upper <;> decide +kernel
  have h₂ : publishedComponentVarianceRate market block upper ≤ ((11/250 : ℚ)*(211/200)) := by
    fin_cases market <;> fin_cases block <;> cases upper <;> decide +kernel
  have hl : ((((9/250 : ℚ)*(189/200)) : ℚ) : ℝ) ≤ (publishedComponentVarianceRate market block upper : ℝ) :=
    Rat.cast_le.mpr h₁
  have hu : (publishedComponentVarianceRate market block upper : ℝ) ≤ ((((11/250 : ℚ)*(211/200)) : ℚ) : ℝ) :=
    Rat.cast_le.mpr h₂
  push_cast at hl hu
  exact ⟨hl,hu⟩

/-- Both accumulated variances stay between the same multiples of the
elapsed time as the uniform ellipticity interval. -/
theorem publishedAccumulatedVariance_bounds (market : Fin 3) (upper : Bool) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    ((9/250 : ℝ)*(189/200))*t ≤ publishedAccumulatedVariance market upper t ∧
      publishedAccumulatedVariance market upper t ≤ ((11/250 : ℝ)*(211/200))*t := by
  unfold publishedAccumulatedVariance
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_right
      (publishedComponentVarianceRate_bounds market i upper).1 (publishedBlockElapsed_nonneg t i)
    simpa only [← Finset.mul_sum, sum_publishedBlockElapsed ht] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_right
      (publishedComponentVarianceRate_bounds market i upper).2 (publishedBlockElapsed_nonneg t i)
    simpa only [← Finset.mul_sum, sum_publishedBlockElapsed ht] using h

set_option maxRecDepth 12000 in
/-- The two accumulations are ordered throughout the calendar. -/
theorem publishedAccumulatedVariance_mono_component (market : Fin 3) (t : ℝ) :
    publishedAccumulatedVariance market false t ≤ publishedAccumulatedVariance market true t := by
  unfold publishedAccumulatedVariance
  apply Finset.sum_le_sum
  intro i _
  have h : publishedComponentVarianceRate market i false ≤ publishedComponentVarianceRate market i true := by
    fin_cases market <;> fin_cases i <;> decide +kernel
  exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr h) (publishedBlockElapsed_nonneg t i)

set_option maxRecDepth 12000 in
/-- The first month's two variance levels agree exactly. -/
theorem publishedAccumulatedVariance_eq_first_month (market : Fin 3) {t : ℝ} (ht : t ≤ 1/12) :
    publishedAccumulatedVariance market false t = publishedAccumulatedVariance market true t := by
  have he : publishedComponentVarianceRate market 0 false = publishedComponentVarianceRate market 0 true := by
    fin_cases market <;> decide +kernel
  have h₁ : publishedBlockElapsed t 1 = 0 := by
    change max 0 (min t (1/2)-1/12) = 0
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans ht))
  have h₂ : publishedBlockElapsed t 2 = 0 := by
    change max 0 (min t 1-1/2) = 0
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (ht.trans (by norm_num))))
  simp only [publishedAccumulatedVariance,Fin.sum_univ_three,h₁,h₂,mul_zero,add_zero,he]

/-- On each open fixing block, the primitive derivative is exactly the
component variance level. -/
theorem publishedAccumulatedVariance_hasDerivAt (market : Fin 3) (upper : Bool) (t : ℝ) (i : Fin 3)
    (ht : t ∈ (![Ioo (0:ℝ) (1/12), Ioo (1/12) (1/2), Ioo (1/2) 1] : Fin 3 → Set ℝ) i) :
    HasDerivAt (publishedAccumulatedVariance market upper) (publishedComponentVarianceRate market i upper : ℝ) t := by
  let a (i : Fin 3) := (publishedComponentVarianceRate market i upper : ℝ)
  fin_cases i
  · change t ∈ Ioo (0:ℝ) (1/12) at ht
    have h := (hasDerivAt_id t).const_mul (a 0)
    have h' : HasDerivAt (fun s => a 0*s) (a 0) t := by simpa only [id_eq,mul_one] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [publishedAccumulatedVariance,Fin.sum_univ_three,publishedBlockElapsed,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      min_eq_left hs.2.le, min_eq_left (hs.2.le.trans (by norm_num : (1:ℝ)/12 ≤ 1/2)),
      min_eq_left (hs.2.le.trans (by norm_num : (1:ℝ)/12 ≤ 1)),max_eq_right hs.1.le,
      max_eq_left (sub_nonpos.mpr hs.2.le),max_eq_left (sub_nonpos.mpr (hs.2.le.trans (by norm_num : (1:ℝ)/12 ≤ 1/2))),
      mul_zero,add_zero,a]
  · change t ∈ Ioo (1/12 : ℝ) (1/2) at ht
    have h := ((((hasDerivAt_id t).sub_const (1/12)).const_mul (a 1)).const_add (a 0*(1/12)))
    have h' : HasDerivAt (fun s => a 0*(1/12)+a 1*(s-1/12)) (a 1) t := by
      simpa only [id_eq,mul_one] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [publishedAccumulatedVariance,Fin.sum_univ_three,publishedBlockElapsed,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      min_eq_right hs.1.le,min_eq_left hs.2.le,min_eq_left (hs.2.le.trans (by norm_num : (1:ℝ)/2 ≤ 1)),
      max_eq_right (by norm_num : (0:ℝ) ≤ 1/12),max_eq_right (sub_nonneg.mpr hs.1.le),
      max_eq_left (sub_nonpos.mpr hs.2.le),mul_zero,add_zero,a]
  · change t ∈ Ioo (1/2 : ℝ) 1 at ht
    have h := ((((hasDerivAt_id t).sub_const (1/2)).const_mul (a 2)).const_add
      (a 0*(1/12)+a 1*(1/2-1/12)))
    have h' : HasDerivAt (fun s => a 0*(1/12)+a 1*(1/2-1/12)+a 2*(s-1/2)) (a 2) t := by
      simpa only [id_eq,mul_one] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [publishedAccumulatedVariance,Fin.sum_univ_three,publishedBlockElapsed,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      min_eq_right ((by norm_num : (1:ℝ)/12 ≤ 1/2).trans hs.1.le),min_eq_right hs.1.le,min_eq_left hs.2.le,
      max_eq_right (by norm_num : (0:ℝ) ≤ 1/12),max_eq_right (by norm_num : (0:ℝ) ≤ 1/2-1/12),
      max_eq_right (sub_nonneg.mpr hs.1.le),a]

/-- Index of the current fixing block, with the later block selected
at a boundary. -/
noncomputable def publishedMixtureBlock (t : ℝ) : Fin 3 :=
  if t < 1/12 then 0 else if t < 1/2 then 1 else 2

/-- The time-indexed local variance of the three published markets. -/
noncomputable def publishedMixtureLocalVariance (market : Fin 3) (t x : ℝ) : ℝ :=
  if t ≤ 0 then (publishedComponentVarianceRate market 0 true : ℝ) else
  let i := publishedMixtureBlock t
  prescribedLognormalMixtureVariance 0 (publishedAccumulatedVariance market true t)
    (publishedAccumulatedVariance market false t)
    (publishedComponentVarianceRate market i true : ℝ) (publishedComponentVarianceRate market i false : ℝ) x

/-- Each component has zero accumulated variance at the initial time. -/
theorem publishedAccumulatedVariance_zero (market : Fin 3) (upper : Bool) :
    publishedAccumulatedVariance market upper 0 = 0 := by
  unfold publishedAccumulatedVariance
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> norm_num [publishedBlockElapsed]

/-- The prescribed log-price law for a published market at time `t`. -/
noncomputable def publishedMixturePriceLaw (market : Fin 3) (t : ℝ) : MeasureTheory.Measure ℝ :=
  prescribedLognormalMixtureLaw 0 (publishedAccumulatedVariance market true t)
    (publishedAccumulatedVariance market false t)

/-- The published log-price law starts from the Dirac mass at zero. -/
theorem publishedMixturePriceLaw_zero (market : Fin 3) :
    publishedMixturePriceLaw market 0 = MeasureTheory.Measure.dirac 0 := by
  unfold publishedMixturePriceLaw
  rw [publishedAccumulatedVariance_zero, publishedAccumulatedVariance_zero, prescribedLognormalMixtureLaw_zero]

private theorem publishedAccumulatedVariance_pos (market : Fin 3) (upper : Bool)
    {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < publishedAccumulatedVariance market upper t :=
  (mul_pos (by norm_num : (0 : ℝ) < (9/250)*(189/200)) ht.1).trans_le
    (publishedAccumulatedVariance_bounds market upper ⟨ht.1.le,ht.2⟩).1

/-- The mixture curve solves the scalar forward equation between the
published time knots, using the actual component variance primitives. -/
theorem publishedMixtureLocalVariance_hasDerivAt_forward (market i : Fin 3) (t x : ℝ)
    (ht : t ∈ (![Ioo (0:ℝ) (1/12), Ioo (1/12) (1/2), Ioo (1/2) 1] : Fin 3 → Set ℝ) i) :
    let q := fun s => prescribedLognormalMixtureDensity 0 (publishedAccumulatedVariance market true s)
      (publishedAccumulatedVariance market false s)
    let flux := fun y => publishedMixtureLocalVariance market t y * q t y
    HasDerivAt (fun s => q s x) ((deriv (deriv flux) x + deriv flux x)/2) t := by
  intro q flux
  have hi : publishedMixtureBlock t = i := by
    fin_cases i
    · change t ∈ Ioo (0:ℝ) (1/12) at ht
      rw [publishedMixtureBlock, ite_eq_left ht.2]
      rfl
    · change t ∈ Ioo (1/12:ℝ) (1/2) at ht
      rw [publishedMixtureBlock, ite_eq_right (not_lt_of_ge ht.1.le), ite_eq_left ht.2]
      rfl
    · change t ∈ Ioo (1/2:ℝ) 1 at ht
      have ht₁ : ¬ t < (1:ℝ)/12 := not_lt_of_ge ((by norm_num : (1:ℝ)/12 ≤ 1/2).trans ht.1.le)
      rw [publishedMixtureBlock, ite_eq_right ht₁, ite_eq_right (not_lt_of_ge ht.1.le)]
      rfl
  have htI : t ∈ Ioc (0:ℝ) 1 := by
    fin_cases i
    · change t ∈ Ioo (0:ℝ) (1/12) at ht
      exact ⟨ht.1,ht.2.le.trans (by norm_num)⟩
    · change t ∈ Ioo (1/12:ℝ) (1/2) at ht
      exact ⟨lt_trans (by norm_num) ht.1,ht.2.le.trans (by norm_num)⟩
    · change t ∈ Ioo (1/2:ℝ) 1 at ht
      exact ⟨lt_trans (by norm_num) ht.1,ht.2.le⟩
  have h := prescribedLognormalMixture_hasDerivAt_forward 0 x t _ _
    (publishedAccumulatedVariance market true) (publishedAccumulatedVariance market false)
    (publishedAccumulatedVariance_pos market true htI) (publishedAccumulatedVariance_pos market false htI)
    (publishedAccumulatedVariance_hasDerivAt market true t i ht)
    (publishedAccumulatedVariance_hasDerivAt market false t i ht)
  simpa only [flux, q, publishedMixtureLocalVariance, ite_eq_right (not_le_of_gt htI.1), hi] using h

/-- The unconditional variance level of the actual mixture equals the
calendar level on every positive time of the year. -/
theorem integral_publishedMixtureLocalVariance (market : Fin 3) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let daily := (publishedSquaredReturnCalendar 0 market (publishedMixtureBlock t)).daily
    (∫ x, publishedMixtureLocalVariance market t x ∂publishedMixturePriceLaw market t) =
      252*(daily.meanVariance : ℝ) := by
  intro daily
  simp only [publishedMixturePriceLaw, publishedMixtureLocalVariance, ite_eq_right (not_le_of_gt ht.1)]
  rw [integral_prescribedLognormalMixtureVariance _ _ _ (publishedAccumulatedVariance_pos market true ht)
    (publishedAccumulatedVariance_pos market false ht)]
  simp only [publishedComponentVarianceRate,ite_true, Bool.false_eq_true,ite_false]
  push_cast
  dsimp only [daily]
  ring

/-- The first month has a spatially constant local variance, including
the initial value. -/
theorem publishedMixtureLocalVariance_first_month (market : Fin 3) {t : ℝ}
    (ht : t < 1/12) :
    publishedMixtureLocalVariance market t = fun _ => (publishedComponentVarianceRate market 0 true : ℝ) := by
  funext x
  by_cases h0 : t ≤ 0
  · simp only [publishedMixtureLocalVariance, ite_eq_left h0]
  have hblock : publishedMixtureBlock t = 0 := by rw [publishedMixtureBlock,ite_eq_left ht]
  have hRate : publishedComponentVarianceRate market 0 false = publishedComponentVarianceRate market 0 true := by
    fin_cases market <;> decide +kernel
  have hA : 0 < publishedAccumulatedVariance market true t :=
    publishedAccumulatedVariance_pos market true ⟨lt_of_not_ge h0,ht.le.trans (by norm_num)⟩
  simp only [publishedMixtureLocalVariance, ite_eq_right h0, hblock, hRate,
    publishedAccumulatedVariance_eq_first_month market ht.le]
  let p := prescribedLognormalDensity 0 (publishedAccumulatedVariance market true t) x
  have hp : 0 < p := ProbabilityTheory.gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hA).ne'
  change ((publishedComponentVarianceRate market 0 true : ℝ) * p +
    (publishedComponentVarianceRate market 0 true : ℝ) * p) / (p+p) = _
  rw [← mul_add,mul_div_cancel_right₀ _ (add_pos hp hp).ne']

/-- The two spatial derivatives are uniformly bounded in time and log
price for the complete published unit-year calendar. -/
theorem publishedMixtureLocalVariance_uniform_deriv_bounds (market : Fin 3) (x : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    let low : ℝ := (9/250)*(189/200)
    let high : ℝ := (11/250)*(211/200)
    let l := low/12
    let d₀ := Real.log (l/high)/2+(l-high)/8
    let c₀ := 1/(2*l)
    |deriv (publishedMixtureLocalVariance market t) x| ≤ (high-low)*(4*Real.sqrt c₀*Real.exp (-d₀)) ∧
      |deriv (deriv (publishedMixtureLocalVariance market t)) x| ≤ (high-low)*(14*c₀*Real.exp (-d₀)) := by
  intro low high l d₀ c₀
  have hl₀ : 0 < low := by dsimp [low]; norm_num
  have hl : 0 < l := div_pos hl₀ (by norm_num)
  have hhigh : 0 ≤ high := by dsimp [high]; norm_num
  have hspread : 0 ≤ high-low := by dsimp [low,high]; norm_num
  have hc : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  by_cases ht₁ : t < 1/12
  · rw [publishedMixtureLocalVariance_first_month market ht₁, deriv_const', deriv_const']
    simp only [abs_zero]
    exact ⟨by positivity,by positivity⟩
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (le_of_not_gt ht₁)
  let A := publishedAccumulatedVariance market true t
  let B := publishedAccumulatedVariance market false t
  let a := (publishedComponentVarianceRate market (publishedMixtureBlock t) true : ℝ)
  let b := (publishedComponentVarianceRate market (publishedMixtureBlock t) false : ℝ)
  have hlB : l ≤ B := by
    change low/12 ≤ B
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by simpa only [one_div] using le_of_not_gt ht₁) hl₀.le).trans
      (publishedAccumulatedVariance_bounds market false ht).1
  have hBA : B ≤ A := publishedAccumulatedVariance_mono_component market t
  have hAhi : A ≤ high := (publishedAccumulatedVariance_bounds market true ht).2.trans
    (mul_le_of_le_one_right hhigh ht.2)
  have hr := prescribedLognormalMixtureVariance_uniform_deriv_bounds 0 a b x hl hlB hBA hAhi
  have ha : low ≤ a ∧ a ≤ high := publishedComponentVarianceRate_bounds market (publishedMixtureBlock t) true
  have hb : low ≤ b ∧ b ≤ high := publishedComponentVarianceRate_bounds market (publishedMixtureBlock t) false
  have hAbs : |a-b| ≤ high-low := abs_le.mpr
    ⟨by linarith only [ha.1,hb.2], by linarith only [ha.2,hb.1]⟩
  have hfun : publishedMixtureLocalVariance market t = prescribedLognormalMixtureVariance 0 A B a b := by
    funext y
    exact ite_eq_right (not_le_of_gt ht₀)
  rw [hfun]
  exact ⟨hr.1.trans (mul_le_mul_of_nonneg_right hAbs (by positivity)),
    hr.2.trans (mul_le_mul_of_nonneg_right hAbs (by positivity))⟩

end DufetelleMath.MathematicalFinance
