import DufetelleMath.MathematicalFinance.HestonAveragedBidiskEnvelope

/-! Published two-cell Heston payoffs for the two puts and the callable note. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The undiscounted put at the first fixing, as a function of the increments. -/
noncomputable def hestonFirstFixingPut (x : ℝ × ℝ) : ℝ := max (1-Real.exp x.1) 0

/-- The undiscounted put at the final fixing, as a function of the increments. -/
noncomputable def hestonFinalFixingPut (x : ℝ × ℝ) : ℝ := max (1-Real.exp (x.1+x.2)) 0

/-- The callable note with an early observation and a discontinuous final coupon. -/
noncomputable def hestonCallableNote (x : ℝ × ℝ) : ℝ :=
  26/25 + if x.1 < 0 then
    3/100+(if 0 ≤ x.1+x.2 then 3/100 else 0)-max (17/20-Real.exp (x.1+x.2)) 0/(17/20)
  else 0

/-- The three payoffs are Borel functions of the Gaussian increments. -/
theorem measurable_hestonTwoCellPayoffs :
    Measurable hestonFirstFixingPut ∧ Measurable hestonFinalFixingPut ∧ Measurable hestonCallableNote := by
  refine ⟨?_,?_,?_⟩
  · unfold hestonFirstFixingPut
    fun_prop
  · unfold hestonFinalFixingPut
    fun_prop
  · unfold hestonCallableNote
    have hDigit : Measurable (fun x : ℝ × ℝ => if 0 ≤ x.1+x.2 then (3/100 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
        measurable_const measurable_const
    have hLoss : Measurable (fun x : ℝ × ℝ => max (17/20-Real.exp (x.1+x.2)) 0/(17/20)) := by
      fun_prop
    exact measurable_const.add (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      ((measurable_const.add hDigit).sub hLoss) measurable_const)

/-- The two puts are bounded by one and the note is bounded by the published
common envelope `1.10`, including at both observation boundaries. -/
theorem hestonTwoCellPayoffs_bounds (x : ℝ × ℝ) :
    hestonFirstFixingPut x ∈ Set.Icc (0 : ℝ) 1 ∧ hestonFinalFixingPut x ∈ Set.Icc (0 : ℝ) 1 ∧
      hestonCallableNote x ∈ Set.Icc (1/25 : ℝ) (11/10) := by
  have hPut (u : ℝ) : max (1-Real.exp u) 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _,max_le (by linarith [Real.exp_pos u]) (by norm_num)⟩
  refine ⟨hPut x.1,hPut (x.1+x.2),?_⟩
  have hLoss₀ : 0 ≤ max (17/20-Real.exp (x.1+x.2)) 0/(17/20) :=
    div_nonneg (le_max_right _ _) (by norm_num)
  have hLoss : max (17/20-Real.exp (x.1+x.2)) 0/(17/20) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 17/20),one_mul]
    exact max_le (sub_le_self _ (Real.exp_nonneg _)) (by norm_num)
  by_cases hx : x.1 < 0
  · by_cases ht : 0 ≤ x.1+x.2
    · simp only [hestonCallableNote,ite_eq_left hx,ite_eq_left ht,Set.mem_Icc]
      constructor <;> linarith
    · simp only [hestonCallableNote,ite_eq_left hx,ite_eq_right ht,Set.mem_Icc]
      constructor <;> linarith
  · simp only [hestonCallableNote,ite_eq_right hx,Set.mem_Icc]
    norm_num

/-- Under the published moment budgets the three exact price functions have
the common bound on the bidisk, including the callable note's jumps. -/
theorem hestonTwoCellPrice_analytic_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {A₁ A₂ Z₁ Z₂ : Ω → ℝ}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (hScore₁ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₁ w)^2/(8*A₁ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hScore₂ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₂ w)^2/(8*A₂ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hTime : (∫⁻ w, ENNReal.ofReal (Real.exp
      (3*hestonBidiskMomentRate*(1+4/25)^2*(A₁ w+A₂ w))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))))
    (f : ℝ × ℝ → ℝ) (hf : f = hestonFirstFixingPut ∨ f = hestonFinalFixingPut ∨ f = hestonCallableNote) :
    let R := (4/25 : ℝ)
    let P (a b : ℂ) := ∫ w, hestonConditionalIncrementProductPayoff (fun x => (f x : ℂ))
      (-7/10) (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) a b ∂μ
    (∀ b ∈ Metric.ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun a => P a b) (Metric.ball 1 R)) ∧
    (∀ a ∈ Metric.ball (1 : ℂ) R, AnalyticOnNhd ℂ (fun b => P a b) (Metric.ball 1 R)) ∧
    ∀ a ∈ Metric.closedBall (1 : ℂ) R, ∀ b ∈ Metric.closedBall (1 : ℂ) R, ‖P a b‖ < 16 := by
  have hm : Measurable f := by
    rcases hf with rfl | rfl | rfl
    · exact measurable_hestonTwoCellPayoffs.1
    · exact measurable_hestonTwoCellPayoffs.2.1
    · exact measurable_hestonTwoCellPayoffs.2.2
  have hB (x : ℝ × ℝ) : ‖(f x : ℂ)‖ ≤ (11/10 : ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨h₁,h₂,h₃⟩ := hestonTwoCellPayoffs_bounds x
    rcases hf with rfl | rfl | rfl
    · exact (abs_of_nonneg h₁.1).trans_le (h₁.2.trans (by norm_num))
    · exact (abs_of_nonneg h₂.1).trans_le (h₂.2.trans (by norm_num))
    · exact (abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/25).trans h₃.1)).trans_le h₃.2
  exact hestonAveragedBidiskPrice_analytic_and_bound hA₁ hA₂ hZ₁ hZ₂ hPos₁ hPos₂
    (fun x => (f x : ℂ)) (Complex.continuous_ofReal.measurable.comp hm) hB hScore₁ hScore₂ hTime

end DufetelleMath.MathematicalFinance
