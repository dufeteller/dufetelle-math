import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating a derivative up to a one-sided weak boundary value. -/

open Filter MeasureTheory Set
open scoped Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.Analysis

/-- An integrable derivative on the positive half of a finite interval
integrates to the difference using the right limit at zero. -/
theorem integral_Ioo_derivative_eq_of_right_limit {T ℓ : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ℓ)) (hD : ∀ y ∈ Ioc 0 T, HasDerivAt f (g y) y)
    (hI : IntegrableOn g (Ioo 0 T)) : (∫ y in Ioo 0 T, g y) = f T-ℓ := by
  let F (y : ℝ) := if y = 0 then ℓ else f y
  have h₀ : F 0 = ℓ := by simp [F]
  have hc : ContinuousWithinAt F (Ioi 0) 0 := by
    change Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0))
    rw [h₀]
    have hne : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), y ∈ Ioi 0 := self_mem_nhdsWithin
    exact hlim.congr' (hne.mono fun y hy => (ite_eq_right hy.ne').symm)
  have hpos (y : ℝ) (hy : y ∈ Ioc 0 T) : HasDerivAt F (g y) y := by
    refine (hD y hy).congr_of_eventuallyEq ?_
    have hb : ∀ᶠ z : ℝ in 𝓝 y, 0 < z := lt_mem_nhds hy.1
    exact hb.mono (fun z hz => ite_eq_right hz.ne')
  have hSet : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
    ext y
    simp only [mem_insert_iff,mem_Ioi,mem_Ici]
    exact ⟨fun h => h.elim (fun h => h.ge) le_of_lt,fun h => h.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr⟩
  have hc' : ContinuousWithinAt F (Ici 0) 0 := hSet ▸ hc.insert
  have hF : ContinuousOn F (Icc 0 T) := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy₀
    · exact hc'.mono Icc_subset_Ici_self
    · exact (hpos y ⟨hy₀,hy.2⟩).continuousAt.continuousWithinAt
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hI
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF
    (fun y hy => hpos y ⟨hy.1,hy.2.le⟩) hi
  rw [intervalIntegral.integral_of_le hT.le,← restrict_Ioo_eq_restrict_Ioc,h₀,
    show F T = f T from ite_eq_right hT.ne'] at he
  exact he

end DufetelleMath.Analysis
