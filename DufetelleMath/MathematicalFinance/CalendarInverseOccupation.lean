import LSV.Calibration.FluxEstimates.InverseJensen

/-! Transfer of one-time inverse variance budgets to a calendar cell. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Jensen for the normalized time fibre gives the exact inverse
occupation factor for a finite cell with positive time mass. -/
theorem calendar_inverseOccupation_rpow_le {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (V : T → ℝ) {h p : ℝ}
    (hh : 0 < h) (hν : ν.real univ = h) (hp : 0 < p)
    (hV : ∀ t, 0 < V t) (hInt : Integrable V ν)
    (hInv : Integrable (fun t => (V t)^(-p)) ν) :
    (∫ t, V t ∂ν)^(-p) ≤ h^(-p-1)*(∫ t, (V t)^(-p) ∂ν) := by
  have hOne : (∫ _ : T, (1:ℝ) ∂ν) = h := by simp [integral_const,hν]
  have hJensen := LSV.FluxEstimates.conditional_inverse_rpow_all ν (fun _ => 1) V h p
    hh hp (integrable_const 1) (ae_of_all _ (fun _ => zero_le_one)) hOne hV
    (by simpa only [mul_one] using hInt) (by simpa only [mul_one] using hInv)
  simp only [mul_one] at hJensen
  rw [Real.div_rpow (integral_nonneg fun t => (hV t).le) hh.le] at hJensen
  have hScale : 0 < h^(-p) := Real.rpow_pos_of_pos hh _
  have he : h^(-p-1) = h^(-p)/h := by
    rw [Real.rpow_sub hh,Real.rpow_one]
  rw [he,div_mul_eq_mul_div]
  apply (le_div_iff₀ hh).mpr
  have hMul := (div_le_iff₀ hScale).mp (show
      h*(∫ t, V t ∂ν)^(-p)/h^(-p) ≤ ∫ t, (V t)^(-p) ∂ν by simpa only [mul_div_assoc] using hJensen)
  simpa only [mul_comm] using hMul

end DufetelleMath.MathematicalFinance
