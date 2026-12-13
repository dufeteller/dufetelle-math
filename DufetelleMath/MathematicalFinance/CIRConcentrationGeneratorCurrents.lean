import DufetelleMath.MathematicalFinance.CIRProductCompensation
import DufetelleMath.MathematicalFinance.PhysicalMarkedFibreFlux
import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments

/-! Physical generator currents in the separated Heston concentration. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace DufetelleMath.MathematicalFinance

/-- The factor dependence of the normalized crossed remainder for a fixed
price amplitude. It is an affine function of the factor score. -/
noncomputable def cirSeparatedCrossRemainder (A B z : ℝ) : ℝ :=
  (1+A*z)/Real.sqrt (1+A*B)-1-A*(z-B/2)

/-- The derivative of the factor part of the crossed remainder only
involves the first derivative of the score. -/
theorem hasDerivAt_cirSeparatedCrossRemainder {A B y db : ℝ} {b : ℝ → ℝ}
    (hb : HasDerivAt b db y) :
    HasDerivAt (fun z => cirSeparatedCrossRemainder A B (b z))
      (A*((Real.sqrt (1+A*B))⁻¹-1)*db) y := by
  have h := ((((hb.const_mul A).const_add 1).div_const (Real.sqrt (1+A*B))).sub_const 1).sub
    ((hb.sub_const (B/2)).const_mul A)
  convert h using 1
  · funext z
    rfl
  · rw [div_eq_mul_inv]
    ring

/-- The physical CIR multiplier cancels the square root of the normalized
factor in the crossed remainder, so its vertical derivative uses the same
stationary `y π` product as the reference compensation. -/
theorem hasDerivAt_cirConcentratingCrossRemainder {ν rate ξ y A B db : ℝ} {b : ℝ → ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hy : 0 < y) (hb : HasDerivAt b db y) :
    let θ := ν/rate
    let L := fun z => cirSeparatedCrossRemainder A B (b z)
    HasDerivAt (fun z => (ξ*Real.sqrt z)*Real.sqrt (z/θ)*gammaPDFReal ν rate z*L z)
      (ξ/Real.sqrt θ*(ν*(1-y/θ)*gammaPDFReal ν rate y*L y +
        y*gammaPDFReal ν rate y*A*((Real.sqrt (1+A*B))⁻¹-1)*db)) y := by
  intro θ L
  have hθ : 0 < θ := div_pos hν hrate
  have h := ((hasDerivAt_mul_cirGammaPDF hν hrate hy).mul (hasDerivAt_cirSeparatedCrossRemainder (A := A) (B := B) hb)).const_mul (ξ/Real.sqrt θ)
  have he : HasDerivAt (fun z => (ξ/Real.sqrt θ)*(z*gammaPDFReal ν rate z*L z))
      (ξ/Real.sqrt θ*(ν*(1-y/θ)*gammaPDFReal ν rate y*L y +
        y*gammaPDFReal ν rate y*A*((Real.sqrt (1+A*B))⁻¹-1)*db)) y := by
    convert h using 1
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  change 0 < z at hz
  rw [Real.sqrt_div hz.le]
  have hSq : Real.sqrt z*Real.sqrt z = z := by rw [← pow_two,Real.sq_sqrt hz.le]
  calc
    _ = (ξ/Real.sqrt θ)*((Real.sqrt z*Real.sqrt z)*gammaPDFReal ν rate z*L z) := by ring
    _ = _ := by rw [hSq]

private theorem ae_pos_cirGamma (ν rate : ℝ) :
    ∀ᵐ y ∂gammaMeasure ν rate, 0 < y := by
  rw [ae_iff]
  simp only [not_lt]
  change gammaMeasure ν rate (Iic 0) = 0
  rw [gammaMeasure,withDensity_apply _ measurableSet_Iic]
  have hNe : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hNe] with y hy hNe
  have hy' : y < 0 := lt_of_le_of_ne hy hNe
  simp [gammaPDF,gammaPDFReal,not_le.mpr hy']

/-- The factor stationary derivative, divided by the square root of the
horizontal diffusivity weight, has finite gamma energy. Its exact square
norm is the inverse-moment excess `1 / (ν-1)`. -/
theorem cirGammaNormalizedCurrent_integral_sq {ν rate : ℝ} (hν : 1 < ν) (hrate : 0 < rate) :
    let μ := gammaMeasure ν rate
    let m := fun y : ℝ => y/(ν/rate)
    let k := fun y => (1-m y)/Real.sqrt (m y)
    MemLp k 2 μ ∧ (∫ y, (k y)^2 ∂μ) = 1/(ν-1) := by
  intro μ m k
  have hν₀ : 0 < ν := by linarith
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hrate
  obtain ⟨hm,hM,_,hinv,hJ⟩ := cirGammaNormalizedWeight_moments hν hrate
  have hmI : Integrable m μ := MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) hm
  have hinvI : Integrable (fun y => (m y)⁻¹) μ := hinv
  have he : (fun y => ((m y)⁻¹+m y-2)) =ᵐ[μ] fun y => (k y)^2 := by
    filter_upwards [ae_pos_cirGamma ν rate] with y hy
    have hm₀ : 0 < m y := div_pos hy (div_pos hν₀ hrate)
    rw [show (k y)^2 = (1-m y)^2/m y by dsimp only [k]; rw [div_pow,Real.sq_sqrt hm₀.le]]
    field_simp
    ring
  have hK : Integrable (fun y => (k y)^2) μ := ((hinvI.add hmI).sub (integrable_const 2)).congr he
  have hmMeas : Measurable m := measurable_id.div_const (ν/rate)
  have hkMeas : Measurable k := (measurable_const.sub hmMeas).div (Real.continuous_sqrt.measurable.comp hmMeas)
  refine ⟨(memLp_two_iff_integrable_sq hkMeas.aestronglyMeasurable).mpr hK,?_⟩
  rw [← integral_congr_ae he,
    integral_sub (f := fun y => (m y)⁻¹+m y) (g := fun _ => 2) (hinvI.add hmI) (integrable_const _),
    integral_add (f := fun y => (m y)⁻¹) (g := m) hinvI hmI, integral_const,probReal_univ,smul_eq_mul,one_mul]
  change (∫ y, (m y)⁻¹ ∂μ)+(∫ y, m y ∂μ)-2 = 1/(ν-1)
  rw [show (∫ y, (m y)⁻¹ ∂μ) = ν/(ν-1) from hJ, show (∫ y, m y ∂μ) = 1 from hM]
  field_simp [show ν-1 ≠ 0 from (sub_pos.mpr hν).ne']
  ring

end DufetelleMath.MathematicalFinance
