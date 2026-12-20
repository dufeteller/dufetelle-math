import DufetelleMath.MathematicalFinance.CIRHeavyVerticalScore

/-! The additional heavy factor score in the moving conjugated vertical form. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The extra heavy score costs the same fraction of vertical energy after
conjugation. Its additional tilt cost is of order zero in the fixed pivot. -/
theorem cirMovingHeavyVerticalScore_energy_bound {ν rate : ℝ}
    (hν : 1 < ν) (j ξ α : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    {ε : ℝ} (hε : 0 < ε) (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j true)) :
    let μ := cirEnergyMeasure ν rate j true
    let S := cirClosedEnergyGraph_component ν rate μ 0 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let T (z : ℝ × ℝ) := (1+z.2)⁻¹*Real.sqrt z.2*S z
    let f (z : ℝ × ℝ) := (ξ^2/2*(Y z-(α/2)*Real.sqrt z.2*S z))*T z
    |∫ z, f z ∂μ| ≤ ε*‖Y‖^2+(ξ^4/(64*ε)+ξ^2*|α|/4)*‖S‖^2 := by
  intro μ S Y T f
  let g (z : ℝ × ℝ) := (ξ^2/2*Y z)*T z
  let p (z : ℝ × ℝ) := ξ^2*α/4*(z.2/(1+z.2))*(S z)^2
  have hpos : ∀ᵐ z ∂μ, 0 < z.2 := cirEnergyMeasure_ae_factor_pos (rate := rate) hν j true
  have hS : Integrable (fun z => (S z)^2) μ := (Lp.memLp S).integrable_sq
  have hpMeas : AEStronglyMeasurable p μ :=
    ((by fun_prop : Measurable (fun z : ℝ × ℝ => ξ^2*α/4*(z.2/(1+z.2)))).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable S).pow 2)
  have hpb : ∀ᵐ z ∂μ, ‖p z‖ ≤ (ξ^2*|α|/4)*(S z)^2 := by
    filter_upwards [hpos] with z hz
    have hl : 0 ≤ z.2/(1+z.2) := by positivity
    have hu : z.2/(1+z.2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp : |ξ^2*α/4| = ξ^2*|α|/4 := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg ξ),abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    change ‖ξ^2*α/4*(z.2/(1+z.2))*(S z)^2‖ ≤ _
    calc
      _ = |ξ^2*α/4| * |z.2/(1+z.2)| * |(S z)^2| := by simp only [Real.norm_eq_abs,abs_mul]
      _ = (ξ^2*|α|/4)*(z.2/(1+z.2))*(S z)^2 := by rw [hp,abs_of_nonneg hl,abs_of_nonneg (sq_nonneg (S z))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hu) (sq_nonneg _)
  have hpi : Integrable p μ := (hS.const_mul _).mono' hpMeas hpb
  have he : f =ᵐ[μ] g-p := by
    filter_upwards [hpos] with z hz
    change ξ^2/2*(Y z-(α/2)*Real.sqrt z.2*S z)*T z =
      ξ^2/2*Y z*T z-ξ^2*α/4*(z.2/(1+z.2))*(S z)^2
    dsimp only [T]
    have hs : Real.sqrt z.2*Real.sqrt z.2 = z.2 := (sq (Real.sqrt z.2)).symm.trans (Real.sq_sqrt hz.le)
    calc
      _ = ξ^2/2*Y z*((1+z.2)⁻¹*Real.sqrt z.2*S z)-
          ξ^2*α/4*((1+z.2)⁻¹*(Real.sqrt z.2*Real.sqrt z.2))*(S z)^2 := by ring
      _ = _ := by rw [hs]; simp only [div_eq_mul_inv]; ring
  have hgb : |∫ z, g z ∂μ| ≤ ε*‖Y‖^2+(ξ^4/(64*ε))*‖S‖^2 :=
    cirHeavyVerticalScore_energy_bound hν j ξ hε u
  have hsq : (∫ z, (S z)^2 ∂μ) = ‖S‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])
  have hpB : |∫ z, p z ∂μ| ≤ ξ^2*|α|/4*‖S‖^2 := by
    rw [← Real.norm_eq_abs,← hsq,← integral_const_mul]
    exact (norm_integral_le_integral_norm p).trans (integral_mono_ae hpi.norm (hS.const_mul _) hpb)
  let b (z : ℝ × ℝ) := (ξ^2/2)*(Real.sqrt z.2/(1+z.2))
  have hb : AEStronglyMeasurable b μ := (by unfold b; fun_prop : Measurable b).aestronglyMeasurable
  have hB : ∀ᵐ z ∂μ, |b z| ≤ ξ^2/4 := by
    filter_upwards [hpos] with z hz
    have hb' := cirHeavyVerticalScore_factor_bound hz.le
    change |ξ^2/2*(Real.sqrt z.2/(1+z.2))| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) hb'.1)]
    exact (mul_le_mul_of_nonneg_left hb'.2 (by positivity)).trans_eq (by ring)
  have hgi : Integrable g μ := (((Lp.memLp Y).integrable_mul (Lp.memLp S)).bdd_mul hb hB).congr
    (ae_of_all _ fun z => by dsimp only [g,T,b,Pi.mul_apply]; rw [div_eq_mul_inv]; ring)
  have hei : (∫ z, f z ∂μ) = (∫ z, g z ∂μ)-(∫ z, p z ∂μ) :=
    (integral_congr_ae he).trans (integral_sub hgi hpi)
  rw [hei]
  exact ((abs_sub _ _).trans (add_le_add hgb hpB)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
