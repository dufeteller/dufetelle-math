import DufetelleMath.MathematicalFinance.TangentEnergyEstimate
import Foundations.Analysis.IntegratedDissipativeEnergy

open MeasureTheory Set LSV intervalIntegral
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private theorem continuousOn_tangent_rectangle_integral {l r : ℝ} (hlr : l ≤ r)
    (H : ℝ × (ℝ × ℝ) → ℝ)
    (cH : ContinuousOn H (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1))) :
    ContinuousOn (fun t => ∫ z, H (t,z) ∂rectangleMeasure 1 1) (Icc l r) := by
  let clip (a b s : ℝ) := max a (min s b)
  have cm {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clip a b s ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have ce {a b s : ℝ} (hs : s ∈ Icc a b) : clip a b s = s := by
    simp [clip, min_eq_left hs.2, max_eq_right hs.1]
  have cc (a b : ℝ) : Continuous (clip a b) :=
    continuous_const.max (continuous_id.min continuous_const)
  have cZ : Continuous (fun v : ℝ × (ℝ × ℝ) =>
      (clip l r v.1, clip 0 1 v.2.1, clip 0 1 v.2.2)) :=
    ((cc l r).comp continuous_fst).prodMk
      (((cc 0 1).comp (continuous_fst.comp continuous_snd)).prodMk
        ((cc 0 1).comp (continuous_snd.comp continuous_snd)))
  have cH' := cH.comp_continuous cZ (fun v =>
    ⟨cm hlr v.1, cm zero_le_one v.2.1, cm zero_le_one v.2.2⟩)
  have ci := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun t (z : ℝ × ℝ) => H (clip l r t, clip 0 1 z.1, clip 0 1 z.2))
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) cH' (isCompact_Icc.prod isCompact_Icc)
  rw [show rectangleMeasure 1 1 = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) by
    rw [rectangleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]]
  refine ci.continuousOn.congr ?_
  intro t ht
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  rw [ce ht, ce hz.1, ce hz.2]

private theorem tangent_spatial_norm_sq_le_weighted_energy (v w : ℝ × ℝ → ℝ)
    (cv : Continuous v) (cw : Continuous w) {P : ℝ}
    (hw : ∀ᵐ z ∂rectangleMeasure 1 1, 1 ≤ P * w z) :
    (lpNorm v 2 (rectangleMeasure 1 1))^2 ≤
      P * ∫ z, w z * (v z)^2 ∂rectangleMeasure 1 1 := by
  rw [lpNorm_two_sq_eq v (rectangle_continuous_memLp_two 1 1 v cv),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono_ae
    (continuous_rect_integrable 1 1 (fun x y => (v (x,y))^2) (cv.fun_pow 2))
    ((continuous_rect_integrable 1 1 (fun x y => w (x,y) * (v (x,y))^2)
      (cw.fun_mul (cv.fun_pow 2))).const_mul P) ?_
  filter_upwards [hw] with z hz
  calc
    v z ^ 2 = 1 * v z ^ 2 := (one_mul _).symm
    _ ≤ (P * w z) * v z ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    _ = P * (w z * v z ^ 2) := mul_assoc _ _ _

set_option maxHeartbeats 1000000 in
/-- The smooth tangent equation controls the weighted energy and the
time integral of the physical gradient from the actual initial trace. -/
theorem tangent_integrated_energy_on_cylinder (d : ℝ → TorusLSVData)
    (u g du dg : ℝ × (ℝ × ℝ) → ℝ) (l r : ℝ) (hlr : l ≤ r)
    (hx : ∀ t ∈ Ioo l r, (d t).Lx = 1) (hy : ∀ t ∈ Ioo l r, (d t).Ly = 1)
    (cu : ContinuousOn u (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cg : ContinuousOn g (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdu : ContinuousOn du (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cdg : ContinuousOn dg (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hu : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => u (v,z)) (du (s,z)) s)
    (hg : ∀ s ∈ Icc l r, ∀ z ∈ Icc 0 1 ×ˢ Icc 0 1,
      HasDerivAt (fun v => g (v,z)) (dg (s,z)) s)
    (hgt : ∀ t ∈ Ioo l r, (fun z => g (t,z)) = tangentInverseFibreDensity (d t))
    (su : ∀ t ∈ Ioo l r, ContDiff ℝ ∞ (fun z => u (t,z)))
    (pu : ∀ t ∈ Ioo l r, PeriodicXY (fun z => u (t,z)) 1 1)
    (hu₀ : ∀ t ∈ Ioo l r, marginal 1 (fun z => u (t,z)) = 0)
    (ρmax a₀ m₀ η₀ P M W H : ℝ) (hρmax : ρmax < 1)
    (hρ : ∀ t ∈ Ioo l r, ∀ z, |(d t).rho z| ≤ ρmax)
    (ha₀ : 0 < a₀) (hm₀ : 0 < m₀) (hη₀ : 0 < η₀) (hP : 0 < P) (hW₀ : 0 ≤ W)
    (ha : ∀ t ∈ Ioo l r, ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ (d t).a x)
    (hη : ∀ t ∈ Ioo l r, ∀ y ∈ Icc (0 : ℝ) 1, η₀ ≤ (d t).eta y)
    (hm : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, m₀ ≤ (d t).w z)
    (hπ : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (d t).p z / (d t).q z.1 ≤ P)
    (hM : ∀ t ∈ Ioo l r, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |partialY (tangentMixedMultiplier (d t)) z| ≤ M)
    (hcoeff : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => tangentCurrentCoefficientVector (d w.1) w.2)
      (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hW : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity (d t) z| ≤ W)
    (hWx : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1,
      |partialX (tangentInverseFibreDensity (d t)) z| ≤ W)
    (hWy : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1,
      |partialY (tangentInverseFibreDensity (d t)) z| ≤ W)
    (hH : ∀ t ∈ Ioo l r, ∀ᵐ z ∂rectangleMeasure 1 1, |dg (t,z)| ≤ H)
    (f : ℝ → periodicSobolevHminusOne 1 1)
    (hsource : ∀ t ∈ Ioo l r,
      HasTangentSpatialResidual (d t) (fun z => u (t,z)) (fun z => du (t,z)) (f t))
    (cx : ContinuousOn (fun v : ℝ × (ℝ × ℝ) => partialX (fun z => u (v.1,z)) v.2)
      (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cy : ContinuousOn (fun v : ℝ × (ℝ × ℝ) => partialY (fun z => u (v.1,z)) v.2)
      (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (cf : ContinuousOn f (Icc l r)) :
    let ν := rectangleMeasure 1 1
    let E (s : ℝ) := ∫ z, g (s,z) * (u (s,z))^2 ∂ν
    let D (s : ℝ) := ∫ z, (partialX (fun w => u (s,w)) z)^2 + (partialY (fun w => u (s,w)) z)^2 ∂ν
    ∃ γ K : ℝ, 0 < γ ∧ 0 ≤ K ∧ ∀ t ∈ Icc l r,
      E t + γ * (∫ s in l..t, D s) ≤
        Real.exp (K * P * (t - l)) * (E l + K * ∫ s in l..t, ‖f s‖^2) := by
  intro ν E D
  obtain ⟨γ,K,hγ,hK,he⟩ := tangent_energy_on_cylinder d u g du dg l r hx hy cu cg cdu cdg hu hg
    hgt su pu hu₀ ρmax a₀ m₀ η₀ P M W H hρmax hρ ha₀ hm₀ hη₀ hP hW₀ ha hη hm hπ hM
    hcoeff hW hWx hWy hH f hsource
  have cf₂ : ContinuousOn (fun s => ‖f s‖ ^ 2) (Icc l r) :=
    (ContinuousOn.norm (f := f) cf).fun_pow 2
  refine ⟨γ,K,hγ,hK, Analysis.dissipative_energy_le hlr E D (fun s => ‖f s‖^2)
    (mul_nonneg hK hP.le) hγ.le hK ?_ ?_ cf₂ ?_ (fun _ _ => sq_nonneg _) ?_⟩
  · exact continuousOn_tangent_rectangle_integral hlr _ (cg.fun_mul (cu.fun_pow 2))
  · exact continuousOn_tangent_rectangle_integral hlr _ ((cx.fun_pow 2).fun_add (cy.fun_pow 2))
  · intro s _
    exact MeasureTheory.integral_nonneg (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro t ht
  let v : ℝ × ℝ → ℝ := fun z => u (t,z)
  have sv : ContDiff ℝ ∞ v := su t ht
  have hgt' : (fun z => g (t,z)) = tangentInverseFibreDensity (d t) := hgt t ht
  have cw : Continuous (fun z => g (t,z)) := by
    rw [hgt']
    exact (((d t).smooth_q.comp contDiff_fst).div (d t).sp (fun z => ((d t).pp z).ne')).continuous
  have hh : ∀ᵐ z ∂ν, 1 ≤ P * g (t,z) := by
    filter_upwards [rectangleMeasure_ae_mem 1 1] with z hz
    have hpos : 0 < (d t).p z / (d t).q z.1 :=
      div_pos ((d t).pp z) ((d t).q_pos z.1)
    rw [congrFun hgt' z]
    change 1 ≤ P * ((d t).q z.1 / (d t).p z)
    calc
      1 = ((d t).p z / (d t).q z.1) * ((d t).p z / (d t).q z.1)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ P * ((d t).p z / (d t).q z.1)⁻¹ :=
        mul_le_mul_of_nonneg_right (hπ t ht z hz) (inv_nonneg.mpr hpos.le)
      _ = P * ((d t).q z.1 / (d t).p z) := by rw [inv_div]
  have hU := tangent_spatial_norm_sq_le_weighted_energy v (fun z => g (t,z)) sv.continuous cw hh
  have ix : Integrable (fun z => (partialX v z)^2) ν :=
    continuous_rect_integrable 1 1 (fun x y => (partialX v (x,y))^2)
      ((smooth_partialX v sv).continuous.fun_pow 2)
  have iy : Integrable (fun z => (partialY v z)^2) ν :=
    continuous_rect_integrable 1 1 (fun x y => (partialY v (x,y))^2)
      ((smooth_partialY v sv).continuous.fun_pow 2)
  have hD : D t = (lpNorm (partialX v) 2 ν)^2 + (lpNorm (partialY v) 2 ν)^2 := by
    dsimp only [D]
    rw [MeasureTheory.integral_add ix iy,
      lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ (smooth_partialX v sv).continuous),
      lpNorm_two_sq_eq _ (rectangle_continuous_memLp_two 1 1 _ (smooth_partialY v sv).continuous)]
  obtain ⟨e,he,hb⟩ := he t ht
  refine ⟨e,he,?_⟩
  rw [hD, mul_assoc K P, ← mul_add]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hU le_rfl) hK)

end DufetelleMath.MathematicalFinance
