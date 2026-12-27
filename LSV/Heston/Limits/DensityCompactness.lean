/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.PathTightness
import LSV.Heston.Estimates.DensityCompactness
import LSV.GlobalProbabilityDensityCompactness
import LSV.Classical.EventualCompactApproximation

/-! Compactness of the approximate densities along the path extraction. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.Heston
noncomputable section

open OriginalLSVCoefficientValues

private abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)
private abbrev SpaceTime := ℝ × (ℝ × ℝ)

private def pathConvolution (T : ℝ) (hT : 0 ≤ T) (χ K : ℝ × ℝ → ℝ)
    (Q : ProbabilityMeasure (Path T)) (w : SpaceTime) : ℝ :=
  ∫ u, χ (u (scalarTimeClamp T hT w.1))*K (w.2-u (scalarTimeClamp T hT w.1))
    ∂(Q : Measure (Path T))

private theorem pathConvolution_measurable (T : ℝ) (hT : 0 ≤ T) (χ K : ℝ × ℝ → ℝ)
    (hχ : Continuous χ) (hK : Continuous K) (Q : ProbabilityMeasure (Path T)) :
    Measurable (pathConvolution T hT χ K Q) := by
  let e := fun w : SpaceTime × Path T => w.2 (scalarTimeClamp T hT w.1.1)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hm : Continuous (fun w : SpaceTime × Path T => χ (e w)*K (w.1.2-e w)) :=
    (hχ.comp he).mul (hK.comp (continuous_fst.snd.sub he))
  exact hm.measurable.stronglyMeasurable.integral_prod_right'.measurable

private theorem pathConvolution_tendsto_L1 (T : ℝ) (hT : 0 ≤ T)
    (χ K : ℝ × ℝ → ℝ) (hχ : Continuous χ) (hK : Continuous K)
    (B C : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |χ z| ≤ B) (hc : ∀ z, |K z| ≤ C)
    (Q : ℕ → ProbabilityMeasure (Path T)) (L : ProbabilityMeasure (Path T))
    (hQ : Tendsto Q atTop (𝓝 L)) (κ : Measure SpaceTime) [IsFiniteMeasure κ] :
    let V := fun S => pathConvolution T hT χ K S
    (∀ S : ProbabilityMeasure (Path T), Integrable (V S) κ) ∧
      Tendsto (fun n => ∫ w, |V (Q n) w-V L w| ∂κ) atTop (𝓝 0) := by
  intro V
  let f := fun (w : SpaceTime) (u : Path T) =>
    χ (u (scalarTimeClamp T hT w.1))*K (w.2-u (scalarTimeClamp T hT w.1))
  have hf (w : SpaceTime) : Continuous (f w) := by dsimp [f]; fun_prop
  have hfB (w : SpaceTime) (u : Path T) : ‖f w u‖ ≤ B*C := by
    change |χ _ * K _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hb _) (hc _) (abs_nonneg _) hB
  have hm (S : ProbabilityMeasure (Path T)) : Measurable (V S) :=
    pathConvolution_measurable T hT χ K hχ hK S
  have hbound (S : ProbabilityMeasure (Path T)) (w : SpaceTime) : ‖V S w‖ ≤ B*C := by
    have hh := norm_integral_le_of_norm_le_const
      (μ := (S : Measure (Path T))) (f := f w) (C := B*C) (ae_of_all _ (hfB w))
    have hh' : ‖∫ u,f w u ∂(S : Measure (Path T))‖ ≤ B*C := by
      simpa [Measure.real] using hh
    exact hh'
  have htt (w : SpaceTime) : Tendsto (fun n => V (Q n) w) atTop (𝓝 (V L w)) := by
    let ψ : Path T →ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup (f w) (hf w) (B*C) (hfB w)
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ ψ
  refine ⟨fun S => (integrable_const (B*C)).mono' (hm S).aestronglyMeasurable
    (ae_of_all _ (hbound S)),?_⟩
  have hlim : ∀ w, Tendsto (fun n => |V (Q n) w-V L w|) atTop (𝓝 0) := by
    intro w
    have hh := (continuous_abs.tendsto ((V L w)-(V L w))).comp ((htt w).sub_const (V L w))
    rw [sub_self,abs_zero] at hh
    exact hh
  have hh := tendsto_integral_of_dominated_convergence (μ:=κ) (fun _ => 2*(B*C))
    (F := fun n w => |V (Q n) w-V L w|) (f := fun _ => 0)
    (fun n => (continuous_abs.measurable.comp ((hm (Q n)).sub (hm L))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun w => by
      change ‖|V (Q n) w-V L w|‖ ≤ _
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h := abs_sub (V (Q n) w) (V L w)
      have hn := hbound (Q n) w
      have hl := hbound L w
      rw [Real.norm_eq_abs] at hn hl
      linarith)) (ae_of_all _ hlim)
  simpa only [integral_zero] using hh

private theorem pathConvolution_eq_density
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : G0Approximation A P μ n) (χ : ℝ × ℝ → ℝ) (hχ : Continuous χ) (m : ℕ) :
    ∀ᵐ t ∂compactTimeMeasure A.T, ∀ z : ℝ × ℝ,
      pathConvolution A.T A.T_pos.le χ (lsvKernel m) (approximationPathLaw G) (t,z) =
        spatialMollification m (fun w => χ w.2*G.curve.density w) (t,z) := by
  filter_upwards [G.curve.density_slices,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=A.T))]
    with t ht htT
  intro z
  let U := fun y => χ y*lsvKernel m (z-y)
  have hU : StronglyMeasurable U :=
    (hχ.mul ((lsvKernel_smooth m).continuous.comp (continuous_const.sub continuous_id))).stronglyMeasurable
  have hMarg := G.sde.covarianceLaw.marginals ⟨t,htT⟩
  change planarPathMarginal A.T A.T_pos.le (approximationPathLaw G) t = G.curve.law t at hMarg
  have he := planarPathMarginal_integral A.T A.T_pos.le (approximationPathLaw G) t U hU
  rw [hMarg,ht] at he
  have hp : AEMeasurable (fun y : ℝ × ℝ => G.curve.density (t,y)) volume :=
    (G.curve.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [integral_withDensity_ofReal volume _ hp (ae_of_all _ (fun y => G.curve.nonnegative (t,y)))] at he
  rw [show pathConvolution A.T A.T_pos.le χ (lsvKernel m) (approximationPathLaw G) (t,z) =
    ∫ u,U (u (scalarTimeClamp A.T A.T_pos.le t)) ∂(approximationPathLaw G : Measure (Path A.T)) from rfl,←he]
  change _ = lsvMollify m (fun y => χ y*G.curve.density (t,y)) z
  rw [lsvMollify_eq_right,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change G.curve.density (t,y)*(χ y*lsvKernel m (z-y)) =
      (χ y*G.curve.density (t,y))*lsvKernel m (z-y)
    ring)

private theorem approximation_local_totallyBounded
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ)))
    (σ : ℕ → ℕ) (Q : ProbabilityMeasure (Path A.T))
    (hq : Tendsto (fun n => approximationPathLaw (g0_approximation_family A P μ hpos hprice (σ n)))
      atTop (𝓝 Q)) (δ : ℝ) (hδ : 0 < δ) (hδT : δ < A.T) (R : ℝ) :
    let G := g0_approximation_family A P μ hpos hprice
    let a := Icc δ A.T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R
    let κ := ((compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))).restrict a
    TotallyBounded (range (fun n =>
      (show Integrable (G (σ n)).curve.density κ from
        ((G (σ n)).curve.integrable).restrict).toL1 (G (σ n)).curve.density)) := by
  intro G a κ
  let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  let τ := (volume.restrict (Icc δ A.T)).prod (volume : Measure (ℝ × ℝ))
  let f := fun n => (G (σ n)).curve.density
  have hf (n : ℕ) : Integrable (f n) κ := ((G (σ n)).curve.integrable).restrict
  let u := fun n => (hf n).toL1 (f n)
  change TotallyBounded (range u)
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ = (volume.restrict (Icc δ A.T)).prod
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 R)) := by
    dsimp only [κ,a,compactTimeMeasure]
    rw [← Measure.prod_restrict,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsub]
  have hκle : κ ≤ τ := by rw [hκ]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
  let : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top.ne
  let : IsFiniteMeasure κ := by rw [hκ]; infer_instance
  have ha : MeasurableSet a := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  obtain ⟨χ,hχb,hχone⟩ := exists_smooth_cutoff_for_compact
    (Metric.closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall (0 : ℝ × ℝ) R)
  obtain ⟨B,hB,herr⟩ := uniform_local_mollification_error A P μ hpos hprice hpositive hinverse
    δ hδ hδT χ χ.property.1 χ.property.2
  apply totallyBounded_of_eventual_compact_approximations u
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (B/ε)
  have hmε : B/((m:ℝ)+1) ≤ ε := by
    apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).mpr
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith
  let Qn := fun n => approximationPathLaw (G (σ n))
  let V := fun S => pathConvolution A.T A.T_pos.le χ (lsvKernel m) S
  obtain ⟨C,hC,hCb,_,_⟩ := smooth_compact_spatial_bounded_lipschitz (lsvKernel m)
    (lsvKernel_smooth m) (lsvKernel_compact m)
  have hχabs (z : ℝ × ℝ) : |χ z| ≤ 1 := by rw [abs_of_nonneg (hχb z).1]; exact (hχb z).2
  obtain ⟨hi,hconv⟩ := pathConvolution_tendsto_L1 A.T A.T_pos.le χ (lsvKernel m)
    χ.property.1.continuous (lsvKernel_smooth m).continuous 1 C zero_le_one hχabs hCb Qn Q hq κ
  let v := fun n => (hi (Qn n)).toL1 (V (Qn n))
  let vL := (hi Q).toL1 (V Q)
  have hv : Tendsto v atTop (𝓝 vL) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hdist (n : ℕ) : dist (v n) vL = ∫ w, |V (Qn n) w-V Q w| ∂κ :=
      actual_toL1_distance κ _ _ (hi (Qn n)) (hi Q)
    simpa only [hdist] using hconv
  refine ⟨insert vL (range v),hv.isCompact_insert_range,0,?_⟩
  intro n _
  refine ⟨v n,Or.inr (mem_range_self n),?_⟩
  rw [actual_toL1_distance]
  let q := fun w => χ w.2*f n w
  have hdom : κ ≤ Ω := Measure.restrict_le_self
  have hqeq : V (Qn n) =ᵐ[κ] spatialMollification m q := by
    have he := pathConvolution_eq_density (G (σ n)) χ χ.property.1.continuous m
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae he).filter_mono (ae_mono hdom)]
      with w hw
    exact hw w.2
  have hfeq : f n =ᵐ[κ] q := by
    filter_upwards [ae_restrict_mem (μ:=Ω) ha] with w hw
    have h1 := (hχone w.2 hw.2).eq_of_nhds
    change f n w=χ w.2*f n w
    rw [h1,one_mul]
  have he : (∫ w, |f n w-V (Qn n) w| ∂κ) = ∫ w, |spatialMollification m q w-q w| ∂κ := by
    apply integral_congr_ae
    filter_upwards [hqeq,hfeq] with w hw hw'
    change |f n w-V (Qn n) w| = |spatialMollification m q w-q w|
    rw [hw,hw',abs_sub_comm]
  rw [he]
  have hqi := (herr (σ n)).1
  have hmo := spatialMollification_integrable (volume.restrict (Icc δ A.T)) m q
    ((χ.property.1.continuous.measurable.comp measurable_snd).mul (G (σ n)).curve.measurable) hqi
  have hai : Integrable (fun w => |spatialMollification m q w-q w|) τ := (hmo.sub hqi).abs
  exact (integral_mono_measure hκle (ae_of_all _ (fun _ => abs_nonneg _)) hai).trans
    (((herr (σ n)).2 m).trans hmε)

private theorem approximation_space_time_tails
    {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (G : ∀ n : ℕ, G0Approximation A P μ n)
    (ht : IsTightMeasureSet (range (fun n => (approximationPathLaw (G n) : Measure (Path A.T)))))
    (ε : ℝ) (hε : 0 < ε) :
    let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
    ∃ δ R : ℝ, 0 < δ ∧ δ < A.T ∧ 0 < R ∧ ∀ n : ℕ,
      (∫ w in (Icc δ A.T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R)ᶜ, |(G n).curve.density w| ∂Ω) ≤ ε := by
  intro Ω
  let δ := min (A.T/2) (ε/2)
  let α := ε/(2*A.T)
  have hδ : 0 < δ := lt_min (div_pos A.T_pos (by norm_num)) (div_pos hε (by norm_num))
  have hδT : δ < A.T := (min_le_left _ _).trans_lt (by linarith [A.T_pos])
  have hδε : δ ≤ ε/2 := min_le_right _ _
  have hα : 0 < α := div_pos hε (mul_pos (by norm_num) A.T_pos)
  obtain ⟨K,hK,htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal α) (ENNReal.ofReal_pos.mpr hα)
  obtain ⟨R,hR,hKb⟩ := hK.isBounded.exists_pos_norm_lt
  let b := Metric.closedBall (0 : ℝ × ℝ) R
  let B := Icc δ A.T ×ˢ b
  let τ := (volume : Measure ℝ).restrict (Icc δ A.T)
  have hb : MeasurableSet b := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := measurableSet_Icc.prod hb
  have hsub : Icc δ A.T ⊆ Icc 0 A.T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : Ω.restrict B = τ.prod ((volume : Measure (ℝ × ℝ)).restrict b) := by
    dsimp only [Ω,B,τ,compactTimeMeasure]
    rw [← Measure.prod_restrict,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsub]
  refine ⟨δ,R,hδ,hδT,hR,?_⟩
  intro n
  let c := (G n).curve
  let p := c.density
  let Q := approximationPathLaw (G n)
  have hip : Integrable p Ω := c.integrable
  have hp0 (w : SpaceTime) : 0 ≤ p w := c.nonnegative w
  have hQ (t : Icc (0 : ℝ) A.T) : (c.law t : Measure (ℝ × ℝ)) bᶜ ≤ ENNReal.ofReal α := by
    have hc := (G n).sde.covarianceLaw.marginals t
    change planarPathMarginal A.T A.T_pos.le Q t = c.law t at hc
    rw [← hc,planarPathMarginal_of_mem]
    change ((Q : Measure (Path A.T)).map (fun u => u t)) bᶜ ≤ _
    rw [Measure.map_apply (ContinuousMap.measurable_eval t) hb.compl]
    apply (measure_mono (show (fun u : Path A.T => u t) ⁻¹' bᶜ ⊆ Kᶜ from ?_)).trans
      (htail _ (mem_range_self n))
    intro u hu hKu
    apply hu
    change dist (u t) 0 ≤ R
    rw [dist_zero_right]
    exact ((u.norm_coe_le_norm t).trans_lt (hKb u hKu)).le
  have hi : ∀ᵐ t ∂τ, Integrable (fun z => p (t,z)) volume :=
    hip.prod_right_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hs : ∀ᵐ t ∂τ, (∫ z in b,p (t,z)) ≥ 1-α := by
    filter_upwards [hi,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=δ) (b:=A.T)),
      c.density_slices.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      c.unit_slices.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
      with t hit htt hden hmass
    have hvol := hQ ⟨t,hsub htt⟩
    change (c.law t : Measure (ℝ × ℝ)) bᶜ ≤ ENNReal.ofReal α at hvol
    rw [hden,withDensity_apply _ hb.compl] at hvol
    rw [← ofReal_integral_eq_lintegral_ofReal hit.restrict
      (ae_of_all _ (fun z => hp0 (t,z)))] at hvol
    have hbc : (∫ z in bᶜ,p (t,z)) ≤ α :=
      (ENNReal.ofReal_le_ofReal_iff hα.le).1 hvol
    have he := integral_add_compl hb hit
    change (∫ z,p (t,z)) = 1 at hmass
    rw [hmass] at he
    linarith
  have hcentral : (A.T-δ)*(1-α) ≤ ∫ w in B,p w ∂Ω := by
    have hi' : Integrable p (τ.prod ((volume : Measure (ℝ × ℝ)).restrict b)) := hκ ▸ hip.restrict
    rw [hκ, integral_prod _ hi']
    have hmass : (∫ _ : ℝ,1-α ∂τ) = (A.T-δ)*(1-α) := by
      simp [τ,integral_const,measureReal_def,Real.volume_Icc,hδT.le]
    rw [← hmass]
    exact integral_mono_ae (integrable_const _) hi'.integral_prod_left hs
  have hmass : (∫ w,p w ∂Ω) = A.T := by
    rw [integral_prod _ hip]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂compactTimeMeasure A.T := integral_congr_ae c.unit_slices
      _ = _ := by simp [compactTimeMeasure,integral_const,measureReal_def,Real.volume_Icc,A.T_pos.le]
  have hparts := integral_add_compl hB hip
  have he : (∫ w in Bᶜ, |p w| ∂Ω) = ∫ w in Bᶜ,p w ∂Ω :=
    integral_congr_ae (ae_of_all _ (fun w => abs_of_nonneg (hp0 w)))
  change (∫ w in Bᶜ,|p w| ∂Ω) ≤ ε
  rw [he]
  have hαT : A.T*α=ε/2 := by dsimp [α]; field_simp [A.T_pos.ne']
  nlinarith only [hparts,hmass,hcentral,hαT,hδε,mul_nonneg hδ.le hα.le]

/-- One refinement of the path subsequence gives a common nonnegative
density limit, with strong and almost-everywhere space-time convergence. -/
theorem local_density_compactness
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ)))
    (hpositive : ∀ m : ℕ, 0 < m →
      Integrable (fun z : ℝ × ℝ => z.2 ^ m) (μ : Measure (ℝ × ℝ)))
    (hinverse : ∀ p : ℝ, 0 < p → p < P.nu →
      Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Ω := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
    ∃ (L : ProbabilityMeasure (Path A.T)) (σ : ℕ → ℕ) (p : SpaceTime → ℝ),
      StrictMono σ ∧
      Tendsto (fun n => approximationPathLaw (G (σ n))) atTop (𝓝 L) ∧
      L.map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = logInitialLaw μ ∧
      Measurable p ∧ (∀ w, 0 ≤ p w) ∧ Integrable p Ω ∧
      (∀ᵐ t ∂compactTimeMeasure A.T, (∫ z, p (t,z)) = 1) ∧
      Tendsto (fun n => ∫ w, |(G (σ n)).curve.density w-p w| ∂Ω) atTop (𝓝 0) ∧
      (∀ᵐ w ∂Ω, Tendsto (fun n => (G (σ n)).curve.density w) atTop (𝓝 (p w))) := by
  intro G Ω
  obtain ⟨ht,L,σ,hσ,hlim,hinit⟩ :=
    approximation_path_tightness A P μ hpos hprice hpositive hinverse
  let I := {v : ℝ × ℝ // 0 < v.1 ∧ v.1 < A.T ∧ 0 < v.2}
  let a := fun i : I => Icc i.1.1 A.T ×ˢ Metric.closedBall (0 : ℝ × ℝ) i.1.2
  have ha (i : I) : MeasurableSet (a i) :=
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  let f := fun n => (G (σ n)).curve.density
  have hfi (n : ℕ) : Integrable (f n) Ω := (G (σ n)).curve.integrable
  have hf0 : ∀ n, ∀ᵐ w ∂Ω, 0 ≤ f n w :=
    fun n => ae_of_all _ (G (σ n)).curve.nonnegative
  have hmass (n : ℕ) : ∀ᵐ t ∂compactTimeMeasure A.T, (∫ z, f n (t,z)) = 1 :=
    (G (σ n)).curve.unit_slices
  have hloc (i : I) : TotallyBounded (range (fun n => ((hfi n).restrict (s := a i)).toL1 (f n))) :=
    approximation_local_totallyBounded A P μ hpos hprice hpositive hinverse σ L hlim
      i.1.1 i.2.1 i.2.2.1 i.1.2
  have htight : ∀ ε : ℝ, 0 < ε → ∃ i : I, ∀ n,
      (∫ w in (a i)ᶜ, |f n w| ∂Ω) ≤ ε := by
    intro ε hε
    obtain ⟨δ,R,hδ,hδT,hR,hb⟩ := approximation_space_time_tails G ht ε hε
    exact ⟨⟨(δ,R),hδ,hδT,hR⟩,fun n => hb (σ n)⟩
  obtain ⟨k,hk,p,hm,h0,hi,hu,hconv,hae⟩ :=
    global_probability_density_subsequence (compactTimeMeasure A.T)
      (volume : Measure (ℝ × ℝ)) f hfi hf0 hmass a ha hloc htight
  exact ⟨L,σ ∘ k,p,hσ.comp hk,hlim.comp hk.tendsto_atTop,hinit,hm,h0,hi,hu,hconv,hae⟩

end
end LSV.Heston
