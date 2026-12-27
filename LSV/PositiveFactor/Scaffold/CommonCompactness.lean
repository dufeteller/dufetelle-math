/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Limits.DensityCompactness

/-! general local compactness and tails from a common path family.
Adapted from the existing Heston private proofs without changing them. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
private abbrev DPath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)
private abbrev DSpaceTime := ℝ × (ℝ × ℝ)

private def pathConvolution (T : ℝ) (hT : 0 ≤ T) (χ K : ℝ × ℝ → ℝ)
    (Q : ProbabilityMeasure (DPath T)) (w : DSpaceTime) : ℝ :=
  ∫ u, χ (u (scalarTimeClamp T hT w.1))*K (w.2-u (scalarTimeClamp T hT w.1))
    ∂(Q : Measure (DPath T))

private theorem pathConvolution_measurable (T : ℝ) (hT : 0 ≤ T) (χ K : ℝ × ℝ → ℝ)
    (hχ : Continuous χ) (hK : Continuous K) (Q : ProbabilityMeasure (DPath T)) :
    Measurable (pathConvolution T hT χ K Q) := by
  let e := fun w : DSpaceTime × DPath T => w.2 (scalarTimeClamp T hT w.1.1)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hm : Continuous (fun w : DSpaceTime × DPath T => χ (e w)*K (w.1.2-e w)) :=
    (hχ.comp he).mul (hK.comp (continuous_fst.snd.sub he))
  exact hm.measurable.stronglyMeasurable.integral_prod_right'.measurable

private theorem pathConvolution_tendsto_L1 (T : ℝ) (hT : 0 ≤ T)
    (χ K : ℝ × ℝ → ℝ) (hχ : Continuous χ) (hK : Continuous K)
    (B C : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |χ z| ≤ B) (hc : ∀ z, |K z| ≤ C)
    (Q : ℕ → ProbabilityMeasure (DPath T)) (L : ProbabilityMeasure (DPath T))
    (hQ : Tendsto Q atTop (𝓝 L)) (κ : Measure DSpaceTime) [IsFiniteMeasure κ] :
    let V := fun S => pathConvolution T hT χ K S
    (∀ S : ProbabilityMeasure (DPath T), Integrable (V S) κ) ∧
      Tendsto (fun n => ∫ w, |V (Q n) w-V L w| ∂κ) atTop (𝓝 0) := by
  intro V
  let f := fun (w : DSpaceTime) (u : DPath T) =>
    χ (u (scalarTimeClamp T hT w.1))*K (w.2-u (scalarTimeClamp T hT w.1))
  have hf (w : DSpaceTime) : Continuous (f w) := by dsimp [f]; fun_prop
  have hfB (w : DSpaceTime) (u : DPath T) : ‖f w u‖ ≤ B*C := by
    change |χ _ * K _| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hb _) (hc _) (abs_nonneg _) hB
  have hm (S : ProbabilityMeasure (DPath T)) : Measurable (V S) :=
    pathConvolution_measurable T hT χ K hχ hK S
  have hbound (S : ProbabilityMeasure (DPath T)) (w : DSpaceTime) : ‖V S w‖ ≤ B*C := by
    have hh := norm_integral_le_of_norm_le_const
      (μ := (S : Measure (DPath T))) (f := f w) (C := B*C) (ae_of_all _ (hfB w))
    have hh' : ‖∫ u,f w u ∂(S : Measure (DPath T))‖ ≤ B*C := by
      simpa [Measure.real] using hh
    exact hh'
  have htt (w : DSpaceTime) : Tendsto (fun n => V (Q n) w) atTop (𝓝 (V L w)) := by
    let ψ : DPath T →ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup (f w) (hf w) (B*C) (hfB w)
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
    (T : ℝ) (hT : 0 ≤ T) (Q : ProbabilityMeasure (DPath T))
    (p : DSpaceTime → ℝ) (hpm : Measurable p) (hp0 : ∀ w, 0 ≤ p w)
    (hden : ∀ᵐ t ∂compactTimeMeasure T,
      (planarPathMarginal T hT Q t : Measure (ℝ × ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (p (t,z))))
    (χ : ℝ × ℝ → ℝ) (hχ : Continuous χ) (m : ℕ) :
    ∀ᵐ t ∂compactTimeMeasure T, ∀ z : ℝ × ℝ,
      pathConvolution T hT χ (lsvKernel m) Q (t,z) =
        spatialMollification m (fun w => χ w.2*p w) (t,z) := by
  filter_upwards [hden] with t ht
  intro z
  let U := fun y => χ y*lsvKernel m (z-y)
  have hU : StronglyMeasurable U :=
    (hχ.mul ((lsvKernel_smooth m).continuous.comp (continuous_const.sub continuous_id))).stronglyMeasurable
  have he := planarPathMarginal_integral T hT Q t U hU
  rw [ht] at he
  have hp : AEMeasurable (fun y : ℝ × ℝ => p (t,y)) volume :=
    (hpm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [integral_withDensity_ofReal volume _ hp (ae_of_all _ (fun y => hp0 (t,y)))] at he
  rw [show pathConvolution T hT χ (lsvKernel m) Q (t,z) =
    ∫ u,U (u (scalarTimeClamp T hT t)) ∂(Q : Measure (DPath T)) from rfl,←he]
  change _ = lsvMollify m (fun y => χ y*p (t,y)) z
  rw [lsvMollify_eq_right,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change p (t,y)*(χ y*lsvKernel m (z-y)) =
      (χ y*p (t,y))*lsvKernel m (z-y)
    ring)

/-- Uniform local mollification modulus, to be derived from C on the actual
selected G0 family. The constant may depend on the cutoff and positive time. -/
def PositiveLocalMollificationBudget (T : ℝ) (p : ℕ → DSpaceTime → ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < T → ∀ (χ : ℝ × ℝ → ℝ),
    ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let q := fun w => χ w.2*p n w
      let κ := (volume.restrict (Icc δ T)).prod (volume : Measure (ℝ × ℝ))
      Integrable q κ ∧ ∀ m : ℕ,
        (∫ w, |spatialMollification m q w-q w| ∂κ) ≤ B/((m:ℝ)+1)

/-- Local L1 compactness along an already narrowly convergent path sequence.
No CIR assumption occurs. The mollification budget is an intermediate obligation. -/
theorem positive_local_density_totallyBounded
    (T : ℝ) (hT : 0 < T) (Qn : ℕ → ProbabilityMeasure (DPath T))
    (Q : ProbabilityMeasure (DPath T)) (hq : Tendsto Qn atTop (𝓝 Q))
    (f : ℕ → DSpaceTime → ℝ) (hfm : ∀ n, Measurable (f n))
    (hf0 : ∀ n w, 0 ≤ f n w)
    (hfi : ∀ n, Integrable (f n) ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))))
    (hden : ∀ n, ∀ᵐ t ∂compactTimeMeasure T,
      (planarPathMarginal T hT.le (Qn n) t : Measure (ℝ × ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (f n (t,z))))
    (hbudget : PositiveLocalMollificationBudget T f)
    (δ : ℝ) (hδ : 0 < δ) (hδT : δ < T) (R : ℝ) :
    let a := Icc δ T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R
    let κ := ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))).restrict a
    TotallyBounded (range (fun n => ((hfi n).restrict (s := a)).toL1 (f n))) := by
  intro a κ
  let Ω := (compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))
  let τ := (volume.restrict (Icc δ T)).prod (volume : Measure (ℝ × ℝ))
  have hf (n : ℕ) : Integrable (f n) κ := (hfi n).restrict
  let u := fun n => (hf n).toL1 (f n)
  change TotallyBounded (range u)
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : κ = (volume.restrict (Icc δ T)).prod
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
  obtain ⟨B,hB,herr⟩ := hbudget δ hδ hδT χ χ.property.1 χ.property.2
  apply totallyBounded_of_eventual_compact_approximations u
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (B/ε)
  have hmε : B/((m:ℝ)+1) ≤ ε := by
    apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).mpr
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith
  let V := fun S => pathConvolution T hT.le χ (lsvKernel m) S
  obtain ⟨C,hC,hCb,_,_⟩ := smooth_compact_spatial_bounded_lipschitz (lsvKernel m)
    (lsvKernel_smooth m) (lsvKernel_compact m)
  have hχabs (z : ℝ × ℝ) : |χ z| ≤ 1 := by rw [abs_of_nonneg (hχb z).1]; exact (hχb z).2
  obtain ⟨hi,hconv⟩ := pathConvolution_tendsto_L1 T hT.le χ (lsvKernel m)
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
    have he := pathConvolution_eq_density T hT.le (Qn n) (f n) (hfm n) (hf0 n) (hden n) χ χ.property.1.continuous m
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
  have hqi := (herr n).1
  have hmo := spatialMollification_integrable (volume.restrict (Icc δ T)) m q
    ((χ.property.1.continuous.measurable.comp measurable_snd).mul (hfm n)) hqi
  have hai : Integrable (fun w => |spatialMollification m q w-q w|) τ := (hmo.sub hqi).abs
  exact (integral_mono_measure hκle (ae_of_all _ (fun _ => abs_nonneg _)) hai).trans
    (((herr n).2 m).trans hmε)

/-- Tight path laws give uniform space-time density tails, including the
initial layer. Uses unit slice mass rather than density regularity at t=0. -/
theorem positive_space_time_tails
    (T : ℝ) (hT : 0 < T) (Qn : ℕ → ProbabilityMeasure (DPath T))
    (f : ℕ → DSpaceTime → ℝ)
    (hfi : ∀ n, Integrable (f n) ((compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))))
    (hf0 : ∀ n w, 0 ≤ f n w)
    (hmass : ∀ n, ∀ᵐ t ∂compactTimeMeasure T, (∫ z, f n (t,z)) = 1)
    (hden : ∀ n, ∀ᵐ t ∂compactTimeMeasure T,
      (planarPathMarginal T hT.le (Qn n) t : Measure (ℝ × ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (f n (t,z))))
    (ht : IsTightMeasureSet (range (fun n => (Qn n : Measure (DPath T)))))
    (ε : ℝ) (hε : 0 < ε) :
    let Ω := (compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))
    ∃ δ R : ℝ, 0 < δ ∧ δ < T ∧ 0 < R ∧ ∀ n : ℕ,
      (∫ w in (Icc δ T ×ˢ Metric.closedBall (0 : ℝ × ℝ) R)ᶜ, |f n w| ∂Ω) ≤ ε := by
  intro Ω
  let δ := min (T/2) (ε/2)
  let α := ε/(2*T)
  have hδ : 0 < δ := lt_min (div_pos hT (by norm_num)) (div_pos hε (by norm_num))
  have hδT : δ < T := (min_le_left _ _).trans_lt (by linarith [hT])
  have hδε : δ ≤ ε/2 := min_le_right _ _
  have hα : 0 < α := div_pos hε (mul_pos (by norm_num) hT)
  obtain ⟨K,hK,htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal α) (ENNReal.ofReal_pos.mpr hα)
  obtain ⟨R,hR,hKb⟩ := hK.isBounded.exists_pos_norm_lt
  let b := Metric.closedBall (0 : ℝ × ℝ) R
  let B := Icc δ T ×ˢ b
  let τ := (volume : Measure ℝ).restrict (Icc δ T)
  have hb : MeasurableSet b := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := measurableSet_Icc.prod hb
  have hsub : Icc δ T ⊆ Icc 0 T := fun t ht => ⟨hδ.le.trans ht.1,ht.2⟩
  have hκ : Ω.restrict B = τ.prod ((volume : Measure (ℝ × ℝ)).restrict b) := by
    dsimp only [Ω,B,τ,compactTimeMeasure]
    rw [← Measure.prod_restrict,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hsub]
  refine ⟨δ,R,hδ,hδT,hR,?_⟩
  intro n
  let p := f n
  let Q := Qn n
  have hip : Integrable p Ω := hfi n
  have hp0 (w : DSpaceTime) : 0 ≤ p w := hf0 n w
  have hQ (t : Icc (0 : ℝ) T) : (planarPathMarginal T hT.le Q t : Measure (ℝ × ℝ)) bᶜ ≤ ENNReal.ofReal α := by
    rw [planarPathMarginal_of_mem]
    change ((Q : Measure (DPath T)).map (fun u => u t)) bᶜ ≤ _
    rw [Measure.map_apply (ContinuousMap.measurable_eval t) hb.compl]
    apply (measure_mono (show (fun u : DPath T => u t) ⁻¹' bᶜ ⊆ Kᶜ from ?_)).trans
      (htail _ (mem_range_self n))
    intro u hu hKu
    apply hu
    change dist (u t) 0 ≤ R
    rw [dist_zero_right]
    exact ((u.norm_coe_le_norm t).trans_lt (hKb u hKu)).le
  have hi : ∀ᵐ t ∂τ, Integrable (fun z => p (t,z)) volume :=
    hip.prod_right_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hs : ∀ᵐ t ∂τ, (∫ z in b,p (t,z)) ≥ 1-α := by
    filter_upwards [hi,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=δ) (b:=T)),
      (hden n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      (hmass n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
      with t hit htt hden hmass
    have hvol := hQ ⟨t,hsub htt⟩
    rw [hden,withDensity_apply _ hb.compl] at hvol
    rw [← ofReal_integral_eq_lintegral_ofReal hit.restrict
      (ae_of_all _ (fun z => hp0 (t,z)))] at hvol
    have hbc : (∫ z in bᶜ,p (t,z)) ≤ α :=
      (ENNReal.ofReal_le_ofReal_iff hα.le).1 hvol
    have he := integral_add_compl hb hit
    change (∫ z,p (t,z)) = 1 at hmass
    rw [hmass] at he
    linarith
  have hcentral : (T-δ)*(1-α) ≤ ∫ w in B,p w ∂Ω := by
    have hi' : Integrable p (τ.prod ((volume : Measure (ℝ × ℝ)).restrict b)) := hκ ▸ hip.restrict
    rw [hκ, integral_prod _ hi']
    have hmass : (∫ _ : ℝ,1-α ∂τ) = (T-δ)*(1-α) := by
      simp [τ,integral_const,measureReal_def,Real.volume_Icc,hδT.le]
    rw [← hmass]
    exact integral_mono_ae (integrable_const _) hi'.integral_prod_left hs
  have htotal : (∫ w,p w ∂Ω) = T := by
    rw [integral_prod _ hip]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂compactTimeMeasure T := integral_congr_ae (hmass n)
      _ = _ := by simp [compactTimeMeasure,integral_const,measureReal_def,Real.volume_Icc,hT.le]
  have hparts := integral_add_compl hB hip
  have he : (∫ w in Bᶜ, |p w| ∂Ω) = ∫ w in Bᶜ,p w ∂Ω :=
    integral_congr_ae (ae_of_all _ (fun w => abs_of_nonneg (hp0 w)))
  change (∫ w in Bᶜ,|p w| ∂Ω) ≤ ε
  rw [he]
  have hαT : T*α=ε/2 := by dsimp [α]; field_simp [hT.ne']
  nlinarith only [hparts,htotal,hcentral,hαT,hδε,mul_nonneg hδ.le hα.le]


end
end LSV.PositiveFactor.Scaffold
