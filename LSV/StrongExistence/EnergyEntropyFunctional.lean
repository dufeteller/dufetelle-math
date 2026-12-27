/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyRegularization
import LSV.StrongExistence.EntropyRootConvergence

/-! Fréchet differentiation of the regularized entropy on the real
(L^2) density space. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace LSV

/-- The derivative of the regularization has reciprocal-(epsilon)
Lipschitz bound on the real line. -/
theorem energyEntropyLog_lipschitz_bound {ε : ℝ} (hε : 0<ε) (x y : ℝ) :
    ‖energyEntropyLog ε y-energyEntropyLog ε x‖≤ε⁻¹*‖y-x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (energyEntropyLog_hasDerivAt hε z).hasDerivWithinAt)
    (fun z _ => by
      have hh := energyEntropyCurvature_mem_Icc hε z
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2)
    convex_univ (mem_univ x) (mem_univ y)

/-- The regularized entropy has a quadratic first-order remainder,
uniform in both real densities at fixed (epsilon). -/
theorem energyEntropyBeta_taylor {ε : ℝ} (hε : 0<ε) (x y : ℝ) :
    ‖energyEntropyBeta ε y-energyEntropyBeta ε x-energyEntropyLog ε x*(y-x)‖ ≤ ε⁻¹*(y-x)^2 := by
  let h := y-x
  let f := fun s : ℝ => energyEntropyBeta ε (x+s*h)-energyEntropyBeta ε x-energyEntropyLog ε x*(s*h)
  let d := fun s : ℝ => (energyEntropyLog ε (x+s*h)-energyEntropyLog ε x)*h
  have hd (s : ℝ) : HasDerivAt f (d s) s := by
    have hh : HasDerivAt (fun z : ℝ => x+z*h) h s := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const h).const_add x)
    have hb := (energyEntropyBeta_hasDerivAt hε (x+s*h)).comp s hh
    have h₁ : HasDerivAt (fun z : ℝ => energyEntropyBeta ε (x+z*h))
        (energyEntropyLog ε (x+s*h)*h) s := hb
    have h₂ : HasDerivAt (fun z : ℝ => energyEntropyLog ε x*(z*h)) (energyEntropyLog ε x*h) s := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id s).mul_const h).const_mul (energyEntropyLog ε x))
    exact ((h₁.sub_const (energyEntropyBeta ε x)).sub h₂).congr_deriv (by dsimp [d]; ring)
  have hb (s : ℝ) (hs : s∈Ico (0:ℝ) 1) : ‖d s‖≤ε⁻¹*h^2 := by
    calc
      _ = ‖energyEntropyLog ε (x+s*h)-energyEntropyLog ε x‖*‖h‖ := norm_mul _ _
      _ ≤ (ε⁻¹*‖x+s*h-x‖)*‖h‖ :=
        mul_le_mul_of_nonneg_right (energyEntropyLog_lipschitz_bound hε _ _) (norm_nonneg _)
      _ ≤ ε⁻¹*h^2 := by
        rw [show x+s*h-x=s*h by ring,norm_mul,Real.norm_of_nonneg hs.1,Real.norm_eq_abs]
        have hh := mul_le_mul_of_nonneg_right hs.2.le
          (show 0≤ε⁻¹*|h|^2 by positivity)
        calc
          _ = s*(ε⁻¹*|h|^2) := by ring
          _ ≤ _ := by simpa only [one_mul,sq_abs] using hh
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hb 1 (show (1:ℝ)∈Icc 0 1 by simp)
  have e₁ : x+h=y := by dsimp [h]; ring
  simpa only [f,one_mul,zero_mul,add_zero,sub_self,sub_zero,e₁,mul_zero,zero_sub,mul_one,h] using he

/-- On a finite cell the regularized entropy derivative belongs to
(L^2) whenever the density does. -/
theorem energyEntropyLog_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (p : X → ℝ) (hp : MemLp p 2 μ) :
    MemLp (fun z => energyEntropyLog ε (p z)) 2 μ := by
  have hb : MemLp (fun z => ‖energyEntropyLog ε 0‖+ε⁻¹*‖p z‖) 2 μ :=
    (memLp_const ‖energyEntropyLog ε 0‖).add (hp.norm.const_mul _)
  apply hb.mono' ((energyEntropyLog_contDiff hε).continuous.comp_aestronglyMeasurable
    hp.aestronglyMeasurable)
  exact ae_of_all _ (fun z => by
    calc
      _ = ‖energyEntropyLog ε 0+(energyEntropyLog ε (p z)-energyEntropyLog ε 0)‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le ..).trans (add_le_add le_rfl
        (by simpa only [sub_zero] using energyEntropyLog_lipschitz_bound hε 0 (p z))))

/-- The quadratic growth of the regularized entropy gives an (L^1)
integrand on the full real (L^2) space. -/
theorem energyEntropyBeta_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (p : X → ℝ) (hp : MemLp p 2 μ) :
    Integrable (fun z => energyEntropyBeta ε (p z)) μ := by
  have hb : Integrable (fun z => ‖energyEntropyBeta ε 0‖+‖energyEntropyLog ε 0‖*‖p z‖+
      ε⁻¹*(p z)^2) μ :=
    ((integrable_const _).add ((hp.integrable (by norm_num)).norm.const_mul _)).add
      (hp.integrable_sq.const_mul _)
  apply hb.mono' ((energyEntropyBeta_contDiff hε).continuous.comp_aestronglyMeasurable
    hp.aestronglyMeasurable)
  exact ae_of_all _ (fun z => by
    let a := energyEntropyBeta ε 0
    let b := energyEntropyLog ε 0*p z
    let c := energyEntropyBeta ε (p z)-a-b
    have h : energyEntropyBeta ε (p z)=a+b+c := by dsimp [a,b,c]; ring
    rw [h]
    have hc : ‖c‖ ≤ ε⁻¹*(p z)^2 := by
      simpa only [sub_zero] using energyEntropyBeta_taylor hε 0 (p z)
    exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) hc) |>.trans_eq (by rw [norm_mul]))

/-- Fréchet chain rule for the entropy functional on the real (L^2)
space, with the original regularized logarithm as its derivative. -/
theorem hasFDerivAt_integral_energyEntropyBeta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (u : Lp ℝ 2 μ) :
    let G := fun z => energyEntropyLog ε (u z)
    let g := (energyEntropyLog_memLp_two hε _ (Lp.memLp u)).toLp G
    HasFDerivAt (fun p : Lp ℝ 2 μ => ∫ z, energyEntropyBeta ε (p z) ∂μ) (innerSL ℝ g) u := by
  intro G g
  let F := fun p : Lp ℝ 2 μ => ∫ z, energyEntropyBeta ε (p z) ∂μ
  have hg : (g : X → ℝ) =ᵐ[μ] G :=
    (energyEntropyLog_memLp_two hε _ (Lp.memLp u)).coeFn_toLp
  have hquad (v : Lp ℝ 2 μ) : ‖F (u+v)-F u-(innerSL ℝ g) v‖≤ε⁻¹*‖v‖^2 := by
    have i₁ := energyEntropyBeta_integrable hε _ (Lp.memLp (u+v))
    have i₂ := energyEntropyBeta_integrable hε _ (Lp.memLp u)
    have i₃ : Integrable (fun z => g z*v z) μ := by
      simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜 := ℝ) g v)
    have he : F (u+v)-F u-(innerSL ℝ g) v =
        ∫ z, energyEntropyBeta ε (u z+v z)-energyEntropyBeta ε (u z)-G z*v z ∂μ := by
      change F (u+v)-F u-⟪g,v⟫_ℝ=_
      rw [L2.inner_def,show (∫ z, ⟪g z,v z⟫_ℝ ∂μ)=(∫ z, g z*v z ∂μ) by
        simp only [Real.inner_apply]]
      have i₁₂ : Integrable (fun z => energyEntropyBeta ε ((u+v) z)-energyEntropyBeta ε (u z)) μ :=
        i₁.sub i₂
      unfold F
      rw [← integral_sub i₁ i₂,← integral_sub i₁₂ i₃]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v,hg] with z h₁ h₂
      change (u+v) z=u z+v z at h₁
      change _-_ - g z*v z=_
      rw [h₁,h₂]
    have hn : (∫ z, (v z)^2 ∂μ)=‖v‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by simp only [Real.inner_apply,pow_two])
    have hi : Integrable (fun z => ε⁻¹*(v z)^2) μ := (Lp.memLp v).integrable_sq.const_mul _
    rw [he,← hn,← integral_const_mul]
    apply norm_integral_le_of_norm_le hi
    exact ae_of_all _ (fun z => by
      have hh := energyEntropyBeta_taylor hε (u z) (u z+v z)
      rw [add_sub_cancel_left] at hh
      exact hh)
  change HasFDerivAt F (innerSL ℝ g) u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have hd := Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) (mul_pos hc hε)
  filter_upwards [hd] with v hv
  have hv : ‖v‖<c*ε := by simpa only [Metric.mem_ball,dist_zero_right] using hv
  refine (hquad v).trans ?_
  have hle : ε⁻¹*‖v‖≤c := by
    calc
      _ ≤ ε⁻¹*(c*ε) := mul_le_mul_of_nonneg_left hv.le (inv_nonneg.mpr hε.le)
      _ = c := by field_simp [hε.ne']
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- The regularized logarithm as a bounded-growth composition on the
real (L^2) density space. -/
def energyEntropyLogLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (energyEntropyLog_memLp_two hε _ (Lp.memLp u)).toLp (fun z => energyEntropyLog ε (u z))

/-- The regularized logarithm retains its Lipschitz bound in (L^2). -/
theorem energyEntropyLogLp_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (u v : Lp ℝ 2 μ) :
    ‖energyEntropyLogLp hε u-energyEntropyLogLp hε v‖≤ε⁻¹*‖u-v‖ := by
  let U := energyEntropyLogLp hε u
  let V := energyEntropyLogLp hε v
  have he (w : Lp ℝ 2 μ) : (energyEntropyLogLp hε w : X → ℝ) =ᵐ[μ]
      fun z => energyEntropyLog ε (w z) :=
    (energyEntropyLog_memLp_two hε _ (Lp.memLp w)).coeFn_toLp
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub U V,Lp.coeFn_sub u v,he u,he v] with z h₁ h₂ h₃ h₄
  change (U-V) z=U z-V z at h₁
  change (u-v) z=u z-v z at h₂
  change U z=energyEntropyLog ε (u z) at h₃
  change V z=energyEntropyLog ε (v z) at h₄
  change ‖(U-V) z‖≤ε⁻¹*‖(u-v) z‖
  rw [h₁,h₂,h₃,h₄]
  exact energyEntropyLog_lipschitz_bound hε (v z) (u z)

/-- The regularized entropy chain rule on differentiable (L^2)
curves. It applies to the spatially regularized energy equation. -/
theorem hasDerivAt_integral_energyEntropyBeta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε t : ℝ} (hε : 0<ε) (U : ℝ → Lp ℝ 2 μ) (V : Lp ℝ 2 μ)
    (hU : HasDerivAt U V t) :
    HasDerivAt (fun s => ∫ z, energyEntropyBeta ε (U s z) ∂μ)
      (∫ z, energyEntropyLog ε (U t z)*V z ∂μ) t := by
  have h := (hasFDerivAt_integral_energyEntropyBeta hε (U t)).comp_hasDerivAt t hU
  refine h.congr_deriv ?_
  change ⟪energyEntropyLogLp hε (U t),V⟫_ℝ=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(energyEntropyLog_memLp_two hε _ (Lp.memLp (U t))).coeFn_toLp] with z hz
  change energyEntropyLogLp hε (U t) z=energyEntropyLog ε (U t z) at hz
  rw [Real.inner_apply,hz]

/-- The regularized entropy is Lipschitz on each closed L² ball,
with a bound from the logarithm at zero and the regularized curvature. -/
theorem energyEntropyBeta_lipschitzOn_L2_ball {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) (R : ℝ) :
    ∃ B, LipschitzOnWith B (fun u : Lp ℝ 2 μ => ∫ z, energyEntropyBeta ε (u z) ∂μ)
      (Metric.closedBall 0 R) := by
  let c := ‖energyEntropyLogLp (μ := μ) hε 0‖+ε⁻¹*max R 0
  have hc : 0≤c := add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hε.le) (le_max_right _ _))
  refine ⟨⟨c,hc⟩,(convex_closedBall (0 : Lp ℝ 2 μ) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun u => innerSL ℝ (energyEntropyLogLp hε u))
    (fun u _ => (hasFDerivAt_integral_energyEntropyBeta hε u).hasFDerivWithinAt) ?_⟩
  intro u hu
  change ‖innerSL ℝ (energyEntropyLogLp hε u)‖ ≤ c
  rw [innerSL_apply_norm]
  have hu' : ‖u‖≤R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
  calc
    _ ≤ ‖energyEntropyLogLp hε u-energyEntropyLogLp hε 0‖+‖energyEntropyLogLp hε 0‖ := by
      convert norm_add_le (energyEntropyLogLp hε u-energyEntropyLogLp hε 0) (energyEntropyLogLp hε 0) using 1
      rw [sub_add_cancel]
    _ ≤ c := by
      have hh := energyEntropyLogLp_bound hε u 0
      rw [sub_zero] at hh
      unfold c
      rw [add_comm]
      exact add_le_add_right (hh.trans (mul_le_mul_of_nonneg_left (hu'.trans (le_max_left _ _))
        (inv_nonneg.mpr hε.le))) _

/-- Integrate the classical chain rule along an absolutely continuous
L² curve with an almost everywhere derivative. -/
theorem energyEntropyBeta_interval_chain {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ε a b : ℝ} (hε : 0<ε) (U V : ℝ → Lp ℝ 2 μ)
    (hU : AbsolutelyContinuousOnInterval U a b)
    (hV : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt U (V t) t) :
    (∫ z, energyEntropyBeta ε (U b z) ∂μ)-(∫ z, energyEntropyBeta ε (U a z) ∂μ) =
      ∫ t in a..b, ∫ z, energyEntropyLog ε (U t z)*V t z ∂μ := by
  obtain ⟨R,hR⟩ := hU.exists_bound
  obtain ⟨B,hB⟩ := energyEntropyBeta_lipschitzOn_L2_ball (μ := μ) hε R
  let F := fun t => ∫ z, energyEntropyBeta ε (U t z) ∂μ
  have hF : AbsolutelyContinuousOnInterval F a b :=
    hB.comp_absolutelyContinuousOnInterval
      (fun t ht => by simpa only [Metric.mem_closedBall,dist_zero_right] using hR t ht) hU
  rw [← hF.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  exact hV.mono (fun t ht => (hasDerivAt_integral_energyEntropyBeta hε U (V t) ht).deriv)

/-- Multiplication by the regularized curvature preserves strong
(L^2) convergence of the density and its gradient. -/
theorem tendsto_energyEntropy_gradient {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ε : ℝ} (hε : 0<ε) (p G : ℕ → Lp ℝ 2 μ) (p₀ G₀ : Lp ℝ 2 μ)
    (hp : Tendsto p atTop (𝓝 p₀)) (hG : Tendsto G atTop (𝓝 G₀)) :
    let c := fun p : Lp ℝ 2 μ => fun z => energyEntropyCurvature ε (p z)
    let hc := fun p : Lp ℝ 2 μ => memLp_top_of_bound
      ((energyEntropyCurvature_continuous hε).comp_aestronglyMeasurable (Lp.aestronglyMeasurable p))
      (ε⁻¹) (ae_of_all _ (fun z => by
        have h := energyEntropyCurvature_mem_Icc hε (p z)
        simpa only [Real.norm_of_nonneg h.1] using h.2))
    Tendsto (fun n => ((hc (p n)).mul (r := 2) (Lp.memLp (G n))).toLp
      (fun z => c (p n) z*G n z)) atTop
      (𝓝 (((hc p₀).mul (r := 2) (Lp.memLp G₀)).toLp (fun z => c p₀ z*G₀ z))) := by
  intro c hc
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨s,hs,he⟩ := (tendstoInMeasure_of_tendsto_Lp (hp.comp hf)).exists_seq_tendsto_ae
  refine ⟨s,?_⟩
  have ha (u : Lp ℝ 2 μ) : AEStronglyMeasurable (c u) μ :=
    (energyEntropyCurvature_continuous hε).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hb (u : Lp ℝ 2 μ) : ∀ᵐ z ∂μ, |c u z|≤ε⁻¹ := ae_of_all _ (fun z => by
    have hh := energyEntropyCurvature_mem_Icc hε (u z)
    change |energyEntropyCurvature ε (u z)|≤ε⁻¹
    simpa only [abs_of_nonneg hh.1] using hh.2)
  have hg : Tendsto (fun n => G (f (s n))) atTop (𝓝 G₀) := hG.comp (hf.comp hs.tendsto_atTop)
  have h := tendsto_L2_mul_bounded_ae (fun n => c (p (f (s n)))) (fun n z => G (f (s n)) z)
    (c p₀) G₀ (fun n => ha _) (ha _) (fun n => Lp.memLp _) (Lp.memLp G₀) ε⁻¹
    (fun n => hb _) (hb _) (he.mono (fun z hz =>
      ((energyEntropyCurvature_continuous hε).tendsto (p₀ z)).comp hz))
    (by simpa only [Lp.toLp_coeFn] using hg)
  exact h

end LSV
