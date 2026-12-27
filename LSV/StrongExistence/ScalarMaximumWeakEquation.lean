/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumForwardComparison
import LSV.StrongExistence.ScalarMaximumGeneratorLimit

/-! Passing from the smooth tests of a scalar pair to the forward equation
of their maximum. The input is the expected smooth-test Itô identity. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- The expected smooth-test identities with the common-noise cross
variation imply the scalar weak equation for the maximum. -/
theorem scalar_maximum_weak_equation_of_smooth_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    (X Y : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : Measurable X) (hY : Measurable Y)
    (σ b : ℝ × ℝ → ℝ) (hσ : Measurable σ) (hb : Measurable b)
    {A B L : ℝ}
    (hBound : ∀ t ∈ Icc 0 T, ∀ x, |σ (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (hLip : ∀ t ∈ Icc 0 T, ∀ x y, |σ (t,x)-σ (t,y)| ≤ L*|x-y|)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (he₁ : ∀ n, ε n ≤ 1) (he₀ : Tendsto ε atTop (𝓝 0)) :
    let τ := scalarTimeClamp T hT
    let x := fun z : ℝ × Ω => X z.2 (τ z.1)
    let y := fun z : ℝ × Ω => Y z.2 (τ z.1)
    let σx := fun z => σ (z.1,x z)
    let σy := fun z => σ (z.1,y z)
    let bx := fun z => b (z.1,x z)
    let by' := fun z => b (z.1,y z)
    let M := fun n z => smoothScalarMaximum (ε n) (x z) (y z)
    let W := fun n z => smoothScalarMaximumWeight (ε n) (x z) (y z)
    let blend := fun n (u v : ℝ × Ω → ℝ) z => W n z*u z+(1-W n z)*v z
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t ∈ Icc 0 T, ∀ n,
      (∫ w, φ (M n (t,w)) ∂μ) = (∫ w, φ (M n (0,w)) ∂μ) +
        ∫ z, deriv φ (M n z) * (blend n bx by' z +
          deriv (deriv (smoothAbsolute (ε n))) (x z-y z)*(σx z-σy z)^2/4) +
          deriv (deriv φ) (M n z)*(blend n σx σy z)^2/2
          ∂((volume.restrict (Ioc 0 t)).prod μ)) →
    HasScalarWeakEquationWithDrift
      (scalarProcessMarginal μ hT (scalarMaximumPath_measurable hX hY))
      (fun z => (σ z)^2) b T := by
  intro τ x y σx σy bx by' M W blend heq φ hφ hk t ht
  let Z := scalarMaximumPath X Y
  let hZ := scalarMaximumPath_measurable hX hY
  let ν := (volume.restrict (Ioc (0 : ℝ) t)).prod μ
  have hx : Measurable x := by
    change Measurable (fun z : ℝ × Ω => X z.2 (τ z.1))
    have ev : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ)) (s : Icc (0 : ℝ) T) => f s)) :=
      continuous_eval
    exact ev.measurable.comp ((hX.comp measurable_snd).prodMk (τ.continuous.measurable.comp measurable_fst))
  have hy : Measurable y := by
    change Measurable (fun z : ℝ × Ω => Y z.2 (τ z.1))
    have ev : Continuous (Function.uncurry (fun (f : C(Icc (0 : ℝ) T,ℝ)) (s : Icc (0 : ℝ) T) => f s)) :=
      continuous_eval
    exact ev.measurable.comp ((hY.comp measurable_snd).prodMk (τ.continuous.measurable.comp measurable_fst))
  have hσx : Measurable σx := hσ.comp (measurable_fst.prodMk hx)
  have hσy : Measurable σy := hσ.comp (measurable_fst.prodMk hy)
  have hbx : Measurable bx := hb.comp (measurable_fst.prodMk hx)
  have hby : Measurable by' := hb.comp (measurable_fst.prodMk hy)
  have hTime : ∀ᵐ z ∂ν, z.1 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hctl : ∀ᵐ z ∂ν, |σx z| ≤ A ∧ |σy z| ≤ A ∧ |bx z| ≤ B ∧ |by' z| ≤ B ∧
      |σx z-σy z| ≤ L*|x z-y z| ∧ (x z=y z → bx z=by' z) ∧ (x z=y z → σx z=σy z) := by
    filter_upwards [hTime] with z hz
    have hs : z.1 ∈ Icc 0 T := ⟨hz.1.le,hz.2.trans ht.2⟩
    exact ⟨(hBound z.1 hs (x z)).1,(hBound z.1 hs (y z)).1,
      (hBound z.1 hs (x z)).2,(hBound z.1 hs (y z)).2,
      hLip z.1 hs (x z) (y z),
      (fun h => congrArg (fun u => b (z.1,u)) h),(fun h => congrArg (fun u => σ (z.1,u)) h)⟩
  let G := fun z : ℝ × Ω =>
    deriv φ (Z z.2 (τ z.1))*b (z.1,Z z.2 (τ z.1)) +
    deriv (deriv φ) (Z z.2 (τ z.1))*(σ (z.1,Z z.2 (τ z.1)))^2/2
  have hG := scalar_maximum_generator_integral_tendsto ν x y σx σy bx by' hx hy hσx hσy hbx hby
    hctl φ hφ hk ε hε he₁ he₀
  dsimp only at hG
  have hGid (z : ℝ × Ω) :
      deriv φ (max (x z) (y z))*(if y z ≤ x z then bx z else by' z) +
        deriv (deriv φ) (max (x z) (y z))*(if y z ≤ x z then σx z else σy z)^2/2 = G z := by
    dsimp only [G,Z,scalarMaximumPath,ContinuousMap.coe_mk]
    change _ = deriv φ (max (x z) (y z))*b (z.1,max (x z) (y z)) +
      deriv (deriv φ) (max (x z) (y z))*(σ (z.1,max (x z) (y z)))^2/2
    by_cases hz : y z ≤ x z
    · simp [hz,bx,σx]
    · simp [hz,max_eq_right (le_of_not_ge hz),by',σy]
  simp_rw [hGid] at hG
  have hEnd (s : ℝ) : Tendsto (fun n => ∫ w, φ (M n (s,w)) ∂μ) atTop
      (𝓝 (∫ w, φ (Z w (τ s)) ∂μ)) := by
    obtain ⟨C,hC⟩ := hφ.continuous.bounded_above_of_compact_support hk
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro n
      have hXM : Measurable (fun w => X w (τ s)) := (ContinuousMap.measurable_eval _).comp hX
      have hYM : Measurable (fun w => Y w (τ s)) := (ContinuousMap.measurable_eval _).comp hY
      have hm : Measurable (fun w => M n (s,w)) :=
        ((hXM.add hYM).add ((smoothAbsolute_contDiff (ε n) (hε n)).continuous.measurable.comp
          (hXM.sub hYM))).div_const 2
      exact (hφ.continuous.measurable.comp hm).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ (fun w => hC _)
    · exact ae_of_all _ (fun w =>
        hφ.continuous.continuousAt.tendsto.comp (smoothScalarMaximum_tendsto (x (s,w)) (y (s,w)) ε he₀))
  have hlimit := tendsto_nhds_unique (hEnd t)
    (((hEnd 0).add hG).congr' (Eventually.of_forall (fun n => (heq φ hφ hk t ht n).symm)))
  have hmap (s : ℝ) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
      (∫ u, f u ∂(scalarProcessMarginal μ hT hZ s : Measure ℝ)) = ∫ w, f (Z w (τ s)) ∂μ := by
    rw [scalarProcessMarginal_toMeasure]
    exact integral_map_of_stronglyMeasurable ((ContinuousMap.measurable_eval _).comp hZ) hf
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
  let F := fun z : ℝ × ℝ => σ z^2/2*deriv (deriv φ) z.2 + b z*deriv φ z.2
  have hF : Measurable F :=
    ((((hσ.pow_const 2).div_const 2).mul (hdd.continuous.measurable.comp measurable_snd))).add
      (hb.mul (hd.continuous.measurable.comp measurable_snd))
  have hGeq (z : ℝ × Ω) : G z = F (z.1,Z z.2 (τ z.1)) := by dsimp [G,F]; ring
  have hm : Measurable (fun z : ℝ × Ω => Z z.2 (τ z.1)) := by
    change Measurable (fun z : ℝ × Ω => max (x z) (y z))
    exact hx.max hy
  have hi : Integrable G ν := by
    obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hk.deriv
    obtain ⟨D,hD⟩ := hdd.continuous.bounded_above_of_compact_support hk.deriv.deriv
    apply (integrable_const (C*B+D*A^2/2)).mono'
    · have hGe : G = fun z : ℝ × Ω => F (z.1,Z z.2 (τ z.1)) := funext hGeq
      rw [hGe]
      exact (hF.comp (measurable_fst.prodMk hm)).aestronglyMeasurable
    · filter_upwards [hTime] with z hz
      have hs : z.1 ∈ Icc 0 T := ⟨hz.1.le,hz.2.trans ht.2⟩
      obtain ⟨hσ',hb'⟩ := hBound z.1 hs (Z z.2 (τ z.1))
      have hσ₂ : (σ (z.1,Z z.2 (τ z.1)))^2 ≤ A^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hσ' 2
      dsimp only [G]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul,norm_div,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      norm_num
      exact add_le_add
        (mul_le_mul (hC _) hb' (abs_nonneg _) ((norm_nonneg _).trans (hC 0)))
        (div_le_div_of_nonneg_right
          (mul_le_mul (hD _) hσ₂ (sq_nonneg _) ((norm_nonneg _).trans (hD 0))) (by norm_num))
  change (∫ u, φ u ∂(scalarProcessMarginal μ hT hZ t : Measure ℝ)) =
    (∫ u, φ u ∂(scalarProcessMarginal μ hT hZ 0 : Measure ℝ)) +
      ∫ s in 0..t,∫ u, F (s,u) ∂(scalarProcessMarginal μ hT hZ s : Measure ℝ)
  rw [hmap t φ hφ.continuous.stronglyMeasurable,hmap 0 φ hφ.continuous.stronglyMeasurable,
    hlimit,intervalIntegral.integral_of_le ht.1,integral_prod G hi]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun s => by
    change (∫ w, G (s,w) ∂μ) = ∫ u, F (s,u) ∂(scalarProcessMarginal μ hT hZ s : Measure ℝ)
    rw [hmap s (fun u => F (s,u)) (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => hGeq (s,w)))

end LSV
