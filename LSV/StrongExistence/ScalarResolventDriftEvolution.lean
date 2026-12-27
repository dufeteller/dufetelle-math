/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarResolventDriftField
import LSV.StrongExistence.ScalarResolventDriftTests
import LSV.ScalarResolventUniquenessL2

/-! The tested scalar equation with bounded drift determines its
resolvent time field as soon as the occupation has an L² density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- The correction is the increment from the reference log-price
drift `-a/2` to the actual drift `b`. -/
noncomputable def scalarResolventTimeFieldWithDrift (a b p : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  scalarResolventTimeField (fun x => a (z.1,x) * p (z.1,x)) z.2 +
    scalarResolventDriftField (fun x => (b (z.1,x) + a (z.1,x)/2) * p (z.1,x)) z.2

theorem scalarResolventTimeFieldWithDrift_measurable (a b p : ℝ × ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) :
    Measurable (scalarResolventTimeFieldWithDrift a b p) :=
  (scalarResolventTimeField_joint_measurable _ (ha.mul hp)).add
    (scalarResolventDriftField_joint_measurable _ ((hb.add (ha.div_const 2)).mul hp))

/-- The actual density of a probability solution supplies the L²
resolvent time field, with initial trace given by the initial law.
No moments of the initial state occur. -/
theorem HasScalarWeakEquationWithDrift.resolvent_time_field
    {q : ℝ → ProbabilityMeasure ℝ} (hq : Continuous q)
    {a b : ℝ × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    {T A B : ℝ} (hAB : ∀ t ∈ Icc 0 T, ∀ x, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T)
    (p : ℝ × ℝ → ℝ) (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    (hps : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (fun x => p (t,x)) ∧ (∫ x, p (t,x)) = 1)
    (hden : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) = (q t : Measure ℝ))
    (h₂ : MemLp p 2 ((volume.restrict (Ioc 0 T)).prod volume)) :
    let V := scalarResolventTimeFieldWithDrift a b p
    Integrable V ((volume.restrict (Ioc 0 T)).prod volume) ∧
      MemLp V 2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ t ∈ Icc 0 T, (fun x => scalarResolventPotential (q t) x) =ᵐ[volume]
        fun x => scalarResolventPotential (q 0) x + ∫ s in 0..t, V (s,x) := by
  intro V
  let c := fun z => b z+a z/2
  let f := fun z => a z*p z
  let g := fun z => c z*p z
  let κ := volume.restrict (Ioc (0 : ℝ) T)
  have hc : Measurable c := hb.add (ha.div_const 2)
  have hab (s : ℝ) (hs : s ∈ Ioc 0 T) (x : ℝ) : |a (s,x)| ≤ A :=
    (hAB s (Ioc_subset_Icc_self hs) x).1
  have hcb (s : ℝ) (hs : s ∈ Ioc 0 T) (x : ℝ) : |c (s,x)| ≤ B + A/2 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add (hAB s (Ioc_subset_Icc_self hs) x).2
      (div_le_div_of_nonneg_right (hab s hs x) (by norm_num))
  have hf := scalar_density_flux_spacetime_L1_ae a p T A ha hp hp0 hab hps
  have hg := scalar_density_flux_spacetime_L1_ae c p T (B + A/2) hc hp hp0 hcb hps
  have hf₂ := scalar_density_flux_spacetime_L2 a p T A ha h₂ hab
  have hg₂ := scalar_density_flux_spacetime_L2 c p T (B + A/2) hc h₂ hcb
  have hfI : Integrable f (κ.prod volume) := hf
  have hgI : Integrable g (κ.prod volume) := hg
  have hV : Integrable V (κ.prod volume) :=
    (scalarResolventTimeField_spacetime_L1 f κ (ha.mul hp) hf).add
      (scalarResolventDriftField_spacetime_integrable g κ (hc.mul hp) hg)
  refine ⟨hV,(scalarResolventTimeField_spacetime_memLp_two f κ (ha.mul hp)
    hfI.prod_right_ae hf₂).add (scalarResolventDriftField_spacetime_memLp_two
      g κ (hc.mul hp) hg hg₂),?_⟩
  apply scalar_tested_evolution_primitive (fun z => scalarResolventPotential (q z.1) z.2) V T
    (fun t _ => (scalarResolventPotential_integrable_mass (q t)).1) hV
  intro φ hφ hk t ht
  have htest := heq.resolvent_test hq ha hb hAB φ hφ hk t ht
  rw [htest]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : uIoc (0 : ℝ) t ⊆ Ioc (0 : ℝ) T := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Ioc le_rfl ht.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hden,
    ae_restrict_of_ae_restrict_of_subset hsub hfI.prod_right_ae,
    ae_restrict_of_ae_restrict_of_subset hsub hgI.prod_right_ae] with s hd hfi hgi
  let U := scalarResolventTest φ
  let Tφ := scalarResolventTest (deriv φ)
  have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hk
  have hA := scalarResolventTimeField_pairing (fun x => f (s,x)) φ hfi hφ hk
  have hB := scalarResolventDriftField_pairing (fun x => g (s,x)) φ hgi hφ hk
  have hAi : Integrable (fun x => scalarResolventTimeField (fun y => f (s,y)) x * φ x) := by
    have hh := scalarResolventAdjoint_test_integrable (fun y => f (s,y)) φ hfi hφi
    have hj := scalar_integrable_compact_product (fun y => f (s,y)) φ hfi hφ.continuous hk
    simpa only [scalarResolventTimeField, div_mul_eq_mul_div, sub_mul, Pi.sub_apply] using (hh.sub hj).div_const 2
  have hBi : Integrable (fun x => scalarResolventDriftField (fun y => g (s,y)) x * φ x) := by
    obtain ⟨D,hD⟩ := hφ.continuous.bounded_above_of_compact_support hk
    have hG := (scalarResolventTimeField_L1 (fun y => g (s,y)) hgi).1
    have hGr := (scalarResolventTimeField_L1 (fun y => g (s,-y)) hgi.comp_neg).1.comp_neg
    have hi : Integrable (scalarResolventDriftField (fun y => g (s,y))) := by
      convert hGr.sub hG using 1
      funext x
      exact scalarResolventDriftField_eq_reflected _ x
    exact hi.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hD)
  have hUi : Integrable (fun x => f (s,x)/2 * (U x - φ x - Tφ x)) := by
    obtain ⟨D,hD⟩ := scalarResolventTest_bounded_jets φ hφ hk
    have hφD : ∃ K : ℝ, ∀ x, ‖φ x‖ ≤ K := hφ.continuous.bounded_above_of_compact_support hk
    obtain ⟨K,hK⟩ := hφD
    have hM : Measurable (fun x => U x - φ x - Tφ x) :=
      ((scalarResolventTest_smooth φ hφ hk).continuous.measurable.sub hφ.continuous.measurable).sub
        (scalarResolventTest_smooth _ hφ.deriv' hk.deriv).continuous.measurable
    apply (hfi.div_const 2).mul_bdd hM.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖U x - φ x - Tφ x‖ ≤ D + K
    have h := (norm_sub_le (U x - φ x) (Tφ x)).trans
      (add_le_add (norm_sub_le (U x) (φ x)) le_rfl)
    have hT (x : ℝ) : Tφ x = deriv U x := congrFun (scalarResolventTest_deriv φ hφ hk).symm x
    rw [hT x] at h ⊢
    simp only [Real.norm_eq_abs] at h hK ⊢
    have hDU : |U x| + |deriv U x| + |deriv (deriv U) x| ≤ D := hD x
    exact h.trans (by linarith only [hDU, abs_nonneg (deriv (deriv U) x), hK x])
  have hTi : Integrable (fun x => g (s,x)*Tφ x) := by
    obtain ⟨D,hD⟩ := scalarResolventTest_bounded_jets φ hφ hk
    apply hgi.mul_bdd
      (scalarResolventTest_smooth _ hφ.deriv' hk.deriv).continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖scalarResolventTest (deriv φ) x‖ ≤ D
    rw [← scalarResolventTest_deriv φ hφ hk, Real.norm_eq_abs]
    linarith [hD x, abs_nonneg (U x), abs_nonneg (deriv (deriv U) x)]
  change (∫ x, a (s,x)/2 * (U x - φ x) + b (s,x)*Tφ x ∂(q s : Measure ℝ)) =
    ∫ x, (scalarResolventTimeField (fun y => f (s,y)) x +
      scalarResolventDriftField (fun y => g (s,y)) x) * φ x
  have hPm : Measurable (fun x => p (s,x)) := hp.comp (measurable_const.prodMk measurable_id)
  rw [← hd,integral_withDensity_ofReal _ _ hPm.aemeasurable
    (ae_of_all _ (fun x => hp0 (s,x)))]
  conv_rhs => simp only [add_mul]
  rw [integral_add hAi hBi,hA,hB,← integral_add hUi hTi]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp [c,f,g]; ring)

end LSV
