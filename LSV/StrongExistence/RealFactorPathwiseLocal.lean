/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarStoppedFactorOccupation
import LSV.StrongExistence.ScalarFactorPathwiseLocal
import LSV.StrongExistence.RealFactorZhangBounds
import LSV.StrongExistence.PriceMarginalRepresentative

/-! The spatial representative of the real diffusion is used only
after identifying it almost everywhere along the original solutions. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace LSV.OriginalLSVCoefficientValues

/-- Scalar pathwise uniqueness for the real profile with the original
Borel diffusion. Its spatial representative is identified through the
occupation of each original solution and preserves each Itô integral. -/
theorem real_factor_pathwiseUnique
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (h : d.ClassicalSourceDerivatives) (c : FactorFirstCoefficients)
    (hb : c.factorDrift = d.b) (hσ : c.factorDiffusion = d.eta) :
    d.ScalarFactorPathwiseUniqueIn hT.le c univ := by
  obtain ⟨η,hηm,hη⟩ := d.real_factor_diffusion_has_local_lipschitz_representative h
  let cη : FactorFirstCoefficients := { c with factorDiffusion := η, factorDiffusion_measurable := hηm }
  let R := fun n : ℕ => (n : ℝ)+1
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hCover (K : Set ℝ) (hK : IsCompact K) : ∃ n, K ⊆ Ioo (-(R n)) (R n) := by
    obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n,hn⟩ := exists_nat_gt B
    refine ⟨n,fun x hx => abs_lt.mp ?_⟩
    have hh : |x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
    exact hh.trans_lt (hn.trans (lt_add_one _))
  obtain ⟨B,hB,hBg⟩ := d.b_growth 1 zero_lt_one
  have hDrift (t : ℝ) (ht : t ∈ Icc 0 d.T) (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-(R n)) (R n)) :
      |d.b (t,x)| ≤ B*Real.exp (R n ^ 2) := by
    apply (by simpa only [one_mul] using hBg t ht x :
      |d.b (t,x)| ≤ B*Real.exp (x^2)).trans
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hu : d.ScalarFactorPathwiseUniqueIn hT.le cη univ := by
    apply d.scalarFactorPathwiseUniqueIn_of_compact_bounds hT cη univ (fun n => -R n) R
      (fun n => by linarith only [hR n]) (fun K hK _ => hCover K hK)
    intro n
    obtain ⟨L,δ,hL,hδ,hg⟩ := hη (R n) (hR n)
    refine ⟨max d.etaMax δ,B*Real.exp (R n ^ 2),δ,L,hδ,le_max_right _ _,
      mul_nonneg hB (Real.exp_pos _).le,hL,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht htT
    refine ⟨fun x hx => ?_,ht.2.2⟩
    obtain ⟨h₁,h₂⟩ := ht.2.1 x hx
    change δ ≤ η (t,x) ∧ η (t,x) ≤ max d.etaMax δ ∧ |c.factorDrift (t,x)| ≤ _
    rw [hb]
    exact ⟨h₁,h₂.trans (le_max_left _ _),hDrift t (Ioc_subset_Icc_self htT) n x hx⟩
  intro Ω _ μ _ ℱ hcomplete W hW hWc X Y J N hX hY hJ hN hEX hEY hinit hdom
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let κ := volume.restrict (Ioc 0 d.T)
  let E := {z : ℝ × ℝ | d.eta z = η z}
  have hE : MeasurableSet E := measurableSet_eq_fun d.eta_measurable hηm
  have hGen (P M : Ω → C(Icc (0 : ℝ) d.T,ℝ)) (hP : StronglyAdapted ℱ (fun t ξ => P ξ t))
      (hM : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ξ => c.factorDiffusion (t.val,P ξ t))) M)
      (hEq : ∀ᵐ ξ ∂μ, ∀ t, P ξ t = P ξ ⟨0,le_rfl,hT.le⟩+M ξ t+
        ∫ s in Ioc 0 t.val,c.factorDrift (s,P ξ (scalarTimeClamp d.T hT.le s))) :
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
        (d.progressiveRealExtension hT.le (fun t ξ => cη.factorDiffusion (t.val,P ξ t))) M := by
    have hProg (v : ℝ × ℝ → ℝ) (hv : Measurable v) :
        IsStronglyProgressive ℱ (fun t ξ => v (t.val,P ξ t)) := by
      have hProg := hP.isStronglyProgressive_of_continuous (fun ξ => (P ξ).continuous)
      intro t
      exact (hv.comp
        ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          (hProg t).measurable)).stronglyMeasurable
    have hLoc (n : ℕ) :
        ∀ᵐ w : Ω × ℝ ∂μ.prod κ,
          w.2 < (scalarIntervalExit hT.le (-(R n)) (R n) (P w.1)).val →
          (w.2,P w.1 (scalarTimeClamp d.T hT.le w.2)) ∈ E := by
      obtain ⟨_,_,δ,hδ,hδBound⟩ := d.real_factor_zhang_local_bounds h (R n) (hR n).le
      obtain ⟨_,_,_,_,hg⟩ := hη (R n) (hR n)
      exact d.scalar_factor_occupation_ae_before_interval_exit (hT := hT)
        μ ℱ hcomplete W hW hWc P M hP d.eta d.b d.eta_measurable d.b_measurable
        (hProg d.eta d.eta_measurable) (by rwa [hσ] at hM) (by rwa [hb] at hEq)
        (-(R n)) (R n) (by linarith only [hR n])
        d.etaMax (B*Real.exp (R n ^ 2)) (δ^2) d.etaMax_pos.le
        (mul_nonneg hB (Real.exp_pos _).le) (sq_pos_of_pos hδ)
        (fun t ht x hx => ⟨by
          rw [abs_of_pos (d.eta_bounds t ht x).1]
          exact (d.eta_bounds t ht x).2,hDrift t ht n x hx⟩)
        (fun t ht x hx => pow_le_pow_left₀ hδ.le
          (hδBound t (Ioc_subset_Icc_self ht) x (Ioo_subset_Icc_self hx)) 2)
        E hE ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hg).mono
          (fun _ ht => ae_restrict_of_ae ht.1))
    have hTI : ∀ᵐ t ∂κ, t < d.T := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) d.T)] with t ht hn
      exact lt_of_le_of_ne ht.2 hn
    have hInteriorTime : ∀ᵐ w : Ω × ℝ ∂μ.prod κ, w.2 < d.T :=
      Measure.quasiMeasurePreserving_snd.ae hTI
    have hOcc : ∀ᵐ w : Ω × ℝ ∂μ.prod κ,
        (w.2,P w.1 (scalarTimeClamp d.T hT.le w.2)) ∈ E := by
      filter_upwards [(ae_all_iff (μ := μ.prod κ)).mpr hLoc,hInteriorTime] with w hw ht
      obtain ⟨n,hn⟩ := hCover (range (P w.1)) (isCompact_range (P w.1).continuous)
      have hs := scalarIntervalExit_eq_horizon hT.le (-(R n)) (R n) (P w.1) (fun t => hn ⟨t,rfl⟩)
      exact hw n (by rw [hs]; exact ht)
    have hTime : ∀ᵐ w : Ω × ℝ ∂μ.prod κ, w.2 ∈ Ioc 0 d.T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    let L := d.progressiveRealExtension hT.le (fun t ξ => c.factorDiffusion (t.val,P ξ t))
    let L' := d.progressiveRealExtension hT.le (fun t ξ => cη.factorDiffusion (t.val,P ξ t))
    have hm := d.progressiveRealExtension_measurable hT.le ℱ _ (hProg _ c.factorDiffusion_measurable)
    have hm' := d.progressiveRealExtension_measurable hT.le ℱ _ (hProg η hηm)
    have hChange : ∀ᵐ w : Ω × ℝ ∂μ.prod κ, L w.2 w.1 = L' w.2 w.1 := by
      filter_upwards [hOcc,hTime] with w hw ht
      change c.factorDiffusion ((scalarTimeClamp d.T hT.le w.2).val,
        P w.1 (scalarTimeClamp d.T hT.le w.2)) = η ((scalarTimeClamp d.T hT.le w.2).val,
          P w.1 (scalarTimeClamp d.T hT.le w.2))
      rw [hσ,scalarTimeClamp_value d.T hT.le w.2 (Ioc_subset_Icc_self ht)]
      exact hw
    exact hM.congr_integrand_occupation_ae hcomplete hm'
      (Measure.ae_ae_of_ae_prod hChange)
  exact hu μ ℱ hcomplete W hW hWc X Y J N hX hY
    (hGen X J hX hJ hEX) (hGen Y N hY hN hEY) hEX hEY hinit hdom

end LSV.OriginalLSVCoefficientValues
