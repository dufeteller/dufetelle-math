/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyDensityEndpoints
import LSV.StrongExistence.EnergyScalarEntropy

/-! Continuity of the scalar marginal pairings of the real energy
representative, including the original initial density. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace LSV

/-- All fixed continuous price tests retain the closed-interval scalar
marginal of the original energy solution. -/
theorem periodic_energy_marginal_pairing {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)))
    (p : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (hU : ContinuousOn U (Icc 0 T)) (cq : ContinuousOn q (Icc 0 T ×ˢ Icc 0 Lx))
    (cψ : Continuous ψ) (hp : Integrable p (activeRectMeasure T Lx Ly))
    (he : ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p (t,z))
    (hq : (fun tx : ℝ × ℝ => marginal Ly (fun z => p (tx.1,z)) tx.2) =ᵐ[activePriceMeasure T Lx] q) :
    ∀ t ∈ Icc 0 T, (∫ z, U t z*ψ z.1 ∂rectangleMeasure Lx Ly)=∫ x in Icc 0 Lx, q (t,x)*ψ x := by
  let ν := (cellMeasure Lx).prod (cellMeasure Ly)
  let c := ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcf : c ≠ (∞ : ℝ≥0∞) := by dsimp [c]; finiteness
  have hν : ν = c • rectangleMeasure Lx Ly := normalized_rectangle_measure Lx Ly
  haveI (L : ℝ) : IsFiniteMeasure (cellMeasure L) := ⟨by simp [cellMeasure,Measure.smul_apply]; finiteness⟩
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let f := fun z : ℝ × ℝ => ψ z.1
  have cf : Continuous f := cψ.comp continuous_fst
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) cf.continuousOn
  have bF : MemLp f 2 ν := by
    refine MemLp.of_bound cf.aestronglyMeasurable B ?_
    rw [hν]
    exact Measure.ae_smul_measure ((rectangleMeasure_ae_mem Lx Ly).mono hB) _
  let F := bF.toLp f
  let P := fun t => ∫ z, U t z*ψ z.1 ∂rectangleMeasure Lx Ly
  let Q := fun t => ∫ x in Icc 0 Lx, q (t,x)*ψ x
  have eP (t : ℝ) : ⟪F,U t⟫_ℝ = c.toReal*P t := by
    rw [L2.inner_def]
    have H : (∫ z, ⟪F z,U t z⟫_ℝ ∂ν)=∫ z, U t z*f z ∂ν := by
      apply integral_congr_ae
      filter_upwards [bF.coeFn_toLp] with z hz
      change F z=f z at hz
      rw [Real.inner_apply,hz,mul_comm]
    rw [H]
    have he (f : ℝ × ℝ → ℝ) : (∫ z, f z ∂ν)=c.toReal*(∫ z, f z ∂rectangleMeasure Lx Ly) := by
      rw [hν,integral_smul_measure,smul_eq_mul]
    exact he _
  have E : P=fun t => c.toReal⁻¹*⟪F,U t⟫_ℝ := by
    funext t
    rw [eP,← mul_assoc,inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc,hcf⟩),one_mul]
  have cP : ContinuousOn P (Icc 0 T) := by
    rw [E]
    exact ((innerSL ℝ F).continuous.comp_continuousOn hU).const_mul _
  have cQ : ContinuousOn Q (Icc 0 T) :=
    continuousOn_integral_price_interval T Lx hT.le hx.le _ (cq.mul (cψ.comp continuous_snd).continuousOn)
  have heq : P=ᵐ[volume.restrict (Icc 0 T)] Q := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [he,hp.prod_right_ae,Measure.ae_ae_of_ae_prod hq] with t ht ht' hEq
    have H : P t=∫ z, p (t,z)*ψ z.1 ∂rectangleMeasure Lx Ly :=
      integral_congr_ae (ht.mono (fun _ hz => congrArg (·*ψ _) hz))
    rw [H,marginal_test_pair (fun z => p (t,z)) ψ ht' cψ]
    exact integral_congr_ae (hEq.mono (fun _ h => congrArg (·*ψ _) h))
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne heq cP cQ

/-- The conditional entropy at a physical endpoint is the joint
entropy minus the scalar entropy of the same price marginal. -/
theorem periodic_conditional_entropy_eq_difference {Lx Ly : ℝ} (p : ℝ × ℝ → ℝ) (q : ℝ → ℝ)
    (ip : MemLp p 2 (rectangleMeasure Lx Ly)) (hp : 0 ≤ᵐ[rectangleMeasure Lx Ly] p)
    (cq : Continuous q) (hq : ∀ x, 0<q x)
    (hm : (∫ z, p z*Real.log (q z.1) ∂rectangleMeasure Lx Ly) =
      ∫ x in Icc 0 Lx, q x*Real.log (q x)) :
    (∫ z, p z*Real.log (p z/q z.1) ∂rectangleMeasure Lx Ly) =
      (∫ z, p z*Real.log (p z) ∂rectangleMeasure Lx Ly) -
        ∫ x in Icc 0 Lx, q x*Real.log (q x) := by
  let f := fun z : ℝ × ℝ => Real.log (q z.1)
  have cf : Continuous f := (cq.log (fun x => (hq x).ne')).comp continuous_fst
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 Lx ×ˢ Icc 0 Ly) cf.continuousOn
  have i : Integrable (fun z => p z*f z) (rectangleMeasure Lx Ly) :=
    (ip.integrable (by norm_num)).mul_bdd cf.aestronglyMeasurable ((rectangleMeasure_ae_mem Lx Ly).mono hB)
  have he : (∫ z, p z*Real.log (p z/q z.1) ∂rectangleMeasure Lx Ly) =
      ∫ z, p z*Real.log (p z)-p z*f z ∂rectangleMeasure Lx Ly := by
    apply integral_congr_ae
    filter_upwards [hp] with z hz
    change 0 ≤ p z at hz
    rcases hz.eq_or_lt with hz | hz
    · simp [← hz]
    · rw [Real.log_div hz.ne' (hq z.1).ne']
      dsimp only [f]
      ring
  rw [he,integral_sub (integrable_energyEntropy_density_log p ip hp) i,hm]

/-- Subtracting the exact scalar entropy balance gives the conditional
entropy balance with the same marginal, including the initial term. -/
theorem ClassicalPeriodicScalarDensity.conditional_entropy_subtraction
    {S : SmoothPeriodicScalarInput} (Q : ClassicalPeriodicScalarDensity S) {Ly : ℝ}
    (hy : 0 < Ly) (U : ℝ → Lp ℝ 2 ((cellMeasure S.L).prod (cellMeasure Ly)))
    (p : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ) (D : ℝ → ℝ)
    (hU : ContinuousOn U (Icc 0 S.T))
    (i₀ : MemLp p₀ 2 (rectangleMeasure S.L Ly)) (n₀ : 0 ≤ᵐ[rectangleMeasure S.L Ly] p₀)
    (h₀ : (U 0 : ℝ × ℝ → ℝ) =ᵐ[rectangleMeasure S.L Ly] p₀)
    (ip : Integrable p (activeRectMeasure S.T S.L Ly)) (np : 0 ≤ᵐ[activeRectMeasure S.T S.L Ly] p)
    (hr : ∀ᵐ t ∂activeTimeMeasure S.T, ∀ᵐ z ∂rectangleMeasure S.L Ly, U t z=p (t,z))
    (hq : (fun tx : ℝ × ℝ => marginal Ly (fun z => p (tx.1,z)) tx.2) =ᵐ[activePriceMeasure S.T S.L] Q.jet 0)
    (hmass : ∀ᵐ t ∂activeTimeMeasure S.T, (∫ z, p (t,z) ∂rectangleMeasure S.L Ly)=
      ∫ z, p₀ z ∂rectangleMeasure S.L Ly)
    (hE : ∀ t ∈ Icc 0 S.T,
      (∫ z, U t z*Real.log (U t z) ∂rectangleMeasure S.L Ly)-
        (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure S.L Ly)=D t)
    (t : ℝ) (ht : t∈Icc 0 S.T) :
    (∫ z, U t z*Real.log (U t z/Q.jet 0 (t,z.1)) ∂rectangleMeasure S.L Ly)-
      (∫ z, p₀ z*Real.log (p₀ z/Q.jet 0 (0,z.1)) ∂rectangleMeasure S.L Ly) =
      D t-(∫ r in 0..t, ∫ x in Icc 0 S.L,
        ((partialY (partialY S.a) (r,x)+partialY S.a (r,x))*Q.jet 0 (r,x)-
          S.a (r,x)*Q.jet 1 (r,x)^2/Q.jet 0 (r,x))/2) := by
  have ends := periodic_energy_density_endpoints S.hT S.hL hy U p _ hU np hr hmass
  have ht₀ : (0:ℝ)∈Icc 0 S.T := ⟨le_rfl,S.hT.le⟩
  have hp (s : ℝ) (hs : s∈Icc 0 S.T) :
      (∫ z, U s z*Real.log (Q.jet 0 (s,z.1)) ∂rectangleMeasure S.L Ly) =
        ∫ x in Icc 0 S.L, Q.jet 0 (s,x)*Real.log (Q.jet 0 (s,x)) :=
    periodic_energy_marginal_pairing S.hT S.hL hy U p (Q.jet 0) _
      hU (Q.continuous 0).continuousOn
      (((Q.continuous 0).comp (continuous_const.prodMk continuous_id)).log
        (fun x => (Q.positive s hs x).ne')) ip hr hq s hs
  have hp₀ : (∫ z, p₀ z*Real.log (Q.jet 0 (0,z.1)) ∂rectangleMeasure S.L Ly) =
      ∫ x in Icc 0 S.L, Q.jet 0 (0,x)*Real.log (Q.jet 0 (0,x)) :=
    (integral_congr_ae (h₀.mono (fun z hn => congrArg (·*Real.log (Q.jet 0 (0,z.1))) hn.symm))).trans (hp 0 ht₀)
  have e := periodic_conditional_entropy_eq_difference (U t) (fun x => Q.jet 0 (t,x)) (ends t ht).1
    (ends t ht).2.1 ((Q.continuous 0).comp (continuous_const.prodMk continuous_id)) (Q.positive t ht) (hp t ht)
  have e₀ := periodic_conditional_entropy_eq_difference p₀ (fun x => Q.jet 0 (0,x)) i₀
    n₀ ((Q.continuous 0).comp (continuous_const.prodMk continuous_id)) (Q.positive 0 ht₀) hp₀
  rw [e,e₀]
  have h := Q.entropy_balance t ht
  dsimp only at h
  linarith only [hE t ht,h]

end LSV
