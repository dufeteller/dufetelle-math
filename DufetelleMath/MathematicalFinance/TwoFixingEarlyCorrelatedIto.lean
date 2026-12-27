/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DeterministicItoGaussianReserves
import DufetelleMath.MathematicalFinance.TwoFixingGaussianConditionalLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The centred early-correlated Itô construction for the two-fixing
structural sensitivity test. -/

open MeasureTheory ProbabilityTheory Set
open LSV
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DufetelleMath.MathematicalFinance

/-- Two deterministic Itô histories on the same unit-clock driver
have covariance given by the shared prefix of their integrands. -/
theorem deterministicIto_covariance_of_le
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    {W J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) {F G : ℝ → ℝ}
    (hJ : Martingale J ℱ μ) (hK : Martingale K ℱ μ)
    (hJI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => F s) J)
    (hKI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => G s) K)
    {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t) :
    cov[J s,K t; μ] = ∫ r in Ioc (0 : ℝ) s.val,F r*G r := by
  let z : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hZero : J z =ᵐ[μ] 0 := finiteEnergyIto_initial_zero (hT := hT) hJI hW hQ hW₂
  have hMean := hJ.setIntegral_eq (show z ≤ s from s.2.1) (s := univ) MeasurableSet.univ
  rw [Measure.restrict_univ,integral_congr_ae hZero] at hMean
  simp only [Pi.zero_apply,integral_zero] at hMean
  rw [covariance_eq_sub (hJI.integral_memLp s) (hKI.integral_memLp t),hMean.symm,zero_mul,sub_zero]
  have hPair := integral_martingale_mul_measurable_at hK hst (hJ.stronglyMeasurable s)
    (hJI.integral_memLp s) (hKI.integral_memLp t)
  simp_rw [mul_comm (K _ _) (J _ _)] at hPair
  change (∫ ω,J s ω*K t ω ∂μ) = _
  rw [hPair,hJI.covariance_identity (hT := hT) hKI hW hQ hW₂ s,
    integral_const,probReal_univ,one_smul]

/-- The covariance data after the early correlation window, calculated
from the price and correlated-factor components on their common Itô
driver. Deterministic drifts and independent factor noise can be added
after this calculation. -/
theorem twoFixing_early_Ito_covariances
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    {W J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) {a₀ σ δ : ℝ} (ha₀ : 0 < a₀) {ρ : ℝ → ℝ}
    (hρ : ∀ r, δ < r → ρ r = 0)
    (hJ : Martingale J ℱ μ) (hK : Martingale K ℱ μ)
    (hJI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun _ _ => Real.sqrt a₀) J)
    (hKI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => σ*ρ r) K)
    {s t : Icc (0 : ℝ) d.T} (hδ : δ ≤ s.val) (hst : s ≤ t) :
    let R := ∫ r in Ioc (0 : ℝ) δ, ρ r
    Var[J s; μ] = a₀*s.val ∧ Var[J t; μ] = a₀*t.val ∧
      cov[J s,J t; μ] = a₀*s.val ∧
      cov[J s,K t; μ] = Real.sqrt a₀*σ*R ∧ cov[K t,J t; μ] = Real.sqrt a₀*σ*R := by
  intro R
  have hCovP {u v : Icc (0 : ℝ) d.T} (huv : u ≤ v) :
      cov[J u,J v; μ] = a₀*u.val := by
    rw [deterministicIto_covariance_of_le d hT μ ℱ hW hQ hW₂ hJ hJ hJI hJI huv]
    simp [Real.mul_self_sqrt ha₀.le,Measure.real,Real.volume_Ioc,
      ENNReal.toReal_ofReal u.2.1,mul_comm]
  have hCovF {u v : Icc (0 : ℝ) d.T} (huv : u ≤ v) (huδ : δ ≤ u.val) :
      cov[J u,K v; μ] = Real.sqrt a₀*σ*R := by
    rw [deterministicIto_covariance_of_le d hT μ ℱ hW hQ hW₂ hJ hK hJI hKI huv]
    simp_rw [← mul_assoc]
    rw [integral_const_mul]
    congr 1
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right huδ) fun r hr => hρ r (lt_of_not_ge fun h => hr.2 ⟨hr.1.1,h⟩)
  refine ⟨?_,?_,hCovP hst,hCovF hst hδ,?_⟩
  · rw [← covariance_self (hJI.integral_memLp s).aemeasurable]
    exact hCovP le_rfl
  · rw [← covariance_self (hJI.integral_memLp t).aemeasurable]
    exact hCovP le_rfl
  · exact (covariance_comm _ _).trans (hCovF le_rfl (hδ.trans hst))

/-- A Gaussian process gives a joint Gaussian law for any three of its
coordinates, including repeated coordinates. -/
theorem twoFixing_gaussianLaw_three_evaluations
    {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {W : T → Ω → ℝ}
    (hW : IsGaussianProcess W μ) (t s r : T) :
    HasGaussianLaw (fun ω => (W t ω,(W s ω,W r ω))) μ := by
  classical
  let I : Finset T := {t,s,r}
  let i : I := ⟨t,by simp [I]⟩
  let j : I := ⟨s,by simp [I]⟩
  let k : I := ⟨r,by simp [I]⟩
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k))
  exact (hW.hasGaussianLaw I).map L

/-- Adding a Gaussian factor component on the independent coordinate of
a product space preserves the joint Gaussian law and leaves the two
price–factor cross covariances unchanged. -/
theorem twoFixing_add_independentGaussian_factor
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z X Y : Ω → ℝ} {N : Ω' → ℝ}
    (h : HasGaussianLaw (fun ω => (Z ω,(X ω,Y ω))) μ) (hN : HasGaussianLaw N ν)
    (hm : Measurable (fun ω => (Z ω,(X ω,Y ω)))) (hn : Measurable N) :
    let Z' := fun p : Ω × Ω' => Z p.1
    let X' := fun p : Ω × Ω' => X p.1
    let Y' := fun p : Ω × Ω' => Y p.1+N p.2
    HasGaussianLaw (fun p => (Z' p,(X' p,Y' p))) (μ.prod ν) ∧
      Var[X'; μ.prod ν] = Var[X; μ] ∧ Var[Z'; μ.prod ν] = Var[Z; μ] ∧
      cov[X',Z'; μ.prod ν] = cov[X,Z; μ] ∧
      cov[X',Y'; μ.prod ν] = cov[X,Y; μ] ∧ cov[Y',Z'; μ.prod ν] = cov[Y,Z; μ] := by
  intro Z' X' Y'
  let A := ℝ × ℝ × ℝ
  let triplet : Ω → A := fun ω => (Z ω,(X ω,Y ω))
  have := h.isGaussian_map
  have := hN.isGaussian_map
  let G₀ := fun p : Ω × Ω' => (triplet p.1,N p.2)
  have hg₀ : HasGaussianLaw G₀ (μ.prod ν) := by
    have he : (μ.prod ν).map G₀ = (μ.map triplet).prod (ν.map N) :=
      (Measure.map_prod_map μ ν hm hn).symm
    refine ⟨(hm.comp measurable_fst).aemeasurable.prodMk (hn.comp measurable_snd).aemeasurable,?_⟩
    rw [he]
    infer_instance
  let L : (A × ℝ) →L[ℝ] A :=
    (ContinuousLinearMap.fst ℝ A ℝ) +
      (ContinuousLinearMap.snd ℝ A ℝ).smulRight ((0,(0,1)) : A)
  have hG : HasGaussianLaw (fun p => (Z' p,(X' p,Y' p))) (μ.prod ν) := by
    apply (hg₀.map L).congr
    exact ae_of_all _ fun p => by
      simp [L,G₀,triplet,Z',X',Y']
      change (Z p.1 + 0, X p.1 + 0, Y p.1 + N p.2) =
        (Z p.1, X p.1, Y p.1+N p.2)
      simp
  have hX₂ := h.snd.fst.memLp_two
  have hY₂ := h.snd.snd.memLp_two
  have hZ₂ := h.fst.memLp_two
  have hN₂ := hN.memLp_two
  have hCov {F G : Ω → ℝ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) :
      cov[F ∘ Prod.fst,G ∘ Prod.fst; μ.prod ν] = cov[F,G; μ] := by
    have hm := measurePreserving_fst (μ := μ) (ν := ν)
    have hF' : AEStronglyMeasurable F ((μ.prod ν).map Prod.fst) := hm.map_eq.symm ▸ hF
    have hG' : AEStronglyMeasurable G ((μ.prod ν).map Prod.fst) := hm.map_eq.symm ▸ hG
    rw [← covariance_map hF' hG' hm.measurable.aemeasurable,hm.map_eq]
  refine ⟨hG,?_,?_,hCov hX₂.aestronglyMeasurable hZ₂.aestronglyMeasurable,?_,?_⟩
  · exact measurePreserving_fst.variance_fun_comp hX₂.aemeasurable
  · exact measurePreserving_fst.variance_fun_comp hZ₂.aemeasurable
  · change cov[fun p => X p.1,(fun p => Y p.1) + (fun p => N p.2); μ.prod ν] = _
    rw [covariance_add_right (hX₂.comp_fst ν) (hY₂.comp_fst ν) (hN₂.comp_snd μ),
      covariance_fst_snd_prod hX₂ hN₂,add_zero]
    exact hCov hX₂.aestronglyMeasurable hY₂.aestronglyMeasurable
  · change cov[(fun p => Y p.1) + (fun p => N p.2),fun p => Z p.1; μ.prod ν] = _
    rw [covariance_comm, covariance_add_right (hZ₂.comp_fst ν) (hY₂.comp_fst ν) (hN₂.comp_snd μ),
      covariance_fst_snd_prod hZ₂ hN₂,add_zero,covariance_comm Y Z]
    exact hCov hZ₂.aestronglyMeasurable hY₂.aestronglyMeasurable

/-- On a product space carrying the common price driver and the
independent factor component, the early correlated Itô construction
has positive two-fixing covariance under the actual conditional law. -/
theorem twoFixing_condDistrib_covariance_pos_of_early_Ito
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    {W J K : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    {a₀ σ δ : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) {ρ : ℝ → ℝ}
    (hρ : ∀ r, δ < r → ρ r = 0) (hR : 0 < ∫ r in Ioc (0 : ℝ) δ, ρ r)
    (hJ : Martingale J ℱ μ) (hK : Martingale K ℱ μ)
    (hJI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun _ _ => Real.sqrt a₀) J)
    (hKI : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => σ*ρ r) K)
    (hGauss : IsGaussianProcess (fun p : Bool × Icc (0 : ℝ) d.T =>
      if p.1 then J p.2 else K p.2) μ)
    {s t : Icc (0 : ℝ) d.T} (hs : 0 < s.val) (hδ : δ ≤ s.val) (hst : s < t)
    {N : Ω' → ℝ} (hN : HasGaussianLaw N ν) (hNm : Measurable N)
    {g b : ℝ → ℝ} (hg : StrictMono g) (hb : StrictMono b) {G B : ℝ}
    (hG : ∀ x, |g x| ≤ G) (hB : ∀ x, |b x| ≤ B) :
    let Z := fun p : Ω × Ω' => J t p.1
    let X := fun p : Ω × Ω' => J s p.1
    let Y := fun p : Ω × Ω' => K t p.1 + N p.2
    ∀ᵐ z ∂(μ.prod ν).map Z, 0 <
      cov[g ∘ Prod.fst,b ∘ Prod.snd; condDistrib (fun p => (X p,Y p)) Z (μ.prod ν) z] := by
  intro Z X Y
  have hGauss₀ : HasGaussianLaw (fun ω => (J t ω,J s ω,K t ω)) μ := by
    simpa using twoFixing_gaussianLaw_three_evaluations μ hGauss (true,t) (true,s) (false,t)
  have hJM (r : Icc (0 : ℝ) d.T) : Measurable (J r) :=
    ((hJ.stronglyMeasurable r).mono (ℱ.le r)).measurable
  have hKM (r : Icc (0 : ℝ) d.T) : Measurable (K r) :=
    ((hK.stronglyMeasurable r).mono (ℱ.le r)).measurable
  obtain ⟨hP,hXv,hZv,hXZ,hXY,hYZ⟩ := twoFixing_add_independentGaussian_factor μ ν hGauss₀ hN
    ((hJM t).prodMk ((hJM s).prodMk (hKM t))) hNm
  obtain ⟨hXv₀,hZv₀,hXZ₀,hXY₀,hYZ₀⟩ := twoFixing_early_Ito_covariances d hT μ ℱ
    hW hQ hW₂ ha₀ hρ hJ hK hJI hKI hδ hst.le
  exact twoFixing_condDistrib_covariance_pos_of_early_moments (μ.prod ν)
    hP ha₀ hσ hs hst hR (hXv.trans hXv₀) (hZv.trans hZv₀)
    (hXZ.trans hXZ₀) (hXY.trans hXY₀) (hYZ.trans hYZ₀) hg hb hG hB

/-- Construct the Gaussian price and factor histories of the centred
two-fixing test on two independent copies of the unit-clock driver. -/
theorem exists_twoFixing_earlyCorrelated_Ito_centre
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    {a₀ σ δ : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hδT : δ < d.T)
    (ρ : ℝ → ℝ) (hρm : Measurable ρ) (hρB : ∀ r, |ρ r| ≤ 1)
    (hρ : ∀ r, δ < r → ρ r = 0) (hR : 0 < ∫ r in Ioc (0 : ℝ) δ, ρ r) :
    let I := Icc (0 : ℝ) d.T
    let ρ₀ := fun r => ρ (scalarTimeClamp d.T hT.le r).val
    ∃ J K L : I → Ω → ℝ,
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun _ _ => Real.sqrt a₀) J ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => σ*ρ₀ r) K ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun r _ => σ*Real.sqrt (1-(ρ₀ r)^2)) L ∧
      (∀ᵐ ω ∂μ, Continuous (J · ω) ∧ Continuous (K · ω) ∧ Continuous (L · ω)) ∧
      ∀ {s t : I}, 0 < s.val → δ ≤ s.val → s < t →
        ∀ {g b : ℝ → ℝ}, StrictMono g → StrictMono b → ∀ {G B : ℝ},
        (∀ x, |g x| ≤ G) → (∀ x, |b x| ≤ B) →
        let Z := fun p : Ω × Ω => J t p.1
        let X := fun p : Ω × Ω => J s p.1
        let Y := fun p : Ω × Ω => K t p.1+L t p.2
        ∀ᵐ z ∂(μ.prod μ).map Z,
          0 < cov[g ∘ Prod.fst,b ∘ Prod.snd; condDistrib (fun p => (X p,Y p)) Z (μ.prod μ) z] := by
  intro I ρ₀
  let f : Option Bool → I → ℝ
    | some true, _ => Real.sqrt a₀
    | some false, r => σ*ρ r.val
    | none, r => σ*Real.sqrt (1-(ρ r.val)^2)
  have hm (e : Option Bool) : Measurable (f e) := by
    rcases e with _ | e
    · exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub ((hρm.comp measurable_subtype_coe).pow_const _)))
    · cases e
      · exact measurable_const.mul (hρm.comp measurable_subtype_coe)
      · exact measurable_const
  let C := max (Real.sqrt a₀) σ
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hBound (e : Option Bool) (r : I) : |f e r| ≤ C := by
    rcases e with _ | e
    · change |σ*Real.sqrt (1-(ρ r.val)^2)| ≤ C
      rw [abs_of_nonneg (by positivity)]
      have h := Real.sqrt_le_sqrt (show 1-(ρ r.val)^2 ≤ 1 by nlinarith)
      rw [Real.sqrt_one] at h
      exact ((mul_le_mul_of_nonneg_left h hσ.le).trans (by simp)).trans (le_max_right _ _)
    · cases e
      · change |σ*ρ r.val| ≤ C
        rw [abs_mul,abs_of_pos hσ]
        exact ((mul_le_mul_of_nonneg_left (hρB _) hσ.le).trans (by simp)).trans (le_max_right _ _)
      · change |Real.sqrt a₀| ≤ C
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_max_left _ _
  obtain ⟨A,hA,hAG⟩ := d.exists_deterministic_Ito_gaussian_continuous_process hT μ ℱ W
    hW hQ hWg hWc f hm (fun _ => C) (fun _ => hC) hBound
  let J := A (some true)
  let K := A (some false)
  let L := A none
  have hJI := (hA (some true)).2.2.toFiniteEnergy (hA (some true)).1.stronglyAdapted
  have hKI := (hA (some false)).2.2.toFiniteEnergy (hA (some false)).1.stronglyAdapted
  have hLI := (hA none).2.2.toFiniteEnergy (hA none).1.stronglyAdapted
  have hStop (r : ℝ) (hr : δ < r) : ρ₀ r = 0 := by
    apply hρ
    change δ < max 0 (min d.T r)
    exact (lt_min hδT hr).trans_le (le_max_right _ _)
  have hIntEq : (∫ r in Ioc (0 : ℝ) δ, ρ₀ r) = ∫ r in Ioc (0 : ℝ) δ, ρ r := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only [ρ₀]
    rw [scalarTimeClamp_value d.T hT.le r ⟨hr.1.le,hr.2.trans hδT.le⟩]
  have hR₀ := hIntEq.symm ▸ hR
  have hG (e : Bool × I) : (if e.1 then J e.2 else K e.2) = A (some e.1) e.2 := by
    cases e.1 <;> rfl
  have hGaussian : IsGaussianProcess (fun e : Bool × I => if e.1 then J e.2 else K e.2) μ :=
    (hAG.comp_right (fun e : Bool × I => (some e.1,e.2))).congr
      (fun e => ae_of_all _ fun ω => congrFun (hG e).symm ω)
  refine ⟨J,K,L,hJI,hKI,hLI,?_,?_⟩
  · filter_upwards [(hA (some true)).2.1,(hA (some false)).2.1,(hA none).2.1] with ω h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · intro s t hs hδ hst g b hg hb G B hG hB
    exact twoFixing_condDistrib_covariance_pos_of_early_Ito d hT μ μ ℱ hW hQ
      (fun r => (hWg.hasGaussianLaw_eval r).memLp_two)
      ha₀ hσ hStop hR₀ (hA (some true)).1 (hA (some false)).1 hJI hKI hGaussian
      hs hδ hst (hAG.hasGaussianLaw_eval (none,t))
      (((hA none).1.stronglyMeasurable t).mono (ℱ.le t)).measurable hg hb hG hB

/-- In a tested marked-response formula, a nonnegative cutoff of
positive mass supported where the propagated generator is positive
preserves the strict sign of the conditional covariance. -/
theorem twoFixing_integral_markedCovariance_pos
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {χ P C : X → ℝ} (hχ : ∀ x, 0 ≤ χ x)
    (hPos : 0 < μ (Function.support χ))
    (hP : ∀ x, 0 < χ x → 0 < P x) (hC : ∀ᵐ x ∂μ, 0 < C x)
    (hInt : Integrable (fun x => χ x*P x*C x) μ) :
    0 < ∫ x, χ x*P x*C x ∂μ := by
  have hprod : ∀ᵐ x ∂μ, χ x ≠ 0 → 0 < χ x*P x*C x := by
    filter_upwards [hC] with x hx hne
    have hχx := lt_of_le_of_ne (hχ x) hne.symm
    exact mul_pos (mul_pos hχx (hP x hχx)) hx
  have hNonneg : 0 ≤ᵐ[μ] fun x => χ x*P x*C x := by
    filter_upwards [hprod] with x hx
    by_cases h : χ x = 0
    · simp [h]
    · exact (hx h).le
  apply (integral_pos_iff_support_of_nonneg_ae hNonneg hInt).2
  refine hPos.trans_le (measure_mono_ae ?_)
  exact hprod.mono fun x hx hs => (hx hs).ne'

end DufetelleMath.MathematicalFinance
