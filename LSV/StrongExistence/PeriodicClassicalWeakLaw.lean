/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalCalibration

/-! The canonical comparator law on paths solves the original periodic
stochastic equations. Its moment and one-time laws are those of the density. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}

/-- The periodic price and factor equations use precisely the drift,
volatility and correlation of the frozen planar generator. -/
theorem comparatorField_lift
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    (c : ClassicalComparatorTorusCoefficients p hT.le) (t : ℝ) (z : ℝ × ℝ) :
    let G := p.comparatorField hT hx hy perX perY hd hj
    let C := torusFixedMomentLogPrice c.a c.M c.v c.a_measurable c.M_measurable c.v_measurable
    let Z := rectangularTorusPoint Lx Ly z
    G.drift 0 (t,z) = C.drift (t,Z) ∧ G.drift 1 (t,z) = c.b (t,Z.2) ∧
    Real.sqrt (G.covariance 0 (t,z)) = C.diffusion₁ (t,Z) ∧
    Real.sqrt (G.covariance 2 (t,z)) = c.η (t,Z.2) ∧
    planarCovarianceCorrelation G (t,z) = c.ρ (t,Z) := by
  intro G C Z
  let s := (scalarTimeClamp T hT.le t).val
  have hs : s ∈ Icc 0 T := (scalarTimeClamp T hT.le t).2
  let M := classicalConditionalMoment (d s).Ly (fun w => p.density (s,w)) (d s).V z.1
  let V := (d s).a z.1*(d s).V z
  have hM : 0 < M := by
    have H := (p.conditionalMoment_fixed_regular hT hx hy perX perY hd hj).2.2.1 s hs z.1
    change 0 < classicalConditionalMoment (d s).Ly (fun w => p.density (s,w)) (d s).V z.1
    rw [perY s hs]
    exact H
  have hV : 0 < V := mul_pos ((d s).pa _) ((d s).pV _)
  have heA : c.a (t,Z.1) = (d s).a z.1 := c.a_lift t z.1
  have heM : c.M (t,Z.1) = M := by
    change c.M (t,(z.1 : AddCircle Lx)) =
      classicalConditionalMoment (d s).Ly (fun w => p.density (s,w)) (d s).V z.1
    rw [c.M_lift t z.1]
    exact congrArg (fun L => classicalConditionalMoment L (fun w => p.density (s,w)) (d s).V z.1)
      (perY s hs).symm
  have heV : c.v (t,Z) = (d s).V z := c.v_lift t z
  have heη : c.η (t,Z.2) = (d s).eta z.2 := c.eta_lift t z.2
  have heρ : c.ρ (t,Z) = (d s).rho z := c.rho_lift t z
  have hC : G.covariance 0 (t,z) = V/M := rfl
  have hE : G.covariance 2 (t,z) = ((d s).eta z.2)^2 := rfl
  have hR : G.covariance 1 (t,z) =
      (d s).rho z*(d s).eta z.2*Real.sqrt V/Real.sqrt M := rfl
  refine ⟨?_,(c.b_lift t z.2).symm,?_,?_,?_⟩
  · change -(V/M)/2 = -(c.a (t,Z.1)*c.v (t,Z)/c.M (t,Z.1))/2
    rw [heA,heV,heM]
  · change Real.sqrt (G.covariance 0 (t,z)) = Real.sqrt (c.a (t,Z.1)*c.v (t,Z)/c.M (t,Z.1))
    rw [hC,heA,heV,heM]
  · rw [hE,Real.sqrt_sq ((d s).peta z.2).le,heη]
  · unfold planarCovarianceCorrelation
    rw [hC,hE,hR,heρ,Real.sqrt_sq ((d s).peta z.2).le,Real.sqrt_div hV.le]
    have h₀ := (Real.sqrt_pos.mpr hV).ne'
    have h₁ := (Real.sqrt_pos.mpr hM).ne'
    have h₂ := ((d s).peta z.2).ne'
    field_simp

/-- The selected torus law is driven by independent Brownian coordinates
after the price-first rotation, and is calibrated by the same moment. -/
def HasComparatorTorusEquation {p : ClassicalCalibratedPeriodicSolution d T Lx Ly} (hT : 0 < T)
    (c : ClassicalComparatorTorusCoefficients p hT.le) (P : ProbabilityMeasure (VectorPath T)) : Prop :=
  let D := horizonRecord T
  let X := torusPathProjection Lx Ly
  let μ := (P : Measure (VectorPath T))
  let ℱ := relativeCompletedFiltration μ (relativeCompletedFiltration μ (planarNaturalPathFiltration T))
  ∃ W : VectorPath T → VectorPath T,
    FiniteHorizonBrownian T hT.le μ ℱ (fun t w => (W w t).1) ∧
    FiniteHorizonBrownian T hT.le μ ℱ (fun t w => (W w t).2) ∧
    (∀ (s t : Icc (0 : ℝ) T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
      HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
    D.HasTorusTwoDriverCoordinate hT.le
      (torusFixedMomentLogPrice c.a c.M c.v c.a_measurable c.M_measurable c.v_measurable)
      Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2) ∧
    D.HasTorusTwoDriverCoordinate hT.le
      (torusFixedMomentFactor c.b c.η c.ρ c.b_measurable c.eta_measurable c.rho_measurable)
      Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2) ∧
    HasTorusConditionalPriceCalibration hT.le μ X c.M c.v

set_option maxHeartbeats 4500000 in
/-- Superposition of a positive classical comparator gives a calibrated
weak law on the same torus, with all prescribed one-time distributions. -/
theorem exists_comparator_torus_equation
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) [hx : Fact (0 < Lx)] [hy : Fact (0 < Ly)]
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax) :
    let c := p.comparatorTorusCoefficients hT perX perY hd hj
    ∃ P : ProbabilityMeasure (VectorPath T),
      (∀ t : Icc (0 : ℝ) T, P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
        (p.cellLaw t.val t.2).map (rectangularTorusPoint Lx Ly)) ∧
      HasComparatorTorusEquation hT c P := by
  intro c
  obtain ⟨P,_,hlaw,hS⟩ := p.exists_comparator_brownian_sde hT hx.out hy.out perX perY hd hj hρmax hρ
  obtain ⟨A,B,J,K,hA,hB,hAB,hJ,hK,hE⟩ := hS
  let D := horizonRecord T
  let X := torusPathProjection (T := T) Lx Ly
  let G := p.comparatorField hT hx.out hy.out perX perY hd hj
  let μ := (P : Measure (VectorPath T))
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration T)
  let C := torusFixedMomentLogPrice c.a c.M c.v c.a_measurable c.M_measurable c.v_measurable
  have he (t : ℝ) (z : ℝ × ℝ) := p.comparatorField_lift hT hx.out hy.out perX perY hd hj c t z
  have hX (t : Icc (0 : ℝ) T) : Measurable[ℱ t] (fun w => X w t) := by
    have H : Measurable[planarNaturalPathFiltration T t] (fun w : VectorPath T => w t) :=
      (Filtration.stronglyAdapted_natural
        (u := fun s (w : VectorPath T) => w s)
        (fun s => (by fun_prop : Continuous (fun w : VectorPath T => w s)).stronglyMeasurable) t).measurable
    exact ((rectangularTorusPoint_continuous Lx Ly).measurable.comp H).mono
      (le_relativeCompletedFiltration μ (planarNaturalPathFiltration T) t) le_rfl
  have hCor (t : Icc (0 : ℝ) T) (w : VectorPath T) :
      planarPathCoefficientIntegral (planarCovarianceCorrelation G) T hT.le t.val w =
      D.bracketDensityPrimitive (D.progressiveRealExtension hT.le (fun s z => c.ρ (s.val,X z s))) t w := by
    let r := fun z : ℝ × (ℝ × ℝ) => c.ρ (z.1,rectangularTorusPoint Lx Ly z.2)
    have H : planarCovarianceCorrelation G = r := funext (fun z => (he z.1 z.2).2.2.2.2)
    rw [H]
    exact D.planar_primitive_eq_bracket hT.le r t w
  have hAB' : Martingale (fun t w => A w t*B w t -
      D.bracketDensityPrimitive (D.progressiveRealExtension hT.le (fun s z => c.ρ (s.val,X z s))) t w) ℱ μ := by
    have H : (fun t w => A w t*B w t -
        D.bracketDensityPrimitive (D.progressiveRealExtension hT.le (fun s z => c.ρ (s.val,X z s))) t w) =
        fun (t : Icc (0 : ℝ) T) w => A w t*B w t -
          planarPathCoefficientIntegral (planarCovarianceCorrelation G) T hT.le t.val w := by
      funext t w
      exact congrArg (fun r => A w t*B w t-r) (hCor t w).symm
    rw [H]
    exact hAB
  let U := D.progressiveRealExtension hT.le (fun t w => C.diffusion₁ (t.val,X w t))
  let V := D.progressiveRealExtension hT.le (fun t w => c.η (t.val,(X w t).2))
  have hs : Measurable (fun z : ℝ × VectorPath T => X z.2 (scalarTimeClamp T hT.le z.1)) := by
    change Measurable (fun z : ℝ × VectorPath T =>
      rectangularTorusPoint Lx Ly (z.2 (scalarTimeClamp T hT.le z.1)))
    exact (rectangularTorusPoint_continuous Lx Ly).measurable.comp (by fun_prop)
  have ht : Measurable (fun z : ℝ × VectorPath T => (scalarTimeClamp T hT.le z.1).val) :=
    (continuous_subtype_val.comp (scalarTimeClamp T hT.le).continuous).measurable.comp measurable_fst
  have hU : Measurable (fun z : ℝ × VectorPath T => U z.1 z.2) :=
    C.diffusion₁_measurable.comp (ht.prodMk hs)
  have hV : Measurable (fun z : ℝ × VectorPath T => V z.1 z.2) :=
    c.eta_measurable.comp (ht.prodMk hs.snd)
  have hJ' := hJ.congr_integrand_time_ae hU (fun w => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    change Real.sqrt (G.covariance 0 (s,w (scalarTimeClamp T hT.le s))) =
      C.diffusion₁ ((scalarTimeClamp T hT.le s).val,X w (scalarTimeClamp T hT.le s))
    rw [scalarTimeClamp_value T hT.le s (Ioc_subset_Icc_self hst)]
    exact (he s _).2.2.1)
  have hK' := hK.congr_integrand_time_ae hV (fun w => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    change Real.sqrt (G.covariance 2 (s,w (scalarTimeClamp T hT.le s))) =
      c.η ((scalarTimeClamp T hT.le s).val,(X w (scalarTimeClamp T hT.le s)).2)
    rw [scalarTimeClamp_value T hT.le s (Ioc_subset_Icc_self hst)]
    exact (he s _).2.2.2.1)
  have hEq : ∀ᵐ w ∂μ, ∀ t,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + (J w t : AddCircle Lx) +
        (↑(∫ s in Ioc 0 t.val,C.drift (s,X w (scalarTimeClamp T hT.le s))) : AddCircle Lx) ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 + (K w t : AddCircle Ly) +
        (↑(∫ s in Ioc 0 t.val,c.b (s,(X w (scalarTimeClamp T hT.le s)).2)) : AddCircle Ly) := by
    filter_upwards [hE] with w hw t
    have h₀ : planarPathCoefficientIntegral (G.drift 0) T hT.le t.val w =
        ∫ s in Ioc 0 t.val,C.drift (s,X w (scalarTimeClamp T hT.le s)) :=
      integral_congr_ae (ae_of_all _ (fun s => (he s _).1))
    have h₁ : planarPathCoefficientIntegral (G.drift 1) T hT.le t.val w =
        ∫ s in Ioc 0 t.val,c.b (s,(X w (scalarTimeClamp T hT.le s)).2) :=
      integral_congr_ae (ae_of_all _ (fun s => (he s _).2.1))
    have hp : (w t).1 = (w ⟨0,le_rfl,hT.le⟩).1+
        planarPathCoefficientIntegral (G.drift 0) T hT.le t.val w+J w t := congrArg Prod.fst (hw t)
    have hf : (w t).2 = (w ⟨0,le_rfl,hT.le⟩).2+
        planarPathCoefficientIntegral (G.drift 1) T hT.le t.val w+K w t := congrArg Prod.snd (hw t)
    rw [h₀] at hp
    rw [h₁] at hf
    constructor
    · change ((w t).1 : AddCircle Lx) = _
      rw [hp,AddCircle.coe_add,AddCircle.coe_add,add_right_comm]
      rfl
    · change ((w t).2 : AddCircle Ly) = _
      rw [hf,AddCircle.coe_add,AddCircle.coe_add,add_right_comm]
      rfl
  have hcal : HasTorusConditionalPriceCalibration hT.le μ X c.M c.v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let u := scalarTimeClamp T hT.le t
    have ht' := Ioc_subset_Icc_self ht
    have hu : u.val = t := scalarTimeClamp_value T hT.le t ht'
    let Q := p.cellLaw t ht'
    have hM : Measurable (fun x => c.M (t,x)) := c.M_measurable.comp (measurable_const.prodMk measurable_id)
    have hV : Measurable (fun z => c.v (t,z)) := c.v_measurable.comp (measurable_const.prodMk measurable_id)
    have hq := p.cellLaw_calibration t ht' hy.out (perX t ht') (perY t ht') _ _ hM hV
      (fun x => by rw [c.M_lift,hu])
      (fun z => by rw [c.v_lift,hu])
    have hπ := (rectangularTorusPoint_continuous Lx Ly).measurable
    have hXu : Measurable (fun w => X w u) := hπ.comp (ContinuousMap.measurable_eval _)
    have hψ : IdentDistrib (rectangularTorusPoint Lx Ly) (fun w => X w u) (Q : Measure _) μ := by
      refine ⟨hπ.aemeasurable,hXu.aemeasurable,?_⟩
      have H := (congrArg (fun R : ProbabilityMeasure (AddCircle Lx × AddCircle Ly) => R.val) (hlaw u)).symm
      have hQ : p.cellLaw u.val u.2 = Q := by
        apply Subtype.ext
        change (rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p.density (u.val,z))) =
          (rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p.density (t,z)))
        rw [hu]
      change ((p.cellLaw u.val u.2 : Measure _).map (rectangularTorusPoint Lx Ly)) =
        μ.map (fun w => X w u) at H
      rw [hQ] at H
      exact H
    exact conditionalMean_of_identDistrib hπ hXu hψ Prod.fst measurable_fst _ hV _ hM hq
  have hr := p.comparatorFixedMomentRegularity hT perX perY hd hj c hρmax hρ
  obtain ⟨W,_,hW₁,hW₂,hinc,hp,hf⟩ := D.periodic_correlated_price_first_rotation (hT := hT)
    c.a c.M c.b c.η c.v c.ρ c.a_measurable c.M_measurable c.b_measurable c.eta_measurable
    c.v_measurable c.rho_measurable hr μ ℱ X hX A B J K hA hB hAB' hJ' hK' hEq
  exact ⟨P,hlaw,W,hW₁,hW₂,hinc,hp,hf,hcal⟩

end LSV.ClassicalCalibratedPeriodicSolution
