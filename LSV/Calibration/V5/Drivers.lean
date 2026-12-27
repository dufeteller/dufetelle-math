/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PathBudget
import LSV.Calibration.V5.PriceRotation
import LSV.Autonomous.CashComparison
import LSV.StrongExistence.LocalExponentialIto
import LSV.StrongExistence.OpenFactorLocalization

/-!
# The autonomous factor and the original price noise
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}

open LSV.Interval (integral_version martingale_completed)
open OriginalLSVCoefficientValues
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}

def Data.atZeroPrice (_d : Data) (g : Point → ℝ) (w : ℝ × ℝ) := g (w.1,0,w.2)

theorem Data.atZeroPrice_measurable (d : Data) {g : Point → ℝ} (hg : Measurable g) :
    Measurable (d.atZeroPrice g) :=
  hg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- The factor generator and the correlation are autonomous in log price.
The variance V is allowed to depend on both coordinates. -/
def Autonomous (d : Data) : Prop :=
  ∀ t ∈ Icc 0 d.T, ∀ x, ∀ y ∈ d.I, d.b (t,x,y) = d.b (t,0,y) ∧
    d.eta (t,x,y) = d.eta (t,0,y) ∧ d.rho (t,x,y) = d.rho (t,0,y)

def Data.factorRho (d : Data) (z : Point) := d.rho (d.anchored (z.1,0,z.2.2))

theorem Data.factorRho_measurable (d : Data) : Measurable d.factorRho :=
  d.mrho.comp (d.anchored_measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd)))

theorem Data.factorRho_bound (d : Data) (t : ℝ) (ht : t ∈ Icc 0 d.T) (z : ℝ × ℝ) :
    |d.factorRho (t,z)| < 1 := by
  by_cases hy : z.2 ∈ d.I
  · simp only [factorRho,anchored,hy,ite_true]
    exact d.correlation _ ht _ _ hy
  simp only [factorRho,anchored,hy,ite_false]
  exact d.correlation _ ht _ _ (d.segment (left_mem_Icc.mpr d.lt.le))

def Data.factorRow (d : Data) : TwoDriverScalarCoefficients :=
  fixedMomentFactor (d.atZeroPrice d.b) (d.atZeroPrice d.eta) d.factorRho
    (d.atZeroPrice_measurable d.mb) (d.atZeroPrice_measurable d.meta') d.factorRho_measurable

def Solution.priceRow (S : Solution A B μ Q) : TwoDriverScalarCoefficients :=
  fixedMomentLogPrice d.a (d.denominator S.p) d.normalized d.ma (d.denom_measurable S.equation.measurable) d.measurable_normalized

/-- A standard two-dimensional Brownian motion in the specified filtration.
The independent-increments condition concerns the vector, including time zero. -/
structure BrownianPair (d : Data) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Ω → Paths d.T) : Prop where
  first : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).1)
  second : FiniteHorizonBrownian d.T d.T_pos.le ν ℱ (fun t o => (W o t).2)
  independent : ∀ s t, s ≤ t → Indep (ℱ s)
    (MeasurableSpace.comap (fun o => W o t-W o s) inferInstance) ν
  increments : ∀ (s t : Icc (0:ℝ) d.T) (hst : s ≤ t),
    let v : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
    HasLaw (fun o => W o t-W o s) ((gaussianReal 0 v).prod (gaussianReal 0 v)) ν

def FactorEquation (d : Data) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths d.T) :=
  (pathHorizon d.T).HasTwoDriverCoordinate d.T_pos.le d.factorRow Prod.snd ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

/-- The only uniqueness assumption concerns the factor equation with the specified initial marginal.
The first component of X and Y is unused by the factor coefficients. -/
def FactorUnique (d : Data) (μ : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W X Y : Ω → Paths d.T), BrownianPair d ν ℱ W →
    StronglyAdapted ℱ (fun t o => X o t) → StronglyAdapted ℱ (fun t o => Y o t) →
    (∀ᵐ o ∂ν, ∀ t, (X o t).2 ∈ d.I) → (∀ᵐ o ∂ν, ∀ t, (Y o t).2 ∈ d.I) →
    (∀ᵐ o ∂ν, IntegrableOn (fun s => along d d.factorRow.drift s (X o)) (Ioc 0 d.T)) →
    (∀ᵐ o ∂ν, IntegrableOn (fun s => along d d.factorRow.drift s (Y o)) (Ioc 0 d.T)) →
    FactorEquation d ν ℱ X W → FactorEquation d ν ℱ Y W →
    ν.map (fun o => (X o (origin d)).2) = (μ : Measure (ℝ × ℝ)).snd →
    (∀ᵐ o ∂ν, (X o (origin d)).2 = (Y o (origin d)).2) →
    ∀ᵐ o ∂ν, ∀ t, (X o t).2 = (Y o t).2

def LogPriceEquation (S : Solution A B μ Q) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths d.T) :=
  (pathHorizon d.T).HasTwoDriverCoordinate d.T_pos.le S.priceRow Prod.fst ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

def CashEquation (S : Solution A B μ Q) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths d.T) :=
  (pathHorizon d.T).HasCashIntegral d.T_pos.le (d.cash S.p) ν ℱ X (fun t o => (W o t).1)

theorem Solution.price_integral (S : Solution A B μ Q) :
    (pathHorizon d.T).IsContinuousLocalUnitClockItoIntegral d.T_pos.le
      (S.law : Measure _) (natural d S.law) (fun t z => S.sde.W z t)
      ((pathHorizon d.T).progressiveRealExtension d.T_pos.le
        (fun t z => sqrt (d.variance S.p (t.val,z t)))) S.sde.priceIntegral := by
  have hc : relativeCompletedFiltration (S.law : Measure _) (natural d S.law) = natural d S.law :=
    relativeCompletedFiltration_idempotent _ _
  have h := adapted_path_coefficient_progressive (natural d S.law) id S.sde.adapted
    (fun w => sqrt (d.variance S.p w)) (((d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint).sqrt)
  apply integral_version S.sde.priceIto hc
    ((pathHorizon d.T).progressiveRealExtension_measurable d.T_pos.le _ _ h)
  refine ae_of_all _ fun z => ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let t := scalarTimeClamp d.T d.T_pos.le s
  change sqrt (d.variance S.p (s,z t)) = sqrt (d.variance S.p (t.val,z t))
  rw [show t.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩]


theorem Solution.exponential_integral (S : Solution A B μ Q) :
    (pathHorizon d.T).HasCashIntegral d.T_pos.le (d.cash S.p)
      (S.law : Measure _) (natural d S.law) id (fun t z => S.sde.W z t) := by
  let X (z : Paths d.T) : C(Icc (0:ℝ) d.T, ℝ) :=
    ⟨fun t => (z t).1,continuous_fst.comp z.continuous⟩
  let k := fun (t : Icc (0:ℝ) d.T) (z : Paths d.T) => sqrt (d.variance S.p (t.val,z t))
  have hk : IsStronglyProgressive (natural d S.law) k :=
    adapted_path_coefficient_progressive (natural d S.law) id S.sde.adapted
      (fun w => sqrt (d.variance S.p w)) (((d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint).sqrt)
  have hc : relativeCompletedFiltration (S.law : Measure _) (natural d S.law) = natural d S.law :=
    relativeCompletedFiltration_idempotent _ _
  have hx : StronglyAdapted (natural d S.law) (fun t z => X z t) := fun t => (S.sde.adapted t).fst
  have he : ∀ᵐ z ∂(S.law : Measure _), ∀ t : Icc (0:ℝ) d.T,
      X z t = X z (origin d) + S.sde.priceIntegral z t -
        (pathHorizon d.T).bracketDensityPrimitive
          (fun s z => ((pathHorizon d.T).progressiveRealExtension d.T_pos.le k s z)^2) t z / 2 := by
    filter_upwards [S.nonexit,S.sde.equations] with z hz he t
    have hu : (pathHorizon d.T).bracketDensityPrimitive
          (fun s z => ((pathHorizon d.T).progressiveRealExtension d.T_pos.le k s z)^2) t z =
        planarPathCoefficientIntegral (d.variance S.p) d.T d.T_pos.le t.val z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      let u := scalarTimeClamp d.T d.T_pos.le s
      have hp : 0 < d.variance S.p (u.val,z u) :=
        d.effective_positive A S.p (z := ((u.val,(z u).1),(z u).2)) ⟨u.2,hz u⟩
      change sqrt (d.variance S.p (u.val,z u))^2 = d.variance S.p (s,z u)
      rw [Real.sq_sqrt hp.le,show u.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2.trans t.2.2⟩]
    rw [hu]
    exact (he t).1.trans (by change _ = (z (origin d)).1 + _ - _; ring)
  have h := S.price_integral.exponential_price (hT := d.T_pos) S.sde.priceBrownian
    (fun z => (S.sde.W z).continuous) hk X hx he
  dsimp only at h
  erw [hc] at h
  refine ⟨_,h,ae_of_all _ fun z t => ?_⟩
  exact (add_sub_cancel _ _).symm

theorem Solution.factor_drift (S : Solution A B μ Q) (ha : Autonomous d) :
    ∀ᵐ z ∂(S.law : Measure (Paths d.T)),
      IntegrableOn (fun s => along d d.factorRow.drift s z) (Ioc 0 d.T) := by
  filter_upwards [S.sde.integrable,S.nonexit] with z hz he
  refine hz.2.1.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (ha _ ⟨hs.1.le,hs.2⟩ _ _ (he (scalarTimeClamp _ _ s))).1

theorem Solution.price_first (S : Solution A B μ Q) (ha : Autonomous d) :
    ∃ W : Paths d.T → Paths d.T,
      BrownianPair d (S.law : Measure _) (natural d S.law) W ∧
      LogPriceEquation S (S.law : Measure _) (natural d S.law) id W ∧
      FactorEquation d (S.law : Measure _) (natural d S.law) id W ∧
      CashEquation S (S.law : Measure _) (natural d S.law) id W := by
  let ℱ := natural d S.law
  let H := pathHorizon d.T
  have hc : relativeCompletedFiltration (S.law : Measure _) ℱ = ℱ :=
    relativeCompletedFiltration_idempotent _ _
  have hp := adapted_path_coefficient_progressive ℱ id S.sde.adapted
    (fun z => d.eta (z.1,0,z.2.2)) (d.meta'.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
  have hi : H.IsContinuousLocalUnitClockItoIntegral d.T_pos.le (S.law : Measure _) ℱ
      (fun t z => S.sde.B z t) (H.progressiveRealExtension d.T_pos.le
        (fun t z => d.eta (t.val,0,(z t).2))) S.sde.factorIntegral := by
    apply integral_version S.sde.factorIto hc (H.progressiveRealExtension_measurable d.T_pos.le _ _ hp)
    filter_upwards [S.nonexit] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let u := scalarTimeClamp d.T d.T_pos.le s
    change d.eta (s,z u) = d.eta (u.val,0,(z u).2)
    rw [show u.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩]
    exact (ha _ ⟨hs.1.le,hs.2⟩ _ _ (hz u)).2.1
  let R := H.progressiveRealExtension d.T_pos.le
    (fun t (z : Paths d.T) => d.factorRho (t.val,z t))
  have hm : Martingale (fun t z => S.sde.W z t * S.sde.B z t -
      H.bracketDensityPrimitive R t z) ℱ (S.law : Measure _) := by
    apply martingale_completed S.sde.correlation hc
    · intro t
      have hw := (S.sde.priceBrownian.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
      have hb := (S.sde.factorBrownian.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
      have hr : Measurable (fun w : ℝ × Paths d.T => R w.1 w.2) :=
        H.progressiveRealExtension_measurable d.T_pos.le ℱ _
          (adapted_path_coefficient_progressive ℱ id S.sde.adapted _ d.factorRho_measurable)
      exact (hw.mul hb).sub hr.stronglyMeasurable.integral_prod_left'.measurable
    intro t
    filter_upwards [S.nonexit] with z hz
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let u := scalarTimeClamp d.T d.T_pos.le s
    have ht : s ∈ Icc 0 d.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
    change d.rho (s,z u) = d.rho (d.anchored (u.val,0,(z u).2))
    rw [d.anchored_eq (hz u),show u.val = s from scalarTimeClamp_value _ _ _ ht]
    exact (ha _ ht _ _ (hz u)).2.2
  have hrot := price_first_rotation (d := H) (hT := d.T_pos) (Ω := Paths d.T)
    d.a (d.denominator S.p) (d.atZeroPrice d.b) (d.atZeroPrice d.eta) d.normalized d.factorRho
    d.ma (d.denom_measurable S.equation.measurable) (d.atZeroPrice_measurable d.mb) (d.atZeroPrice_measurable d.meta')
    d.measurable_normalized d.factorRho_measurable d.factorRho_bound
    (S.law : Measure (Paths d.T)) ℱ id S.sde.adapted S.sde.W S.sde.B
    S.sde.priceBrownian S.sde.factorBrownian hm S.sde.priceIntegral S.sde.factorIntegral
    S.price_integral hi
  have he : ∀ᵐ z ∂(S.law : Measure _), ∀ t : Icc (0:ℝ) d.T,
      (z t).1 = (z (origin d)).1 + S.sde.priceIntegral z t +
        planarPathCoefficientIntegral (fun w => -d.variance S.p w/2) d.T d.T_pos.le t.val z ∧
      (z t).2 = (z (origin d)).2 + S.sde.factorIntegral z t +
        planarPathCoefficientIntegral d.factorRow.drift d.T d.T_pos.le t.val z := by
    filter_upwards [S.sde.equations,S.nonexit] with z hz hn t
    constructor
    · rw [(hz t).1]
      simp only [planarPathCoefficientIntegral,integral_div,integral_neg]
      ring
    rw [(hz t).2,add_right_comm]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ha _ ⟨hs.1.le,hs.2.trans t.2.2⟩ _ _ (hn (scalarTimeClamp _ _ s))).1
  specialize hrot he
  dsimp only at hrot
  erw [hc] at hrot
  obtain ⟨W,hw,h₁,h₂,hvec,hprice,hfactor⟩ := hrot
  refine ⟨W,⟨h₁,h₂,fun s t hst => (hvec s t hst).1,fun s t hst => (hvec s t hst).2⟩,
    hprice,hfactor,?_⟩
  unfold CashEquation
  have hw' : (fun t (z : Paths d.T) => (W z t).1) = (fun t z => S.sde.W z t) :=
    funext fun t => funext fun z => hw z t
  erw [hw']
  exact S.exponential_integral

end
end LSV.Calibration.V5
