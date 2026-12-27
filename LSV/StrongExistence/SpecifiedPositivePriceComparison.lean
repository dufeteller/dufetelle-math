/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPriceComparison
import LSV.StrongExistence.SpecifiedSobolevBracket
import LSV.StrongExistence.CIRFactorUniqueness

/-! Compact localization of the specified price equation on the positive
factor domain. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace LSV

/-- The specified inverse-root moment has the local Sobolev and price
density bounds used in Proposition 15.4. -/
def PriceInverseRootLocalSobolev (T : ℝ) (M : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ → ℝ≥0∞) (p : ℝ) : Prop :=
  ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ T →
  let J := Icc (-R - 1) (R + 1)
  let ν := volume.restrict (Ioc s t)
  ∃ (b : ℝ≥0∞) (F D : ℝ × ℝ → ℝ), b ≠ ⊤ ∧ Measurable F ∧ Measurable D ∧
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ b) ∧
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J, F (t,x) = M (t,x)) ∧
    (∀ᵐ t ∂ν, ∀ x ∈ J, ∀ y ∈ J, IntervalIntegrable (fun z => D (t,z)) volume x y ∧
      F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) ∧
    (∫⁻ t, ((1 + ∫⁻ y in J,
      ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ⊤

/-- The two separate mixed estimates of Lemma 15.3 and the price
density upper bound are enough for the positive-factor comparison. -/
theorem PriceInverseRootLocalSobolev.of_mixed_estimates {T p : ℝ} (hp : 0 < p)
    (M : ℝ × ℝ → ℝ) (q : ℝ × ℝ → ℝ≥0∞)
    (hUpper : ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ T →
      ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ᵐ u ∂volume.restrict (Ioc s t),
        ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (u,x) ≤ b)
    (hEst : ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ T →
      let J := Icc (-R - 1) (R + 1)
      let J' := Ioc (-R - 1) (R + 1)
      let ν := volume.restrict (Ioc s t)
      ∃ (C : ℝ≥0∞) (F D : ℝ × ℝ → ℝ), C ≠ ⊤ ∧ Measurable F ∧ Measurable D ∧
        (∀ᵐ u ∂ν, ∀ᵐ x ∂volume.restrict J, F (u,x) = M (u,x)) ∧
        (∀ᵐ u ∂ν, AbsolutelyContinuousOnInterval (fun x => F (u,x)) (-R - 1) (R + 1) ∧
          (fun x => D (u,x)) =ᵐ[volume.restrict J'] deriv (fun x => F (u,x))) ∧
        (∀ᵐ u ∂ν, (∫⁻ x in J', ENNReal.ofReal |F (u,x)| ^ p) ≤ C) ∧
        (∫⁻ u, (∫⁻ x in J', ENNReal.ofReal |D (u,x)| ^ p) ^ (2 / p) ∂ν) ≠ ⊤) :
    PriceInverseRootLocalSobolev T M q p := by
  intro R s t hR hs hst ht
  obtain ⟨b,hb,hbU⟩ := hUpper R s t hR hs hst ht
  obtain ⟨C,F,D,hC,hF,hD,hRep,hAC,hA,hB⟩ := hEst R s t hR hs hst ht
  have hJ : -R - 1 ≤ R + 1 := by linarith
  obtain ⟨hFTC,hE⟩ := sobolev_primitive_mixed_energy (volume.restrict (Ioc s t))
    hJ hp F D hF hD hAC C hC hA hB
  exact ⟨b,F,D,hb,hF,hD,hbU,hRep,hFTC,hE⟩

/-- The local coefficient and inverse-root bounds in Proposition 15.4,
on the positive factor domain. -/
structure PositivePriceComparison (T : ℝ) (M : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ → ℝ≥0∞) (K : ℝ × (ℝ × ℝ) → ℝ × ℝ) (p : ℝ) : Prop where
  coefficients : ∀ R : ℝ, 0 < R →
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc R⁻¹ R,
        ‖K (t,(x,z))‖ ≤ C ∧ ‖K (t,(y,z))‖ ≤ C ∧
        ‖K (t,(x,z)) - K (t,(y,z))‖ ≤ L * |x-y|
  sobolev : PriceInverseRootLocalSobolev T M q p

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The same price contraction works on any factor domain exhausted
by the given stops. Only local coefficient bounds on the stopped factor
range enter the price bracket estimate. -/
theorem HasSpecifiedFactorFirstEquations.ae_eq_of_local_factor_sobolev
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : FactorFirstCoefficients) (M : ℝ × ℝ → ℝ) (hM : Measurable M)
    (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U)
    (hY : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ Y B U)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMargX : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (X ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (Y ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (K : ℝ → Set ℝ)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ K R,
            ‖P (t,(x,z))‖ ≤ C ∧ ‖P (t,(y,z))‖ ≤ C ∧
            ‖P (t,(x,z)) - P (t,(y,z))‖ ≤ L * |x-y|)
    (hSob : PriceInverseRootLocalSobolev d.T M q p)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T)
    (hχX : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (X ω))
    (hχY : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (Y ω))
    (hχK : ∀ n, ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) d.T, 0 < t.val →
      t ≤ χ n ω → (X ω t).2 ∈ K (n + 1 : ℝ)) :
    X =ᵐ[μ] Y := by
  refine hX.ae_eq_of_price_bracket_budget (hT := hT) c μ ℱ hc X Y hXa hYa B U hB hU hBc hUc hBU hY hinit hfactor
    χ hχ hχm hχe hχX hχY ?_
  dsimp only
  intro n s t hs hst
  let ν := volume.restrict (Ioc s.val t.val)
  let R := (n + 1 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  let X₀ := fun r ω => X ω (scalarTimeClamp d.T hT.le r)
  let Y₀ := fun r ω => Y ω (scalarTimeClamp d.T hT.le r)
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun u => ((hXa u).mono (ℱ.le u)).measurable)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2
    (fun u => ((hYa u).mono (ℱ.le u)).measurable)
  have hX₀ : Measurable (fun w : ℝ × Ω => X₀ w.1 w.2) := by
    have h : Continuous (fun w : VectorPath d.T × Icc (0 : ℝ) d.T => w.1 w.2) := by fun_prop
    exact h.measurable.comp ((hXm.comp measurable_snd).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))
  have hY₀ : Measurable (fun w : ℝ × Ω => Y₀ w.1 w.2) := by
    have h : Continuous (fun w : VectorPath d.T × Icc (0 : ℝ) d.T => w.1 w.2) := by fun_prop
    exact h.measurable.comp ((hYm.comp measurable_snd).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))
  have hsub : Ioc s.val t.val ⊆ Ioc (0 : ℝ) d.T :=
    fun _ hw => ⟨hs.trans hw.1, hw.2.trans t.property.2⟩
  have hst' : s.val ≤ t.val := hst
  obtain ⟨b, F, D, hb, hF, hD, hBound, hRep, hFTC, hE⟩ :=
    hSob R s.val t.val hR hs hst' t.property.2
  obtain ⟨C, L, hC, hL, hCoef⟩ := hCoef R hR
  have hTime : ∀ᵐ r ∂ν, r ∈ Icc 0 d.T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => Ioc_subset_Icc_self (hsub hr))
  have hCoefStrip := ae_restrict_of_ae_restrict_of_subset
    (fun r hr => Ioc_subset_Icc_self (hsub hr)) hCoef
  have hK : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, ∀ r : Icc (0 : ℝ) d.T,
      0 < r.val → r ≤ χ n w.2 → (X w.2 r).2 ∈ K (n + 1 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (hχK n)
  let active := fun w : ℝ × Ω => w.1 ≤ (χ n w.2).val
  have hf : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, ∀ t, (X w.2 t).2 = (Y w.2 t).2 :=
    Measure.quasiMeasurePreserving_snd.ae hfactor
  have hr : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, w.1 ∈ Ioc s.val t.val :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hactive : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      (X₀ w.1 w.2).1 ∈ Icc (-R) R ∧ (Y₀ w.1 w.2).1 ∈ Icc (-R) R ∧
      ‖P (w.1,X₀ w.1 w.2)‖ ≤ C ∧ ‖P (w.1,Y₀ w.1 w.2)‖ ≤ C ∧
      ‖P (w.1,X₀ w.1 w.2) - P (w.1,Y₀ w.1 w.2)‖ ≤
        L * |(X₀ w.1 w.2).1 - (Y₀ w.1 w.2).1| := by
    filter_upwards [hf, hr, Measure.quasiMeasurePreserving_fst.ae hCoefStrip, hK] with w he hw hcoeff hK ha
    have ht := Ioc_subset_Icc_self (hsub hw)
    have hpos := hs.trans hw.1
    have hx := norm_le_of_positive_time_before_planar_exit hT.le ht hpos (X w.2) (ha.trans (hχX _ _))
    have hy := norm_le_of_positive_time_before_planar_exit hT.le ht hpos (Y w.2) (ha.trans (hχY _ _))
    have hclamp := scalarTimeClamp_value d.T hT.le w.1 ht
    have hz := hK (scalarTimeClamp d.T hT.le w.1)
      (by rw [hclamp]; exact hpos) (by change _ ≤ (χ n w.2).val; rwa [hclamp])
    let x := (X₀ w.1 w.2).1
    let y := (Y₀ w.1 w.2).1
    let z := (X₀ w.1 w.2).2
    have hx' : x ∈ Icc (-R) R := abs_le.mp ((norm_fst_le _).trans hx)
    have hy' : y ∈ Icc (-R) R := abs_le.mp ((norm_fst_le _).trans hy)
    have heX : X₀ w.1 w.2 = (x,z) := rfl
    have heY : Y₀ w.1 w.2 = (y,z) := Prod.ext rfl (he _).symm
    rw [heX, heY]
    exact ⟨hx',hy',hcoeff x hx' y hy' z hz⟩
  obtain ⟨G, hGi, hGe⟩ := exists_integrable_specified_price_bracket_budget μ ν X₀ Y₀ hX₀.fst hY₀.fst
    c M hM P hPrice hR.le hp hC hL q hq b hb
    (ae_restrict_of_ae_restrict_of_subset hsub hMargX) (ae_restrict_of_ae_restrict_of_subset hsub hMargY)
    hBound active hactive F D hF hD hRep hFTC hE
  have hswap : MeasurePreserving (Prod.swap : Ω × ℝ → ℝ × Ω) (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  refine ⟨G ∘ Prod.swap, hswap.integrable_comp_of_integrable hGi, ?_⟩
  have hG' := hswap.quasiMeasurePreserving.ae hGe
  have ht' : ∀ᵐ w : Ω × ℝ ∂μ.prod ν, w.2 ∈ Icc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae hTime
  filter_upwards [hG', ht'] with w ⟨hG₀, hG⟩ hwt
  refine ⟨hG₀, fun ha => ?_⟩
  have h := hG ha
  have he := scalarTimeClamp_value d.T hT.le w.2 hwt
  dsimp only [Function.comp_apply, X₀, Y₀, Prod.swap] at h ⊢
  rw [he]
  exact h

/-- The specified positive-factor price is unique in the class with the
prescribed marginal once the common factor is unique. The stops exhaust
the interior of the positive factor domain. -/
theorem HasSpecifiedFactorFirstEquations.ae_eq_of_positive_factor_sobolev
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (c : FactorFirstCoefficients) (M : ℝ × ℝ → ℝ) (hM : Measurable M)
    (P : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hPrice : ∀ t z, (c.priceB (t,z),c.priceU (t,z)) = M (t,z.1) • P (t,z)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U)
    (hY : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ Y B U)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2)
    (hpos : ∀ᵐ ω ∂μ, ∀ t, 0 < (X ω t).2)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMargX : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (X ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (Y ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hComparison : PositivePriceComparison d.T M q P p) :
    X =ᵐ[μ] Y := by
  let χX := fun (n : ℕ) ω => planarPathExit d.T hT.le (n + 1 : ℝ) (X ω)
  let χY := fun (n : ℕ) ω => planarPathExit d.T hT.le (n + 1 : ℝ) (Y ω)
  let Xf : Ω → C(Icc (0 : ℝ) d.T, ℝ) :=
    fun ω => ⟨fun t => (X ω t).2, continuous_snd.comp (X ω).continuous⟩
  let χF := fun n ω => positiveFactorExit hT.le (n + 1 : ℝ) (Xf ω)
  let χ := fun n ω => min (min (χX n ω) (χY n ω)) (χF n ω)
  have hχ (n : ℕ) : IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [χ, χX, χY, χF, WithTop.coe_min] using
      ((planarPathExit_adapted ℱ X hXa (n + 1)).min (planarPathExit_adapted ℱ Y hYa (n + 1))).min
        (positiveFactorExit_isStoppingTime ℱ Xf (fun t => (hXa t).snd) (n + 1))
  have hχX (n : ℕ) (ω : Ω) : χ n ω ≤ χX n ω := (min_le_left _ _).trans (min_le_left _ _)
  have hχY (n : ℕ) (ω : Ω) : χ n ω ≤ χY n ω := (min_le_left _ _).trans (min_le_right _ _)
  have hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω) := ae_of_all _ (fun ω m n hmn => by
    have hm : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact min_le_min (min_le_min
      (energyLevelStop_mono_level (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) (X ω) hm)
      (energyLevelStop_mono_level (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) (Y ω) hm))
      (positiveFactorExit_mono hT.le (Xf ω) (by positivity) hm))
  have hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T := by
    filter_upwards [hpos] with ω hω
    obtain ⟨N, hN⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (X ω)
    obtain ⟨N', hN'⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (Y ω)
    obtain ⟨K, hK⟩ := positiveFactorExit_exhausts hT.le (Xf ω) hω
    refine ⟨max (max N N') K, fun n hn => ?_⟩
    change min (min (χX n ω).val (χY n ω).val) (χF n ω).val = d.T
    have hm := (le_max_left (max N N') K).trans hn
    have hx := congrArg Subtype.val (hN n ((le_max_left N N').trans hm))
    have hy := congrArg Subtype.val (hN' n ((le_max_right N N').trans hm))
    change (χX n ω).val = d.T at hx
    change (χY n ω).val = d.T at hy
    rw [hx, hy, show (χF n ω).val = d.T from hK n ((le_max_right _ _).trans hn)]
    simp
  apply hX.ae_eq_of_local_factor_sobolev (hT := hT) c M hM P hPrice μ ℱ hc X Y
    hXa hYa B U hB hU hBc hUc hBU hY hinit hfactor q hq hMargX hMargY hp
    (fun R => Icc R⁻¹ R) hComparison.coefficients hComparison.sobolev χ hχ hχm hχe hχX hχY
  intro n
  apply ae_of_all
  intro ω t ht hle
  have hh : t.val ≤ (χF n ω).val := (hle.trans (min_le_right _ _))
  have hz := mem_Icc_of_positive_time_before_factor_exit hT.le t.property ht (Xf ω) hh
  have he : scalarTimeClamp d.T hT.le t.val = t :=
    Subtype.ext (scalarTimeClamp_value d.T hT.le t.val t.property)
  simpa only [Xf, he, ContinuousMap.coe_mk] using hz

end OriginalLSVCoefficientValues
end LSV
