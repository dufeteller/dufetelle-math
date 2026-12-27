/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedOpenFactorComparison
import LSV.StrongExistence.TriangularSobolevPriceModulus

/-! Compact localization for the half-Hölder triangular comparison. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV

/-- The two price coefficients satisfy the local squared half-Hölder
modulus on each compact factor range, with a deterministic L¹ rate. -/
def TriangularPriceLocalHalfHolder (T : ℝ) (c : FactorFirstCoefficients) (J : Set ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ L : ℝ → ℝ, Integrable L (volume.restrict (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ L t ∧
        ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ factorDomainCompact J R,
          (c.priceB (t,(x,z))-c.priceB (t,(y,z)))^2 +
            (c.priceU (t,(x,z))-c.priceU (t,(y,z)))^2 ≤
            L t * |Real.exp x-Real.exp y|

/-- A measurable derivative of the logarithmic moment, square-integrable
on every strip, with the identities of its absolutely continuous sections. -/
def TriangularLocalLogMomentH1 (T : ℝ) (M : ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (m Mmax : ℝ) (g : ℝ × ℝ → ℝ), 0 < m ∧
      MemLp g 2 ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Icc (-R) R))) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∀ x ∈ Icc (-R) R, M (t,x) ∈ Icc m Mmax) ∧
        ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
          Real.log (M (t,y))-Real.log (M (t,x))=∫ z in x..y, g (t,z)

/-- Compact positive bounds and uniform price Lipschitz constants
for the two local variance factors of Proposition 15.2. -/
def TriangularLocalVarianceCoefficients (T : ℝ) (J : Set ℝ)
    (a : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (a₀ a₁ v₀ v₁ La Lv : ℝ), 0 < a₀ ∧ 0 < v₀ ∧ 0 ≤ La ∧ 0 ≤ Lv ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R, ∀ y ∈ factorDomainCompact J R,
        a (t,x) ∈ Icc a₀ a₁ ∧ a (t,x') ∈ Icc a₀ a₁ ∧
        v (t,(x,y)) ∈ Icc v₀ v₁ ∧ v (t,(x',y)) ∈ Icc v₀ v₁ ∧
        |a (t,x)-a (t,x')|≤La*|x-x'| ∧ |v (t,(x,y))-v (t,(x',y))|≤Lv*|x-x'|

/-- The locally uniform, time-integrable squared correlation modulus
of (15.5). -/
def TriangularLocalCorrelationModulus (T : ℝ) (J : Set ℝ)
    (ρ : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ j : ℝ → ℝ, Integrable j (volume.restrict (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R, ∀ y ∈ factorDomainCompact J R,
          (ρ (t,(x,y))-ρ (t,(x',y)))^2 ≤ j t*|x-x'|

set_option maxHeartbeats 650000 in
/-- The local scalar coefficient assumptions (15.4) and (15.5)
give the deterministic integrable modulus (15.7) of the two prices. -/
theorem TriangularPriceLocalHalfHolder.of_log_moment {T : ℝ}
    (c : FactorFirstCoefficients) (J : Set ℝ)
    (a M : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (hc : ∀ t x y, (c.priceB (t,(x,y)),c.priceU (t,(x,y))) =
      (Real.sqrt (M (t,x)))⁻¹ • factorFirstPricePrefactor x (a (t,x)) (Real.sqrt (v (t,(x,y)))) (ρ (t,(x,y))))
    (hm : TriangularLocalLogMomentH1 T M)
    {ρstar : ℝ} (hρ₀ : 0 ≤ ρstar) (hρ : ρstar < 1)
    (hρb : ∀ t ∈ Icc 0 T, ∀ x y, |ρ (t,(x,y))|≤ρstar)
    (hCoef : TriangularLocalVarianceCoefficients T J a v)
    (hCorr : TriangularLocalCorrelationModulus T J ρ) :
    TriangularPriceLocalHalfHolder T c J := by
  intro R hR
  let τ := volume.restrict (Ioc (0:ℝ) T)
  let ν := volume.restrict (Icc (-R) R)
  obtain ⟨m,Mmax,g,hm₀,hg,hMb⟩ := hm R hR
  obtain ⟨a₀,a₁,v₀,v₁,La,Lv,ha₀,hv₀,hLa,hLv,hav⟩ := hCoef R hR
  obtain ⟨j,hj,hjb⟩ := hCorr R hR
  obtain ⟨C,hC,hbound⟩ :=
    triangular_exponential_price_diffusion_modulus (R := R) (a₁ := a₁) (v₁ := v₁)
      (M₁ := Mmax) hR.le ha₀ hv₀ hm₀ hLa hLv hρ₀ hρ
  let E := fun t => ∫ x, (g (t,x))^2 ∂ν
  let L := fun t => C*(1+E t+|j t|)
  have hE : Integrable E τ := hg.integrable_sq.integral_prod_left
  have LI : Integrable L τ := (((integrable_const (1:ℝ)).add hE).add hj.abs).const_mul C
  refine ⟨L,LI,?_⟩
  have hme : ∀ᵐ t ∂τ, t∈Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hw => Ioc_subset_Icc_self hw)
  have hg' := (show MemLp g 2 (τ.prod ν) from hg)
  filter_upwards [hme,hMb,hjb,hg'.integrable_sq.prod_right_ae,hg'.aestronglyMeasurable.prodMk_left]
    with t ht hMb hjb hgt cgt
  have hE₀ : 0 ≤ E t := integral_nonneg (fun _ => sq_nonneg _)
  have hg₂ : MemLp (fun x => g (t,x)) 2 ν := (memLp_two_iff_integrable_sq cgt).2 hgt
  refine ⟨mul_nonneg hC (add_nonneg (add_nonneg zero_le_one hE₀) (abs_nonneg _)),?_⟩
  intro x hx x' hx' y hy
  obtain ⟨ha,ha',hv,hv',haL,hvL⟩ := hav t ht x hx x' hx' y hy
  have hlog := sq_sobolev_increment_le_energy (fun x => Real.log (M (t,x))) (fun x => g (t,x))
    hg₂ hMb.2 hx' hx
  have hlog' : (Real.log (M (t,x))-Real.log (M (t,x')))^2≤E t*|x-x'| := by
    rw [mul_comm (E t)]
    exact hlog
  have hcorr := (hjb x hx x' hx' y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  have hh := hbound hx hx' ha ha' hv hv' (hMb.1 x hx) (hMb.1 x' hx')
    (hρb t ht x y) (hρb t ht x' y) haL hvL hE₀ (abs_nonneg (j t)) hlog' hcorr
  let Z := (c.priceB (t,(x,y)),c.priceU (t,(x,y)))-(c.priceB (t,(x',y)),c.priceU (t,(x',y)))
  change Z.1^2+Z.2^2≤L t*|Real.exp x-Real.exp x'|
  unfold Z
  rw [hc,hc]
  exact hh

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {c : FactorFirstCoefficients}

set_option maxHeartbeats 1500000 in
/-- The autonomous factor comparison followed by the stopped price
comparison uses only the deterministic half-Hölder modulus of (15.7). -/
theorem specified_factor_first_pathwise_unique_of_half_holder_price
    (J : Set ℝ) (hJ : IsOpen J)
    (huniq : d.ScalarFactorPathwiseUniqueForIntegrableDriftIn hT.le c J)
    (hPrice : TriangularPriceLocalHalfHolder d.T c J)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t w => X w t)) (hYa : StronglyAdapted ℱ (fun t w => Y w t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ w, Continuous (B · w)) (hUc : ∀ w, Continuous (U · w))
    (hBU : Martingale (fun t w => B t w*U t w) ℱ μ)
    (hX : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ X B U)
    (hY : d.HasSpecifiedFactorFirstEquations hT.le c μ ℱ Y B U)
    (hDx : d.HasIntegrableFactorDrift hT.le c.factorDrift μ X)
    (hDy : d.HasIntegrableFactorDrift hT.le c.factorDrift μ Y)
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = Y w ⟨0,le_rfl,hT.le⟩)
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ J ∧ (Y w t).2 ∈ J) :
    X =ᵐ[μ] Y := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have hfac : ∀ᵐ w ∂μ, ∀ t, (X w t).2 = (Y w t).2 := by
    let Xf := fun w => (⟨fun t => (X w t).2, continuous_snd.comp (X w).continuous⟩ :
      C(Icc (0 : ℝ) d.T, ℝ))
    let Yf := fun w => (⟨fun t => (Y w t).2, continuous_snd.comp (Y w).continuous⟩ :
      C(Icc (0 : ℝ) d.T, ℝ))
    obtain ⟨Jx,Kx,Lx,_,_,hLx,hEx⟩ := hX
    obtain ⟨Jy,Ky,Ly,_,_,hLy,hEy⟩ := hY
    have hfx := hEx.mono (fun w hw t => by
      have hh := (hw t).2
      unfold planarPathCoefficientIntegral at hh
      change Xf w t = Xf w t₀ + Lx w t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Xf w (scalarTimeClamp d.T hT.le s))
      dsimp only [Xf, ContinuousMap.coe_mk]
      rw [hh]
      ring)
    have hfy := hEy.mono (fun w hw t => by
      have hh := (hw t).2
      unfold planarPathCoefficientIntegral at hh
      change Yf w t = Yf w t₀ + Ly w t +
        ∫ s in Ioc 0 t.val, c.factorDrift (s, Yf w (scalarTimeClamp d.T hT.le s))
      dsimp only [Yf, ContinuousMap.coe_mk]
      rw [hh]
      ring)
    have hh := huniq μ ℱ hc B hB hBc Xf Yf Lx Ly (fun t => (hXa t).snd) (fun t => (hYa t).snd)
      hLx hLy hDx hDy hfx hfy (hinit.mono (fun _ hw => congrArg Prod.snd hw))
      (hPos)
    exact hh.mono (fun _ hw t => congrArg (fun u : C(Icc (0 : ℝ) d.T, ℝ) => u t) hw)
  obtain ⟨χ,hχ,hχm,hχe,hχX,hχY,hχK⟩ :=
    exists_open_factor_localizers hT.le μ ℱ X Y hXa hYa J hJ (hPos.mono (fun _ hw t => (hw t).1))
  refine hX.ae_eq_of_price_bracket_budget (hT := hT) c μ ℱ hc X Y hXa hYa B U
    hB hU hBc hUc hBU hY hinit hfac χ hχ hχm hχe hχX hχY ?_
  dsimp only
  intro n s t hs hst
  let R := (n+1 : ℝ)
  let ν := volume.restrict (Ioc s.val t.val)
  obtain ⟨L,hLi,hLe⟩ := hPrice R (by dsimp [R]; positivity)
  have ht : Ioc s.val t.val ⊆ Ioc (0:ℝ) d.T :=
    fun r hr => ⟨hs.trans hr.1, hr.2.trans t.property.2⟩
  have hL : Integrable L ν :=
    hLi.mono_measure (Measure.restrict_mono_set _ ht)
  refine ⟨L ∘ Prod.snd,hL.comp_snd μ,?_⟩
  have hr : ∀ᵐ w : Ω × ℝ ∂μ.prod ν, w.2 ∈ Ioc s.val t.val :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hfactor : ∀ᵐ w : Ω × ℝ ∂μ.prod ν, ∀ t, (X w.1 t).2=(Y w.1 t).2 :=
    Measure.quasiMeasurePreserving_fst.ae hfac
  have hK : ∀ᵐ w : Ω × ℝ ∂μ.prod ν, ∀ t : Icc (0:ℝ) d.T,
      0 < t.val → t≤χ n w.1 → (X w.1 t).2 ∈ factorDomainCompact J R :=
    Measure.quasiMeasurePreserving_fst.ae (hχK n)
  have hLe₀ := ae_restrict_of_ae_restrict_of_subset ht hLe
  filter_upwards [hr,hfactor,hK,Measure.quasiMeasurePreserving_snd.ae hLe₀] with w hw hf hk hℓ
  refine ⟨hℓ.1,fun hz => ?_⟩
  let u := scalarTimeClamp d.T hT.le w.2
  have hw' : w.2 ∈ Icc 0 d.T := Ioc_subset_Icc_self (ht hw)
  have hu : u.val=w.2 := scalarTimeClamp_value d.T hT.le w.2 hw'
  have hu₀ : 0 < u.val := by rw [hu]; exact (ht hw).1
  have hχu : u ≤ χ n w.1 := by change u.val ≤ _; simpa only [hu] using hz
  have hx := norm_le_of_positive_time_before_planar_exit hT.le hw' (ht hw).1 (X w.1) (hz.trans (hχX _ _))
  have hy := norm_le_of_positive_time_before_planar_exit hT.le hw' (ht hw).1 (Y w.1) (hz.trans (hχY _ _))
  have hxp : (X w.1 u).1 ∈ Icc (-R) R := abs_le.mp ((norm_fst_le _).trans hx)
  have hyp : (Y w.1 u).1 ∈ Icc (-R) R := abs_le.mp ((norm_fst_le _).trans hy)
  have hkp : (X w.1 u).2 ∈ factorDomainCompact J R := hk u hu₀ hχu
  have hy' : Y w.1 u = ((Y w.1 u).1,(X w.1 u).2) := Prod.ext rfl (hf u).symm
  change (c.priceB (u.val,X w.1 u)-c.priceB (u.val,Y w.1 u))^2 +
      (c.priceU (u.val,X w.1 u)-c.priceU (u.val,Y w.1 u))^2 ≤
        |Real.exp (X w.1 u).1-Real.exp (Y w.1 u).1| * L w.2
  rw [hu]
  have hgap := hℓ.2 _ hxp _ hyp _ hkp
  change (c.priceB (w.2,X w.1 u)-c.priceB (w.2,((Y w.1 u).1,(X w.1 u).2)))^2 +
    (c.priceU (w.2,X w.1 u)-c.priceU (w.2,((Y w.1 u).1,(X w.1 u).2)))^2 ≤ _ at hgap
  rw [← hy'] at hgap
  exact hgap.trans_eq (mul_comm _ _)

end OriginalLSVCoefficientValues
end LSV
