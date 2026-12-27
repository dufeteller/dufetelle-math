/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm
import Foundations.MeasureTheory.LocalWeightedL2
import LSV.CenteredRawFisherCoercivity

/-! Centered principal coercivity and extension of Gårding bounds in the closed CIR graph. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace DufetelleMath.MathematicalFinance

/-- The inverse square-root of the normalized factor is in the original
gamma pivot. -/
theorem cirGammaInverseSqrt_memLp {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) :
    MemLp (fun y => (Real.sqrt (rate*y/ν))⁻¹) 2 (gammaMeasure ν rate) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_one, show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] using
    (cirRankOneFactorProfiles_memLp hν hr false).2

/-- For a state in the closed zero-marginal graph, the original gamma mean
of its ordinary price derivative is zero, with the derivative recovered
from the weighted price coordinate. -/
theorem cirClosedEnergyCentered_inverseMoment_eq_zero {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (hu : cirClosedEnergyMarginal hν hr j heavy u = 0) :
    cirClosedEnergyFactorMoment hν hr j heavy (cirGammaInverseSqrt_memLp hν hr) 1 u = 0 := by
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hW₀ (x : ℝ) : 0 < cirPriceBandWeight j x := Real.exp_pos _
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal hW
  have hA : volume ≪ w := withDensity_absolutelyContinuous' (hW.measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (hW₀ x)).ne')
  let ψ (_ : ℝ) := (1 : ℝ)
  let ψx (y : ℝ) := (Real.sqrt (rate*y/ν))⁻¹
  have hψ : MemLp ψ 2 γ := memLp_const 1
  have hψx : MemLp ψx 2 γ := cirGammaInverseSqrt_memLp hν hr
  let M := cirClosedEnergyFactorMoment hν hr j heavy hψ 0 u
  let X := cirClosedEnergyFactorMoment hν hr j heavy hψx 1 u
  have hM : M = cirClosedEnergyMarginal hν hr j heavy u := by
    apply Lp.ext
    filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j heavy hψ 0 u,
      cirClosedEnergyMarginal_ae hν hr j heavy u] with x hx hx'
    exact hx.trans (by simpa only [ψ, one_mul] using hx'.symm)
  have hMz : M =ᵐ[volume] (0 : ℝ → ℝ) := hA.ae_eq (by rw [hM, hu]; exact Lp.coeFn_zero ℝ 2 w)
  let : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
  have hCancel : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, γ.ae_ne (0 : ℝ)] with y hy hne
    have hPos : 0 < y := lt_of_le_of_ne hy hne.symm
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (div_pos (mul_pos hr hPos) (by linarith))).ne'
  have hXloc : LocallyIntegrable (X : ℝ → ℝ) volume := by
    have h := DufetelleMath.MeasureTheory.locallyIntegrableOn_div_of_weighted_memLp_two
      volume isOpen_univ (cirPriceBandWeight j) (fun _ => 1) X hW.measurable measurable_const
      (fun x => (hW₀ x).le) hW.continuousOn continuousOn_const
      (fun x _ => ⟨hW₀ x, zero_lt_one⟩) (Lp.memLp X)
    exact locallyIntegrableOn_univ.mp (by simpa only [div_one] using h)
  have hZ : ∀ᵐ x ∂volume, X x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hXloc
    intro φ hφ hC
    have h := cirClosedEnergyFactorPairing_price_weak hν hr j heavy u contDiff_const hψ hψx hCancel hφ hC
    change (∫ x, X x*φ x) = -(∫ x, M x*deriv φ x) at h
    have he : (∫ x, M x*deriv φ x) = 0 := (integral_congr_ae
      (hMz.mono fun x hx => by change M x = 0 at hx; rw [hx, zero_mul])).trans (integral_zero _ _)
    simpa only [smul_eq_mul, mul_comm (φ _) (X _), he, neg_zero] using h
  have hZ' := (withDensity_absolutelyContinuous (volume : Measure ℝ)
    (ENNReal.ofReal ∘ cirPriceBandWeight j)).ae_le hZ
  exact Lp.ext ((show X =ᵐ[w] (0 : ℝ → ℝ) from hZ').trans (Lp.coeFn_zero ℝ 2 w).symm)

private theorem norm_L2_eq_integral_square {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ z, (f z)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by simp [pow_two]

/-- On the closed physical zero-marginal graph, the light horizontal energy
loses at most the exact gamma inverse-moment factor when centered by the
normalized first moment of the derivative. -/
theorem cirClosedCenteredHorizontal_coercivity {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0) :
    let μ := cirEnergyMeasure ν rate j false
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    ((ν-1)/ν)*‖X‖^2 ≤ ‖X - cirRankOneFactorLift hν hr j false false kx‖^2 := by
  intro μ X kx
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let T := cirRankOneFactorLift hν hr j false false kx
  let R := X-T
  have hν₀ : 0 < ν := by linarith
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν₀ hr
  let : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  let : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal hW
  have hμ : μ = w.prod γ := by
    change w.prod (γ.withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) = w.prod γ
    rw [ENNReal.ofReal_one, show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  have hmpos : ∀ᵐ y ∂γ, 0 < m y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate, γ.ae_ne (0 : ℝ)] with y hy hn
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hn.symm)) hν₀
  have hM : Continuous m := by unfold m; fun_prop
  obtain ⟨hm, -, hi⟩ := DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr
  have im : Integrable m γ := by
    by_contra h
    change (∫ y, m y ∂γ) = 1 at hm
    rw [integral_undef h] at hm
    norm_num at hm
  have ii : Integrable (fun y => (m y)⁻¹) γ := by
    by_contra h
    change (∫ y, (m y)⁻¹ ∂γ) = ν/(ν-1) at hi
    rw [integral_undef h] at hi
    exact (div_pos hν₀ (sub_pos.mpr hν)).ne hi
  have hX : MemLp (X : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp X
  have hR : MemLp (R : (ℝ × ℝ) → ℝ) 2 (w.prod γ) := hμ ▸ Lp.memLp R
  have hRep : ∀ᵐ z ∂w.prod γ, R z = X z - Real.sqrt (m z.2)*kx z.1 := by
    rw [← hμ]
    filter_upwards [Lp.coeFn_sub X T, cirRankOneFactorLift_ae hν hr j false false kx] with z hz ht
    change T z = kx z.1 * Real.sqrt (m z.2) at ht
    change (X-T) z = _
    rw [hz, Pi.sub_apply, ht, mul_comm (kx z.1)]
  have hZero : ∀ᵐ x ∂w, (∫ y, (Real.sqrt (m y))⁻¹*X (x,y) ∂γ) = 0 := by
    have h := cirClosedEnergyFactorMoment_ae hν hr j false (cirGammaInverseSqrt_memLp hν hr) 1 u
    rw [cirClosedEnergyCentered_inverseMoment_eq_zero hν hr j false u hu] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 w)
  have hK : ∀ᵐ x ∂w, (∫ y, Real.sqrt (m y)*X (x,y) ∂γ) = kx x :=
    (cirClosedEnergyFactorMoment_ae hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u).symm
  have hPoint : ∀ᵐ x ∂w, ((ν-1)/ν)*(∫ y, (X (x,y))^2 ∂γ) ≤ ∫ y, (R (x,y))^2 ∂γ := by
    filter_upwards [hX.aestronglyMeasurable.prodMk_left, hX.integrable_sq.prod_right_ae,
      hR.integrable_sq.prod_right_ae, Measure.ae_ae_of_ae_prod hRep, hZero, hK]
      with x hx hx2 hr2 hRrep hZ hk
    let f (y : ℝ) := (Real.sqrt (m y))⁻¹ * X (x,y)
    have hxLp : MemLp (fun y => X (x,y)) 2 γ := (memLp_two_iff_integrable_sq hx).mpr hx2
    have iF : Integrable f γ := (cirGammaInverseSqrt_memLp hν hr).integrable_mul hxLp
    have iMX := (cirGammaFactorMoment_memLp hν hr).2.integrable_mul hxLp
    have hMX : (fun y => m y*f y) =ᵐ[γ] fun y => Real.sqrt (m y)*X (x,y) := by
      filter_upwards [hmpos] with y hy
      have hpos := (Real.sqrt_pos.2 hy).ne'
      change m y*((Real.sqrt (m y))⁻¹*X (x,y)) = _
      field_simp [hpos]
      rw [Real.sq_sqrt hy.le]
    have hKx : (∫ y, m y*f y ∂γ) = kx x := (integral_congr_ae hMX).trans hk
    have hEq : ∀ q : ℝ, (fun y => m y*(f y-q)^2) =ᵐ[γ]
        fun y => (X (x,y)-Real.sqrt (m y)*q)^2 := by
      intro q
      filter_upwards [hmpos] with y hy
      have hpos := (Real.sqrt_pos.2 hy).ne'
      change m y*((Real.sqrt (m y))⁻¹*X (x,y)-q)^2 = _
      calc
        _ = (Real.sqrt (m y))^2 * ((Real.sqrt (m y))⁻¹*X (x,y)-q)^2 := by
          rw [Real.sq_sqrt hy.le]
        _ = _ := by
          rw [← mul_pow, mul_sub, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    have hd : (fun y => m y*(f y-kx x)^2) =ᵐ[γ] fun y => (R (x,y))^2 :=
      (hEq (kx x)).trans (hRrep.mono fun _ h => congrArg (fun t : ℝ => t^2) h.symm)
    have hD : Integrable (fun y => m y*(f y-∫ z, m z*f z ∂γ)^2) γ := by
      rw [hKx]
      exact hr2.congr hd.symm
    have h := (LSV.centered_raw_fisher_bound m f hmpos im ii iF (iMX.congr hMX.symm)
      hm hZ hD).2
    rw [hKx, integral_congr_ae hd, hi] at h
    have h₀ : (∫ y, m y*(f y)^2 ∂γ) = ∫ y, (X (x,y))^2 ∂γ := by
      simpa only [sub_zero, mul_zero] using integral_congr_ae (hEq 0)
    rw [h₀] at h
    have hp : 0 < (ν-1)/ν := div_pos (sub_pos.mpr hν) hν₀
    convert mul_le_mul_of_nonneg_left h hp.le using 1
    field_simp [hν₀.ne', (sub_pos.mpr hν).ne']
  change _ ≤ ‖R‖^2
  have hXm : (∫ z, (X z)^2 ∂μ) = ∫ z, (X z)^2 ∂w.prod γ :=
    congrArg (fun ζ => ∫ z, (X z)^2 ∂ζ) hμ
  have hRm : (∫ z, (R z)^2 ∂μ) = ∫ z, (R z)^2 ∂w.prod γ :=
    congrArg (fun ζ => ∫ z, (R z)^2 ∂ζ) hμ
  rw [norm_L2_eq_integral_square, norm_L2_eq_integral_square, hXm, hRm,
    integral_prod _ hX.integrable_sq, integral_prod _ hR.integrable_sq, ← integral_const_mul]
  exact integral_mono_ae (hX.integrable_sq.integral_prod_left.const_mul _)
    hR.integrable_sq.integral_prod_left hPoint

/-- Bounds the principal coupled diffusion energy on two real square
integrable derivative coordinates. The bound uses only the correlation
margin and therefore applies to both physical weights. -/
theorem cirLocalPrincipalEnergy_coercivity {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (X Y : Lp ℝ 2 μ) {a ξ r : ℝ} (ha : 0 ≤ a)
    {ρ : Z → ℝ} (hρ : AEStronglyMeasurable ρ μ)
    (hρb : ∀ᵐ z ∂μ, |ρ z| ≤ r) :
    (1-r)/2*(a*‖X‖^2+ξ^2*‖Y‖^2) ≤
      ∫ z, a/2*(X z)^2+ρ z*Real.sqrt a*ξ*X z*Y z+ξ^2/2*(Y z)^2 ∂μ := by
  have hPoint : ∀ᵐ z ∂μ, (1-r)/2*(a*(X z)^2 + ξ^2*(Y z)^2) ≤
      a/2*(X z)^2 + ρ z*Real.sqrt a*ξ*X z*Y z + ξ^2/2*(Y z)^2 := by
    filter_upwards [hρb] with z hz
    let p := Real.sqrt a * X z
    let q := ξ * Y z
    have hp : p^2 = a*(X z)^2 := by rw [show p = Real.sqrt a * X z from rfl, mul_pow, Real.sq_sqrt ha]
    have hq : q^2 = ξ^2*(Y z)^2 := by rw [show q = ξ * Y z from rfl, mul_pow]
    have hr₀ := (abs_nonneg (ρ z)).trans hz
    have habs : |p*q| ≤ (p^2+q^2)/2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|p|-|q|), sq_abs p, sq_abs q]
    have hprod : |ρ z*(p*q)| ≤ r*((p^2+q^2)/2) := by
      rw [abs_mul]
      exact mul_le_mul hz habs (abs_nonneg _) hr₀
    have hneg := (neg_le_neg hprod).trans (neg_abs_le _)
    rw [hp, hq] at hneg
    have hA : ρ z*(p*q) = ρ z*Real.sqrt a*ξ*X z*Y z := by unfold p q; ring
    rw [hA] at hneg
    linarith only [hneg]
  have hI₀ : Integrable (fun z => (X z)^2) μ := (Lp.memLp X).integrable_sq
  have hI₁ : Integrable (fun z => (Y z)^2) μ := (Lp.memLp Y).integrable_sq
  have hMul : Integrable (fun z => X z*Y z) μ := (Lp.memLp X).integrable_mul (Lp.memLp Y)
  have hCross : Integrable (fun z => ρ z*Real.sqrt a*ξ*X z*Y z) μ := by
    have h := hMul.mul_bdd hρ (by simpa only [Real.norm_eq_abs] using hρb)
    apply (h.const_mul (Real.sqrt a*ξ)).congr
    exact ae_of_all _ fun z => by dsimp only [Pi.mul_apply]; ring
  have hI := integral_mono_ae ((hI₀.const_mul a).add (hI₁.const_mul (ξ^2)) |>.const_mul ((1-r)/2))
    (((hI₀.const_mul (a/2)).add hCross).add (hI₁.const_mul (ξ^2/2))) hPoint
  have hL : (∫ z, (1-r)/2 * (a*(X z)^2+ξ^2*(Y z)^2) ∂μ) =
      (1-r)/2*(a*‖X‖^2+ξ^2*‖Y‖^2) := by
    rw [integral_const_mul, integral_add (hI₀.const_mul _) (hI₁.const_mul _),
      integral_const_mul, integral_const_mul, ← norm_L2_eq_integral_square, ← norm_L2_eq_integral_square]
  exact hL ▸ hI

/-- The centered correlated principal form is coercive on the closed
zero-marginal graph with the physical (1-r) correlation margin and the
exact inverse-gamma correction in the price energy. -/
theorem cirClosedCenteredPrincipal_coercivity {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    (hu : cirClosedEnergyMarginal hν hr j false u = 0)
    {a ξ r : ℝ} (ha : 0 ≤ a) (hr₁ : r ≤ 1) {ρ : ℝ × ℝ → ℝ}
    (hρ : AEStronglyMeasurable ρ (cirEnergyMeasure ν rate j false))
    (hρb : ∀ᵐ z ∂cirEnergyMeasure ν rate j false, |ρ z| ≤ r) :
    let μ := cirEnergyMeasure ν rate j false
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    let kx := cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1 u
    let R := X - cirRankOneFactorLift hν hr j false false kx
    (1-r)/2*(a*((ν-1)/ν)*‖X‖^2 + ξ^2*‖Y‖^2) ≤
      ∫ z, a/2*(R z)^2 + ρ z*Real.sqrt a*ξ*R z*Y z + ξ^2/2*(Y z)^2 ∂μ := by
  intro μ X Y kx R
  have hI := cirLocalPrincipalEnergy_coercivity R Y (ξ := ξ) ha hρ hρb
  have hc := cirClosedCenteredHorizontal_coercivity hν hr j u hu
  refine le_trans ?_ hI
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hc ha) le_rfl

/-- A diagonal lower bound for a continuous energy form extends from
compact centered tests to the entire closed zero-marginal graph. The
additional factor-moment term can record the moving-pivot compensation. -/
theorem cirCenteredEnergyGraph_garding_of_compact_tests
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (B : let H := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
      H →L[ℝ] H →L[ℝ] ℝ)
    (cx cy ctail cstate : ℝ)
    (h : let μ := cirEnergyMeasure ν rate j heavy
      let jet := cirInteriorTestOnGraph ν rate μ
      let M := cirClosedEnergyMarginal hν hr j heavy
      let X := cirClosedEnergyGraph_component ν rate μ 1
      let Y := cirClosedEnergyGraph_component ν rate μ 2
      let S := cirClosedEnergyGraph_component ν rate μ 0
      let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
      ∀ u : cirInteriorTests, M (jet u) = 0 →
        cx*‖X (jet u)‖^2 + cy*‖Y (jet u)‖^2 + ctail*‖H (jet u)‖^2 -
          cstate*‖S (jet u)‖^2 ≤ B (jet u) (jet u)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let M := cirClosedEnergyMarginal hν hr j heavy
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let Y := cirClosedEnergyGraph_component ν rate μ 2
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
    ∀ u : cirClosedEnergyGraph ν rate μ, M u = 0 →
      cx*‖X u‖^2 + cy*‖Y u‖^2 + ctail*‖H u‖^2 - cstate*‖S u‖^2 ≤ B u u := by
  intro μ M X Y S H u hu
  let jet := cirInteriorTestOnGraph ν rate μ
  let a (v : cirClosedEnergyGraph ν rate μ) :=
    cx*‖X v‖^2 + cy*‖Y v‖^2 + ctail*‖H v‖^2 - cstate*‖S v‖^2
  let C := {v : cirClosedEnergyGraph ν rate μ | a v ≤ B v v}
  have ha : Continuous a :=
    ((continuous_const.mul (X.continuous.norm.pow 2)).add
      (continuous_const.mul (Y.continuous.norm.pow 2))).add
        (continuous_const.mul (H.continuous.norm.pow 2)) |>.sub
          (continuous_const.mul (S.continuous.norm.pow 2))
  have hB : Continuous (fun v : cirClosedEnergyGraph ν rate μ => B v v) :=
    B.continuous.clm_apply continuous_id
  have hC : IsClosed C := isClosed_le ha hB
  obtain ⟨v, -, hV⟩ := exists_cirCenteredEnergyGraph_galerkin_spans hν hr j heavy
  dsimp only at hV
  let V (n : ℕ) := Submodule.span ℝ ((fun i : Fin n => jet (v i)) '' univ)
  have hV' (n : ℕ) : V n ≤ jet.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, -, rfl⟩
    exact LinearMap.mem_range_self jet (v i)
  have hSub : (⋃ n, (V n : Set (cirClosedEnergyGraph ν rate μ))) ⊆ C := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨p, rfl⟩ := hV' n hn
    exact h p (hV.2.2.1 n hn)
  have hx : u ∈ closure (⋃ n, (V n : Set (cirClosedEnergyGraph ν rate μ))) := by
    rw [hV.2.2.2]
    exact hu
  exact closure_minimal hSub hC hx

end DufetelleMath.MathematicalFinance
