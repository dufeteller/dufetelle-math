/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Spatial
import LSV.Interval.EntropyCost
import LSV.Interval.PriceEnergy

/-!
# Differentiation on fibres and price sections

The tests in this calculation are defined on the entire plane.
-/

/-! ## Differentiation of the factor density -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

theorem plane_testDy_potential (φ : ι → PlaneTest d) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    testDy (plane_potentialTest φ v s) z = plane_potentialTest (fun i => (φ i).dy) v s z := by
  have he := testDy_spec (plane_potentialTest φ v s) z.1 z.2
  simp_rw [plane_potentialTest_apply] at he
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDy_spec (φ i).φ z.1 z.2).const_mul (v i))
  rw [plane_potentialTest_apply]
  exact he.unique (hh.div_const s)

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) (x : ℝ)

def plane_factorScore (y : ℝ) :=
  testDy (plane_potentialTest φ v A.scale) (x,y) - A.L / A.scale * P.Uy (A.t,y)

def plane_factorSlope (y : ℝ) :=
  testDy (testDy (plane_potentialTest φ v A.scale)) (x,y) - A.L / A.scale * P.Uyy (A.t,y)

theorem plane_factorScore_slow : P.Slow A.t (A.plane_factorScore φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub ((Potential.Slow.Uy P A.ht).const_mul A.ht _)

theorem plane_factorSlope_slow : P.Slow A.t (A.plane_factorSlope φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub ((Potential.Slow.Uyy P A.ht).const_mul A.ht _)

theorem plane_factorScore_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.plane_factorScore φ v x) (A.plane_factorSlope φ v x y) y :=
  (testDy_spec (testDy (plane_potentialTest φ v A.scale)) x y).sub
    ((P.dyy A.t A.ht y hy).const_mul _)

theorem plane_factorScore_section :
    SectionDerivative d.I (A.plane_factorScore φ v x) (A.plane_factorSlope φ v x) := by
  apply d.section_C1 (A.plane_factorScore_deriv φ v x)
  exact (((testDy (testDy (plane_potentialTest φ v A.scale))).property.1.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn).sub
    (continuousOn_const.mul ((P.continuous P.Uyy (by simp)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨A.ht,hy⟩)))

include hφ in
theorem plane_factor_exponent_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.fibre v x).exponent (A.plane_factorScore φ v x y) y := by
  have he : (A.fibre v x).z = fun w => plane_potentialTest φ v A.scale (x,w) := by
    funext w
    simp only [fibre,z,hφ,plane_potentialTest_apply,PlaneTest.bounded_apply]
  unfold Fibre.exponent
  rw [he]
  exact (testDy_spec (plane_potentialTest φ v A.scale) x y).sub ((P.dy A.t A.ht y hy).const_mul _)

include hφ in
theorem plane_factor_density_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.fibre v x).u ((A.fibre v x).u y * A.plane_factorScore φ v x y) y := by
  rw [Fibre.u,div_mul_eq_mul_div]
  exact (A.plane_factor_exponent_deriv φ hφ v x y hy).exp.div_const _

include hφ in
theorem plane_factor_density_section :
    SectionDerivative d.I (A.fibre v x).u
      (fun y => (A.fibre v x).u y * A.plane_factorScore φ v x y) :=
  d.section_C1 (A.plane_factor_density_deriv φ hφ v x)
    ((show ContinuousOn (A.fibre v x).u d.I from fun y hy =>
      (A.plane_factor_density_deriv φ hφ v x y hy).continuousAt.continuousWithinAt).mul
      (show ContinuousOn (A.plane_factorScore φ v x) d.I from fun y hy =>
        (A.plane_factorScore_deriv φ v x y hy).continuousAt.continuousWithinAt))

include hφ in
theorem plane_entropy_estimate :
    (A.fibre v x).entropy ≤ ∫ y, |A.plane_factorScore φ v x y| ∂(A.fibre v x).law :=
  (A.fibre v x).entropy_upper (A.plane_factor_density_section φ hφ v x) (A.plane_factorScore_slow φ v x)

end Family
end
end LSV.Interval

/-! ## Integration by parts in the factor coordinate -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι]

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) {x : ℝ}
  (h : B.Good A.t x)

include hφ h in
theorem plane_diagonal_parts :
    (∫ y, d.eta (A.t,x,y)^2 * A.plane_factorSlope φ v x y ∂(A.fibre v x).law) =
      -(∫ y, (D.aY (A.t,x,y) + A.plane_factorScore φ v x y * d.eta (A.t,x,y)^2) *
        A.plane_factorScore φ v x y ∂(A.fibre v x).law) :=
  (A.fibre v x).weighted_parts (A.plane_factor_density_section φ hφ v x)
    (A.plane_factorScore_slow φ v x) (B.basic_growth A.ht x).2.1 (h.growth A.ht).2.2.2.1
    (A.plane_factorScore_slow φ v x) (A.plane_factorSlope_slow φ v x) h.1 (A.plane_factorScore_section φ v x)

include hφ h in
theorem plane_mixed_parts (c : ℝ) :
    (∫ y, d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt (d.V (A.t,x,y)) *
      testDy (testDx (plane_potentialTest φ v A.scale)) (x,y) ∂(A.fibre v x).law) =
    -(∫ y, (D.kY (A.t,x,y) + A.plane_factorScore φ v x y *
        (d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt (d.V (A.t,x,y)))) *
      (testDx (plane_potentialTest φ v A.scale) (x,y) - c) ∂(A.fibre v x).law) := by
  let z := testDx (plane_potentialTest φ v A.scale)
  have he : SectionDerivative d.I (fun y => z (x,y) - c) (fun y => testDy z (x,y)) :=
    d.section_C1 (fun y _ => (testDy_spec z x y).sub_const c)
      ((testDy z).property.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨_,_,hη,hV,hρ⟩ := B.basic_growth A.ht x
  exact (A.fibre v x).weighted_parts (A.plane_factor_density_section φ hφ v x)
    (A.plane_factorScore_slow φ v x) ((hρ.mul hη).mul hV) (h.growth A.ht).2.2.2.2
    ((Potential.Slow.test P A.ht z x).sub (Potential.Slow.const P A.ht c))
    (Potential.Slow.test P A.ht (testDy z) x) h.2.1 he

end Family
end
end LSV.Interval

/-! ## Entropy controlled by the score -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

private theorem entropy_young {ε u t : ℝ} (hε : 0 < ε) (hu : 0 < u) (g : ℝ) :
    2*t*|g| ≤ ε*t^2*(u*g)^2 + ε⁻¹*(u⁻¹)^2 := by
  have hh := div_nonneg (sq_nonneg (ε*t*u*|g| - u⁻¹)) hε.le
  have he : (ε*t*u*|g| - u⁻¹)^2 / ε = ε*t^2*(u*g)^2 + ε⁻¹*(u⁻¹)^2 - 2*t*|g| := by
    rw [sub_sq, mul_pow (ε*t*u),sq_abs]
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ hh)

theorem Bounds.plane_entropy_cost (B : Bounds P D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (A : Family P ι) (φ : ι → PlaneTest d),
      A.test = (fun i => (φ i).bounded) → ∀ (v : ι → ℝ) (x : ℝ),
      2*A.t*(A.fibre v x).entropy ≤
        ε*A.t^2*(∫ y, (d.eta (A.t,x,y) * A.plane_factorScore φ v x y)^2 ∂(A.fibre v x).law) +
          C * (∫ y, P.R (A.t,y) ∂(A.fibre v x).law) := by
  obtain ⟨K,hK,h⟩ := B.inverse_factor
  refine ⟨ε⁻¹ * K,by positivity,fun ι _ A φ hφ v x => ?_⟩
  let F := A.fibre v x
  let g := A.plane_factorScore φ v x
  have he := (B.basic_growth A.ht x).2.2.1
  have hg := A.plane_factorScore_slow φ v x
  have hi := F.integrable_slow (he.mul hg).sq
  have hR : Integrable (fun y => P.R (A.t,y)) F.law := F.integrable_R
  have hb := A.plane_entropy_estimate φ hφ v x
  have hu := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) A.ht.1)
  refine hu.trans ?_
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hR.const_mul _)]
  apply integral_mono_ae ((F.integrable_slow hg).abs.const_mul _)
    ((hi.const_mul _).add (hR.const_mul _))
  filter_upwards [F.supported] with y hy
  refine (entropy_young (t := A.t) hε (d.eta_pos _ A.ht x y hy) (g y)).trans ?_
  simp only [Pi.add_apply, mul_assoc ε⁻¹]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h _ A.ht x y hy)
    (inv_pos.mpr hε).le) _

end
end LSV.Interval

/-! ## The tilted mean as a function of price -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def plane_tiltedDx := A.tiltedMean v (testDx (plane_potentialTest φ v A.scale)).val

def plane_tiltedRate (D : Directions d) (x : ℝ) :=
  let z := plane_potentialTest φ v A.scale
  A.tiltedMean v ((A.fibre 0 0).rawCurvature z D) x -
    A.plane_tiltedDx φ v x * A.tiltedMean v (D.rawSlope A.t z) x

include hφ in
theorem plane_raw_mass_eq (x : ℝ) :
    (A.fibre 0 0).rawMass (plane_potentialTest φ v A.scale) x =
      A.relativePartition v x * d.mean A.t x (A.fibre v x).law := by
  refine Eq.trans ?_ (A.plane_relative_average φ hφ v x (d.fibre A.t x))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

include hφ in
theorem plane_raw_mean_eq (B : Bounds P D) (g : ℝ × ℝ → ℝ) (x : ℝ) :
    (A.fibre 0 0).rawMean (plane_potentialTest φ v A.scale) g x =
      (A.fibre 0 0).rawMass (plane_potentialTest φ v A.scale) x * A.tiltedMean v g x := by
  rw [A.plane_raw_mass_eq φ hφ,mul_assoc,tiltedMean,← integral_const_mul,
    ← A.plane_relative_average φ hφ v x]
  have hp : 0 < d.mean A.t x (A.fibre v x).law := ((A.fibre v x).calibrated B x).2.1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change d.V (A.t,x,y) * _ * g (x,y) = _ *
    (d.mean A.t x (A.fibre v x).law *
    (d.V (A.t,x,y) / d.mean A.t x (A.fibre v x).law * g (x,y)))
  rw [← mul_assoc (d.mean _ _ _),mul_div_cancel₀ _ hp.ne']
  ring

include hφ in
theorem plane_tilted_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.plane_tiltedDx φ v) (A.plane_tiltedRate φ v D) := by
  let m := A.fibre 0 0
  let z := plane_potentialTest φ v A.scale
  have hp (x : ℝ) : 0 < m.rawMass z x := by
    rw [show m.rawMass z x = _ from A.plane_raw_mass_eq φ hφ v x]
    exact mul_pos (A.relative_positive v x) ((A.fibre v x).calibrated B x).2.1
  have he (g : ℝ × ℝ → ℝ) (x : ℝ) :
      m.rawMean z g x = m.rawMass z x * A.tiltedMean v g x := A.plane_raw_mean_eq φ hφ v B g x
  refine (m.raw_quotient h z).replace (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · dsimp only
    rw [he,mul_div_cancel_left₀ _ (hp x).ne']
    rfl
  · dsimp only
    rw [he,he,he]
    change _ = A.tiltedMean v (m.rawCurvature z D) x -
      A.tiltedMean v (testDx z).val x * A.tiltedMean v (D.rawSlope m.t z) x
    have := hp x
    field_simp

def plane_shift (x : ℝ) := A.plane_tiltedDx φ v x - A.plane_firstMean φ v x

def plane_shiftRate (D : Directions d) (x : ℝ) :=
  A.plane_tiltedRate φ v D x - (A.plane_secondMean φ v x - (A.plane_firstMean φ v x)^2)

include hφ in
theorem plane_first_section :
    SectionDerivative univ (A.plane_firstMean φ v)
      (fun x => A.plane_secondMean φ v x - (A.plane_firstMean φ v x)^2) := by
  have he : A.plane_firstMean φ v = fun x => deriv (A.deviation v) x / A.scale := by
    funext x
    rw [A.plane_spatial_dx φ hφ,mul_div_cancel_left₀ _ A.scale_pos.ne']
  have hc : ContDiff ℝ 1 (deriv (A.deviation v)) :=
    ((A.plane_spatial_test φ hφ v).1.of_le (show 1+1 ≤ (∞ : ℕ∞ω) by simp)).deriv'
  apply SectionDerivative.smooth_line
  · rw [he]
    exact hc.div_const _
  intro x
  have hh := ((hc.differentiable one_ne_zero x).hasDerivAt.div_const A.scale)
  rw [A.plane_spatial_dxx φ hφ,mul_div_cancel_left₀ _ A.scale_pos.ne'] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))

include hφ in
theorem plane_shift_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.plane_shift φ v) (A.plane_shiftRate φ v D) :=
  (A.plane_tilted_section φ hφ v h).sub (A.plane_first_section φ hφ v)

theorem plane_shift_compact : HasCompactSupport (A.plane_shift φ v) := by
  let u := testDx (plane_potentialTest φ v A.scale)
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image u.property.2 continuous_fst)
  intro x hx
  by_contra hn
  have he (y : ℝ) : u (x,y) = 0 := by
    by_contra h
    exact hn ⟨(x,y),subset_tsupport _ h,rfl⟩
  apply hx
  change (∫ y, d.weight A.t x (A.fibre v x).law y * u (x,y) ∂(A.fibre v x).law) -
    (∫ y, u (x,y) ∂(A.fibre v x).law) = 0
  simp only [he,mul_zero,integral_zero,sub_zero]

end Family
end
end LSV.Interval

/-! ## Centering under the physical and tilted laws -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d) (v : ι → ℝ)

def plane_priceScore (x y : ℝ) := testDx (plane_potentialTest φ v A.scale) (x,y) - A.plane_tiltedDx φ v x

theorem plane_priceScore_slow (x : ℝ) : P.Slow A.t (A.plane_priceScore φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub (Potential.Slow.const P A.ht _)

theorem plane_score_mean (x : ℝ) :
    (∫ y, A.plane_priceScore φ v x y ∂(A.fibre v x).law) = - A.plane_shift φ v x := by
  unfold plane_priceScore plane_shift plane_firstMean
  rw [integral_sub (test_integrable _ _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul,neg_sub]

theorem plane_tilted_center (B : Bounds P D) (x : ℝ) :
    (∫ y, d.weight A.t x (A.fibre v x).law y * A.plane_priceScore φ v x y
      ∂(A.fibre v x).law) = 0 := by
  let m := A.fibre v x
  have hw : P.Slow A.t (d.weight A.t x m.law) := m.weight_slow B x
  have he : (∫ y, d.weight A.t x m.law y ∂m.law) = 1 := (m.calibrated B x).2.2
  simp only [plane_priceScore,mul_sub]
  rw [integral_sub (m.integrable_slow (hw.mul (Potential.Slow.test P A.ht _ x)))
      ((m.integrable_slow hw).mul_const _),integral_mul_const,he,one_mul]
  exact sub_self _

def plane_tiltedCost (D : Directions d) (x y : ℝ) :=
  (A.plane_priceScore φ v x y + D.l (A.t,x,y)) * A.plane_priceScore φ v x y

theorem plane_tilted_rate_centered {x : ℝ} (h : B.Good A.t x) :
    A.plane_tiltedRate φ v D x =
      ∫ y, d.weight A.t x (A.fibre v x).law y *
        (testDx (testDx (plane_potentialTest φ v A.scale)) (x,y) + A.plane_tiltedCost φ v D x y)
        ∂(A.fibre v x).law := by
  let m := A.fibre v x
  let z := plane_potentialTest φ v A.scale
  let c := A.plane_tiltedDx φ v x
  let w := d.weight A.t x m.law
  let u := fun y => testDx z (x,y)
  let a := fun y => D.l (A.t,x,y) + u y
  let b := fun y => a y * u y + testDx (testDx z) (x,y)
  have hw : P.Slow A.t w := m.weight_slow B x
  have hu : P.Slow A.t u := Potential.Slow.test P A.ht _ _
  have ha : P.Slow A.t a := (h.growth A.ht).2.2.1.add hu
  have hb : P.Slow A.t b := (ha.mul hu).add (Potential.Slow.test P A.ht _ _)
  have hi := m.integrable_slow (hw.mul hb)
  have hj := (m.integrable_slow (hw.mul ha)).const_mul c
  have hk := (m.integrable_slow (hw.mul (A.plane_priceScore_slow φ v x))).const_mul c
  change (∫ y, w y * b y ∂m.law) - c * (∫ y, w y * a y ∂m.law) = _
  have hc : (∫ y, w y * A.plane_priceScore φ v x y ∂m.law) = 0 := A.plane_tilted_center φ v B x
  have he : (∫ y, c * (w y * A.plane_priceScore φ v x y) ∂m.law) = 0 := by
    rw [integral_const_mul,hc,mul_zero]
  have hs : Integrable (fun y => w y * b y - c * (w y * a y)) m.law := hi.sub hj
  rw [← integral_const_mul,← integral_sub hi hj,← sub_zero (∫ y,
    w y * b y - c * (w y * a y) ∂m.law),← he,← integral_sub hs hk]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [b,a,u,z,c,w,m,plane_tiltedCost,plane_priceScore]
  ring

end Family
end
end LSV.Interval

/-! ## Integration by parts in the price variable -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {H : Target d}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def plane_priceCorrection (D : Directions d) (H : Target d) (x S : ℝ) :=
  (H.ax (A.t,x) + d.a (A.t,x)*S) * A.plane_shift φ v x + d.a (A.t,x) * A.plane_shiftRate φ v D x

include hφ in
theorem plane_price_parts (Z : ScalarRealization H μ) (ht : A.t ∈ Ioc 0 d.T)
    (h : B.PriceTime A.t)
    (ha : SectionDerivative univ (fun x => d.a (A.t,x)) (fun x => H.ax (A.t,x))) :
    let r := fun x => A.plane_priceCorrection φ v D H x (Z.density.score (A.t,x))
    Integrable r (Z.Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Z.Q A.t : Measure ℝ)) = 0 := by
  let q := Z.density
  let r := fun x => A.plane_priceCorrection φ v D H x (q.score (A.t,x))
  have hq : SectionDerivative univ (fun x => q.q (A.t,x))
      (fun x => q.q (A.t,x) * q.score (A.t,x)) := by
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,EventuallyEq.rfl,Z.price_derivative ht⟩
  have hd : SectionDerivative univ
      (fun x => q.q (A.t,x) * d.a (A.t,x) * A.plane_shift φ v x)
      (fun x => q.q (A.t,x) * r x) := by
    refine ((hq.mul ha).mul (A.plane_shift_section φ hφ v h)).replace EventuallyEq.rfl
      (ae_of_all _ fun x => ?_)
    dsimp only [r,plane_priceCorrection]
    ring
  obtain ⟨hi,he⟩ := hd.compact_integral ((A.plane_shift_compact φ v).mul_left
    (f := fun x => q.q (A.t,x) * d.a (A.t,x)))
  have hm := (q.continuous _ ht).measurable.aemeasurable (μ := volume)
  have hn (x : ℝ) := (q.positive _ ht x).le
  change Integrable r (Z.Q A.t : Measure ℝ) ∧ (∫ x, r x ∂(Z.Q A.t : Measure ℝ)) = 0
  rw [← q.law A.t ht,integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_ofReal _ _ hm (ae_of_all _ hn)]
  simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using And.intro hi he

end Family
end
end LSV.Interval

/-! ## Factor contribution -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type*} [Fintype ι]

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) {x : ℝ} (h : B.Good A.t x)

def plane_factorGradient (x y : ℝ) := d.eta (A.t,x,y) * A.plane_factorScore φ v x y

def plane_priceGradient (x c y : ℝ) :=
  sqrt ((A.fibre v x).variance x y) * (testDx (plane_potentialTest φ v A.scale) (x,y) - c)

include hφ h in
theorem plane_diagonal_energy :
    (∫ y, d.b (A.t,x,y) * A.plane_factorScore φ v x y +
      (1/2:ℝ) * (d.eta (A.t,x,y)^2 * A.plane_factorSlope φ v x y) ∂(A.fibre v x).law) =
    ∫ y, -(1/2:ℝ) * (A.plane_factorGradient φ v x y)^2 +
      A.plane_factorGradient φ v x y * D.drift (A.t,x,y) ∂(A.fibre v x).law := by
  let f := A.fibre v x
  have hg := A.plane_factorScore_slow φ v x
  obtain ⟨hb,he,_,_,_⟩ := B.basic_growth A.ht x
  have hi := f.integrable_slow (hb.mul hg)
  have hj := f.integrable_slow (he.mul (A.plane_factorSlope_slow φ v x))
  have hk := f.integrable_slow (((h.growth A.ht).2.2.2.1.add (hg.mul he)).mul hg)
  rw [integral_add hi (hj.const_mul _),integral_const_mul,
    A.plane_diagonal_parts φ hφ v h,mul_neg,← neg_mul,← integral_const_mul,
    ← integral_add hi (hk.const_mul _)]
  apply integral_congr_ae
  filter_upwards [f.supported] with y hy
  have hn := (d.eta_pos _ A.ht x _ hy).ne'
  simp only [plane_factorGradient,Directions.drift]
  field_simp
  ring

include hφ h in
theorem plane_mixed_energy (H : Target d) (c : ℝ) :
    (∫ y, d.rho (A.t,x,y) * d.eta (A.t,x,y) * sqrt ((A.fibre v x).variance x y) *
      testDy (testDx (plane_potentialTest φ v A.scale)) (x,y) ∂(A.fibre v x).law) =
    -(∫ y, A.plane_priceGradient φ v x c y *
      (D.mixed (A.t,x,y) + d.rho (A.t,x,y) * A.plane_factorGradient φ v x y) ∂(A.fibre v x).law) := by
  let f := A.fibre v x
  let a := sqrt (d.a (A.t,x)) / sqrt (d.mean A.t x f.law)
  have hw (y : ℝ) : sqrt (f.variance x y) = a * sqrt (d.V (A.t,x,y)) := by
    have ha := H.amin_pos.le.trans (H.bounds _ A.ht x).1
    have hm : 0 ≤ d.mean A.t x f.law := (f.calibrated B x).2.1.le
    change sqrt (d.a (A.t,x) * (d.V (A.t,x,y) / d.mean A.t x f.law)) = _
    rw [sqrt_mul ha,sqrt_div' _ hm]
    unfold a
    ring
  have he := congrArg (a * ·) (A.plane_mixed_parts φ hφ v h c)
  simp only [mul_neg,← integral_const_mul] at he
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [hw]
    ring
  · apply integral_congr_ae
    filter_upwards [f.supported] with y hy
    have hn := (sqrt_pos.mpr (d.V_pos _ A.ht x y hy)).ne'
    simp only [plane_priceGradient,plane_factorGradient,Directions.mixed]
    rw [hw]
    field_simp

end Family
end
end LSV.Interval

/-! ## Price contribution -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d} {D : Directions d}
  {B : Bounds P D}

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def plane_priceWork (x y : ℝ) :=
  let z := plane_potentialTest φ v A.scale
  (A.fibre v x).variance x y / 2 * (testDx (testDx z) (x,y) - testDx z (x,y))

def plane_priceLoss (D : Directions d) (H : Target d) (x S y : ℝ) :=
  -((A.fibre v x).variance x y / 2) * A.plane_tiltedCost φ v D x y +
    H.current A.t x S / 2 * A.plane_priceScore φ v x y

theorem plane_cost_slow {x : ℝ} (h : B.Good A.t x) : P.Slow A.t (A.plane_tiltedCost φ v D x) :=
  ((A.plane_priceScore_slow φ v x).add (h.growth A.ht).2.2.1).mul (A.plane_priceScore_slow φ v x)

theorem plane_work_average {x : ℝ} (h : B.Good A.t x) :
    (∫ y, A.plane_priceWork φ v x y ∂(A.fibre v x).law) = d.a (A.t,x)/2 *
      (A.plane_tiltedRate φ v D x - A.plane_tiltedDx φ v x -
        ∫ y, d.weight A.t x (A.fibre v x).law y * A.plane_tiltedCost φ v D x y
          ∂(A.fibre v x).law) := by
  let m := A.fibre v x
  let w := d.weight A.t x m.law
  let z := plane_potentialTest φ v A.scale
  have hw : P.Slow A.t w := m.weight_slow B x
  have hi := m.integrable_slow (hw.mul (Potential.Slow.test P A.ht (testDx (testDx z)) x))
  have hj := m.integrable_slow (hw.mul (Potential.Slow.test P A.ht (testDx z) x))
  have hk := m.integrable_slow (hw.mul (A.plane_cost_slow φ v h))
  rw [A.plane_tilted_rate_centered φ v h]
  simp only [mul_add]
  rw [integral_add hi hk,add_sub_right_comm,add_sub_cancel_right]
  change _ = _ * ((∫ y, w y * testDx (testDx z) (x,y) ∂m.law) -
    ∫ y, w y * testDx z (x,y) ∂m.law)
  rw [← integral_sub hi hj,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [plane_priceWork,Fibre.variance,w,z,m,fibre]
  ring

include hφ in
theorem plane_price_energy {x : ℝ} (h : B.Good A.t x) (H : Target d) (S : ℝ) :
    A.scale * (∫ y, A.plane_priceWork φ v x y ∂(A.fibre v x).law) -
      d.a (A.t,x)/2 * A.spatial v x - A.scale/2 * A.plane_priceCorrection φ v D H x S =
      A.scale * ∫ y, A.plane_priceLoss φ v D H x S y ∂(A.fibre v x).law := by
  let m := A.fibre v x
  let w := d.weight A.t x m.law
  have hw : P.Slow A.t w := m.weight_slow B x
  have hi := m.integrable_slow (hw.mul (A.plane_cost_slow φ v h))
  have hj := m.integrable_slow (A.plane_priceScore_slow φ v x)
  have he (y : ℝ) : A.plane_priceLoss φ v D H x S y =
      -(d.a (A.t,x)/2) * (w y * A.plane_tiltedCost φ v D x y) +
      H.current A.t x S/2 * A.plane_priceScore φ v x y := by
    dsimp only [plane_priceLoss,Fibre.variance,w,m,fibre]
    ring
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,A.plane_score_mean φ v,A.plane_work_average φ v h,A.plane_spatial_formula φ hφ]
  dsimp only [plane_priceCorrection,plane_shiftRate,plane_shift,Target.current,w,m]
  ring

end Family
end
end LSV.Interval
