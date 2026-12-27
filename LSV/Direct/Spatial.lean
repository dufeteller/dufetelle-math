/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.PlaneTest
import LSV.Interval.FrozenPotential

/-!
# Spatial derivatives and the frozen scalar increment

The tests in this calculation are defined on the entire plane.
-/

/-! ## Relative partition function -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}

def plane_potentialTest (φ : ι → PlaneTest d) (v : ι → ℝ) (s : ℝ) : smoothCompactTests :=
  ∑ i, (v i / s) • (φ i).φ

theorem plane_potentialTest_apply (φ : ι → PlaneTest d) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    plane_potentialTest φ v s z = (∑ i, v i * (φ i).φ z) / s := by
  change smoothTestValue (plane_potentialTest φ v s) z = _
  rw [plane_potentialTest,map_sum,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  rfl

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

include hφ in
theorem plane_relative_formula (x : ℝ) :
    A.relativePartition v x =
      projectTest (A.fibre 0 0).law (exponentialTest (plane_potentialTest φ v A.scale)) x + 1 := by
  let f := exponentialTest (plane_potentialTest φ v A.scale)
  let m := A.fibre 0 0
  have he (y : ℝ) : m.u y * (f (x,y) + 1) = exp ((A.fibre v x).exponent y) / m.Z := by
    have hz : plane_potentialTest φ v A.scale (x,y) = A.z v x y := by
      simp only [plane_potentialTest_apply,z,hφ,PlaneTest.bounded_apply]
    have h₀ : m.exponent y + A.z v x y = (A.fibre v x).exponent y := by
      simp only [m,Fibre.exponent,fibre,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div]
      ring
    change exp (m.exponent y) / m.Z * (exp (plane_potentialTest φ v A.scale (x,y)) - 1 + 1) = _
    rw [sub_add_cancel,hz,div_mul_eq_mul_div,← exp_add,h₀]
  have hi := test_integrable m.law f x
  have hh : projectTest m.law f x + 1 = ∫ y, f (x,y) + 1 ∂m.law := by
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  change _ = projectTest m.law f x + 1
  rw [hh,m.average]
  simp_rw [he]
  rw [integral_div]
  rfl

include hφ in
theorem plane_spatial_test :
    ContDiff ℝ ∞ (A.deviation v) ∧ HasCompactSupport (A.deviation v) := by
  let f := exponentialTest (plane_potentialTest φ v A.scale)
  let g := projectTest (A.fibre 0 0).law f
  have he : A.relativePartition v = fun x => g x + 1 := funext (A.plane_relative_formula φ hφ v)
  have hc : ContDiff ℝ ∞ (A.relativePartition v) := by
    rw [he]
    exact (projectTest_smooth _ _).add contDiff_const
  have hh : A.deviation v = fun x => A.scale * log (A.relativePartition v x) :=
    funext (A.deviation_formula v)
  rw [hh]
  refine ⟨contDiff_const.mul (hc.log (fun x => (A.relative_positive v x).ne')),?_⟩
  rw [he]
  exact (projectTest_compact (A.fibre 0 0).law f).comp_left
    (g := fun u => A.scale * log (u+1)) (by simp)

end Family
end
end LSV.Interval

/-! ## Two price derivatives -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem plane_testDx_potential {d : Model} {ι : Type*} [Fintype ι] (φ : ι → PlaneTest d)
    (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    testDx (plane_potentialTest φ v s) z = plane_potentialTest (fun i => (φ i).dx) v s z := by
  have he := testDx_spec (plane_potentialTest φ v s) z.1 z.2
  simp_rw [plane_potentialTest_apply] at he
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDx_spec (φ i).φ z.1 z.2).const_mul (v i))
  rw [plane_potentialTest_apply]
  exact he.unique (hh.div_const s)

namespace Family
variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

include hφ in
theorem plane_relative_average (x : ℝ) (h : ℝ → ℝ) :
    (∫ y, exp (plane_potentialTest φ v A.scale (x,y)) * h y ∂(A.fibre 0 0).law) =
      A.relativePartition v x * ∫ y, h y ∂(A.fibre v x).law := by
  rw [Fibre.average,Fibre.average,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hz : plane_potentialTest φ v A.scale (x,y) = A.z v x y := by
    simp only [plane_potentialTest_apply,z,hφ,PlaneTest.bounded_apply]
  have h₀ : (A.fibre 0 0).exponent y + A.z v x y = (A.fibre v x).exponent y := by
    simp only [Fibre.exponent,fibre,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div]
    ring
  dsimp only [Fibre.u,relativePartition]
  rw [hz,← mul_assoc,div_mul_eq_mul_div,← exp_add,h₀]
  have h₁ := (A.fibre v x).Z_pos
  have h₂ := (A.fibre 0 0).Z_pos
  field_simp

def plane_firstMean (x : ℝ) :=
  ∫ y, testDx (plane_potentialTest φ v A.scale) (x,y) ∂(A.fibre v x).law

def plane_secondMean (x : ℝ) :=
  let f := plane_potentialTest φ v A.scale
  ∫ y, testDx (testDx f) (x,y) + (testDx f (x,y))^2 ∂(A.fibre v x).law

include hφ in
theorem plane_relative_dx (x : ℝ) :
    HasDerivAt (A.relativePartition v)
      (A.relativePartition v x * A.plane_firstMean φ v x) x := by
  let f := exponentialTest (plane_potentialTest φ v A.scale)
  have he : projectTest (A.fibre 0 0).law (testDx f) x =
      A.relativePartition v x * A.plane_firstMean φ v x := by
    simp only [projectTest,f,testDx_exp]
    exact A.plane_relative_average φ hφ v x _
  have hh := (projectTest_derivative (A.fibre 0 0).law f x).add_const 1
  rw [he] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (A.plane_relative_formula φ hφ v))

include hφ in
theorem plane_relative_dxx (x : ℝ) :
    HasDerivAt (deriv (A.relativePartition v))
      (A.relativePartition v x * A.plane_secondMean φ v x) x := by
  let f := exponentialTest (plane_potentialTest φ v A.scale)
  have he : projectTest (A.fibre 0 0).law (testDx (testDx f)) x =
      A.relativePartition v x * A.plane_secondMean φ v x := by
    simp only [projectTest,f,testDxx_exp]
    exact A.plane_relative_average φ hφ v x _
  have hh := projectTest_derivative (A.fibre 0 0).law (testDx f) x
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro u
  rw [show A.relativePartition v =
    fun x => projectTest (A.fibre 0 0).law f x + 1 from funext (A.plane_relative_formula φ hφ v)]
  exact ((projectTest_derivative _ _ _).add_const _).deriv

include hφ in
theorem plane_spatial_dx (x : ℝ) :
    deriv (A.deviation v) x = A.scale * A.plane_firstMean φ v x := by
  have hp := A.relative_positive v x
  have he := ((A.plane_relative_dx φ hφ v x).log hp.ne').const_mul A.scale
  rw [mul_div_cancel_left₀ _ hp.ne'] at he
  exact (he.congr_of_eventuallyEq (Eventually.of_forall (A.deviation_formula v))).deriv

include hφ in
theorem plane_spatial_dxx (x : ℝ) :
    deriv (deriv (A.deviation v)) x =
      A.scale * (A.plane_secondMean φ v x - (A.plane_firstMean φ v x)^2) := by
  have hp := A.relative_positive v x
  have h₁ := A.plane_relative_dx φ hφ v x
  have h₂ := A.plane_relative_dxx φ hφ v x
  have he : deriv (A.deviation v) =
      fun u => A.scale * ((deriv (A.relativePartition v) / A.relativePartition v) u) := by
    funext u
    rw [A.plane_spatial_dx φ hφ,Pi.div_apply,(A.plane_relative_dx φ hφ v u).deriv,
      mul_div_cancel_left₀ _ (A.relative_positive v u).ne']
  rw [he,((h₂.div h₁ hp.ne').const_mul A.scale).deriv,h₁.deriv]
  field_simp

end Family
end
end LSV.Interval

/-! ## The spatial generator at fixed parameters -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Family
variable (A : Family P ι) (φ : ι → PlaneTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

include hφ in
theorem plane_spatial_formula (x : ℝ) : A.spatial v x =
    A.scale * (A.plane_secondMean φ v x - (A.plane_firstMean φ v x)^2) - A.scale * A.plane_firstMean φ v x := by
  rw [spatial,A.plane_spatial_dxx φ hφ,A.plane_spatial_dx φ hφ]

include hφ in
theorem plane_spatial_regular :
    Continuous (A.spatial v) ∧ HasCompactSupport (A.spatial v) := by
  obtain ⟨hs,hk⟩ := A.plane_spatial_test φ hφ v
  have h₁ := (contDiff_infty_iff_deriv.mp hs).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  exact ⟨h₂.continuous.sub h₁.continuous,hk.deriv.deriv.sub hk.deriv⟩

include hφ in
theorem plane_scalar_increment (H : Target d) {Q : ℝ → ProbabilityMeasure ℝ}
    (hq : HasScalarScoreDensityCurve Q d.a d.T) :
    IntegrableOn (d.priceAverage Q (A.spatial v)) (Icc 0 d.T) ∧
    ∀ s ∈ Icc 0 d.T, ∀ t ∈ Icc 0 d.T, s ≤ t →
      (∫ x, A.psi v x ∂(Q t : Measure ℝ)) - (∫ x, A.psi v x ∂(Q s : Measure ℝ)) =
        ∫ r in Ioc s t, d.priceAverage Q (A.spatial v) r := by
  obtain ⟨hc,_,_,_,_,_,_,heq⟩ := hq
  obtain ⟨hs,hk⟩ := A.plane_spatial_test φ hφ v
  obtain ⟨hsc,hsk⟩ := A.plane_spatial_regular φ hφ v
  obtain ⟨C,hC⟩ := hsk.exists_bound_of_continuous hsc
  have hi : IntegrableOn (d.priceAverage Q (A.spatial v)) (Icc 0 d.T) :=
    H.priceAverage_integrable hc (g := fun w => A.spatial v w.2)
      (hsc.measurable.comp measurable_snd) le_rfl (fun _ _ => hC)
  have hh (s : ℝ) (hs' : s ∈ Icc 0 d.T) :
      (∫ x, A.psi v x ∂(Q s : Measure ℝ)) - A.psi 0 0 =
      (∫ x, A.deviation v x ∂(Q 0 : Measure ℝ)) +
        ∫ r in Ioc 0 s, d.priceAverage Q (A.spatial v) r := by
    have he := heq (A.deviation v) hs hk s hs'
    rw [intervalIntegral.integral_of_le hs'.1] at he
    refine Eq.trans ?_ he
    unfold deviation
    rw [integral_sub (A.psi_integrable (Q s) v) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  refine ⟨hi,fun s hs' t ht hst => ?_⟩
  rw [← primitive_increment hi hs' ht hst]
  linarith [hh s hs',hh t ht]

end Family
end
end LSV.Interval

/-! ## Continuity and boundedness on parameter balls -/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

namespace Window
variable (W : Window P ι)

def plane_scaled (φ : ι → PlaneTest d) (w : Parameter ι) (y : ℝ) :=
  plane_potentialTest φ w.2.1 ((W.time w.1)^2) (w.2.2,y)

theorem plane_scaled_continuous (φ : ι → PlaneTest d) (y : ℝ) :
    Continuous (fun w => W.plane_scaled φ w y) := by
  simp only [plane_scaled,plane_potentialTest_apply]
  have ht := W.time_continuous
  have hn (s : ℝ) : W.time s ≠ 0 := (W.time_pos s).ne'
  have hc (i : ι) := (φ i).φ.property.1.continuous
  fun_prop (disch := simp [hn])

theorem plane_scaled_measurable (φ : ι → PlaneTest d) (w : Parameter ι) :
    Measurable (W.plane_scaled φ w) :=
  (plane_potentialTest φ w.2.1 ((W.time w.1)^2)).property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

theorem plane_scaled_bounded (φ : ι → PlaneTest d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Parameter ι, ‖w.2.1‖ ≤ M → ∀ y, ‖W.plane_scaled φ w y‖ ≤ B := by
  let V : Window P ι := {W with test := fun i => (φ i).bounded}
  refine ⟨V.radius M,V.radius_nonneg hM,fun w hw y => ?_⟩
  rw [Real.norm_eq_abs,plane_scaled,plane_potentialTest_apply]
  exact ((V.family w.1).z_bound hw w.2.2 y).trans (V.bound_le w.1 hM)

theorem plane_spatial_continuous (φ : ι → PlaneTest d)
    (hφ : W.test = fun i => (φ i).bounded) : Continuous W.spatial := by
  let g := W.plane_scaled (fun i => (φ i).dx)
  let h := W.plane_scaled (fun i => (φ i).dx.dx)
  have hg (y : ℝ) : Continuous (fun w => g w y) := W.plane_scaled_continuous _ _
  have hh (y : ℝ) : Continuous (fun w => h w y) := W.plane_scaled_continuous _ _
  have hc₁ := W.average_continuous g (W.plane_scaled_measurable _) hg (W.plane_scaled_bounded _)
  have hc₂ := W.average_continuous (fun w y => h w y + (g w y)^2)
    (fun w => (W.plane_scaled_measurable _ w).add ((W.plane_scaled_measurable _ w).pow_const 2))
    (fun y => (hh y).add ((hg y).pow 2)) (by
      intro M hM
      obtain ⟨C,hC,hg'⟩ := W.plane_scaled_bounded (fun i => (φ i).dx) M hM
      obtain ⟨B,hB,hh'⟩ := W.plane_scaled_bounded (fun i => (φ i).dx.dx) M hM
      refine ⟨B+C^2,by positivity,fun w hw y => ?_⟩
      refine (norm_add_le _ _).trans (add_le_add (hh' w hw y) ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg' w hw y) _)
  have ht := (W.time_continuous.comp (continuous_fst (Y := (ι → ℝ) × ℝ))).pow 2
  have he (w : Parameter ι) : W.spatial w =
      (W.time w.1)^2 * ((∫ y, h w y + (g w y)^2 ∂(W.atParam w).law) -
        (∫ y, g w y ∂(W.atParam w).law)^2) -
      (W.time w.1)^2 * (∫ y, g w y ∂(W.atParam w).law) := by
    rw [spatial,(W.family w.1).plane_spatial_formula φ hφ]
    have hdx : testDx (plane_potentialTest φ w.2.1 (W.family w.1).scale) =
        plane_potentialTest (fun i => (φ i).dx) w.2.1 (W.family w.1).scale :=
      Subtype.ext (funext (plane_testDx_potential φ _ _))
    simp only [Family.plane_firstMean,Family.plane_secondMean,hdx,plane_testDx_potential]
    rfl
  rw [show W.spatial = _ from funext he]
  exact (ht.mul (hc₂.sub (hc₁.pow 2))).sub (ht.mul hc₁)

end Window
end
end LSV.Interval

/-! ## Compact support in the price variable -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*}

variable [Fintype ι] {d : Model} {P : Potential d}

namespace Window
variable (W : Window P ι)

theorem plane_control (φ : ι → PlaneTest d) (hφ : W.test = fun i => (φ i).bounded) :
    Controlled W.temporal ∧ Controlled W.spatial := by
  let K := ⋃ i, Prod.fst '' tsupport ((φ i).φ : ℝ × ℝ → ℝ)
  have hk : IsCompact K :=
    isCompact_iUnion fun i => IsCompact.image (φ i).φ.property.2 continuous_fst
  obtain ⟨M,hM⟩ := hk.bddAbove
  let y := M + 1
  have hy : y ∉ K := fun h => (show M < y by unfold y; linarith).not_ge (hM h)
  have he (x : ℝ) (hx : x ∉ K) (s : ℝ) (v : ι → ℝ) :
      W.atParam (s,v,x) = W.atParam (s,0,0) := by
    have hz (i : ι) (u : ℝ) : W.test i (x,u) = 0 := by
      rw [hφ,PlaneTest.bounded_apply]
      by_contra hn
      exact hx (mem_iUnion.mpr ⟨i,(x,u),subset_tsupport _ hn,rfl⟩)
    have h₀ : (W.family s).z v x = (W.family s).z 0 0 := by
      funext u
      simp only [Family.z,family,hz,mul_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    change (W.family s).fibre v x = (W.family s).fibre 0 0
    unfold Family.fibre
    congr 1
  have hs (x : ℝ) (hx : x ∉ K) (s : ℝ) (v : ι → ℝ) : W.spatial (s,v,x) = 0 := by
    have h₀ : (W.family s).deviation v =ᶠ[𝓝 x] 0 := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with u hu
      change (W.family s).scale * log (W.atParam (s,v,u)).Z -
        (W.family s).scale * log (W.atParam (s,0,0)).Z = 0
      rw [he u hu,sub_self]
    change deriv (deriv ((W.family s).deviation v)) x - deriv ((W.family s).deviation v) x = 0
    rw [h₀.deriv.deriv.eq_of_nhds,h₀.deriv.eq_of_nhds]
    simp
  constructor
  · refine ⟨W.temporal_continuous,insert y K,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ K
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    refine ⟨y,mem_insert _ _,fun t v => ?_⟩
    rw [W.temporal_formula,W.temporal_formula,he x h,he y hy]
  · refine ⟨W.plane_spatial_continuous φ hφ,insert y K,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ K
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    exact ⟨y,mem_insert _ _,fun t v => (hs x h t v).trans (hs _ hy t v).symm⟩

end Window
end
end LSV.Interval

/-! ## Testing the scalar equation -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

namespace Window
variable (W : Window P ι)

variable (Z : ScalarRealization A μ)

theorem plane_frozen_increment (φ : ι → PlaneTest d)
    (hφ : W.test = fun i => (φ i).bounded) (v : ι → ℝ) :
    ∀ t ∈ Icc W.τ d.T, W.frozen Z.Q t v - W.frozen Z.Q W.τ v =
      ∫ s in Ioc W.τ t, W.frozenRate Z.Q s v := by
  obtain ⟨hc,hg⟩ := W.plane_control φ hφ
  let F (t s : ℝ) := ∫ x, (W.family s).psi v x ∂(Z.Q t : Measure ℝ)
  let G (r s : ℝ) := d.priceAverage Z.Q (fun x => W.spatial (s,v,x)) r
  let H (r t : ℝ) := ∫ x, W.temporal (r,v,x) ∂(Z.Q t : Measure ℝ)
  have hG := hg.weighted_diagonal A Z.Q W.hτ.1.le continuous_snd (continuous_const (y := v))
  have hH : Continuous (Function.uncurry H) :=
    hc.path_average d.T_pos.le Z.ν continuous_fst continuous_snd continuous_const
  refine diagonal_increment W.hτ.2 F G H ?_
    (W.frozenRate_integrable Z hc hg (v := fun _ => v) continuous_const) hG
    (NearDiagonal.of_continuous hH) ?_ ?_
  · intro u _
    have hi := hg.weighted_integrable A Z.Q W.hτ.1.le
      Z.equation.1 (continuous_const (y := u)) (continuous_const (y := v))
    exact ⟨hi,(hH.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc⟩
  · intro s hs t ht hst
    exact ((W.family s).plane_scalar_increment φ hφ v A Z.equation).2
      s ⟨W.hτ.1.le.trans hs.1,hs.2⟩ t ⟨W.hτ.1.le.trans ht.1,ht.2⟩ hst
  · intro s hs t ht hst
    exact W.time_increment hc v (Z.Q t) hs ht hst

end Window
end
end LSV.Interval
