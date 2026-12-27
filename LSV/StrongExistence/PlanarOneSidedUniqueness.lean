/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.AdaptedPlanarExit
import LSV.StrongExistence.SpecifiedTwoDriverEquation
import LSV.StrongExistence.OneSidedPlanarComparison
import LSV.StrongExistence.StoppedTwoDriverComparison

/-! Compact localization for continuous planar fixed-coefficient equations
with a one-sided drift estimate in the second coordinate. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV

/-- A common bound on the three scalar coefficient values. -/
def TwoDriverScalarCoefficients.BoundedAt (c : TwoDriverScalarCoefficients)
    (A : ℝ) (t : ℝ) (z : ℝ × ℝ) : Prop :=
  |c.drift (t,z)| ≤ A ∧ |c.diffusion₁ (t,z)| ≤ A ∧ |c.diffusion₂ (t,z)| ≤ A

/-- Compact bounds, the spatial modulus of the diffusions and first drift,
and the signed modulus of the second drift. -/
def PlanarLocalOneSidedBounds (T : ℝ) (p f : TwoDriverScalarCoefficients) : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ (A : ℝ) (L ell : ℝ → ℝ), 0 ≤ A ∧ MemLp L 2 (volume.restrict (Ioc 0 T)) ∧
      IntegrableOn ell (Ioc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        0 ≤ L t ∧ 0 ≤ ell t ∧
        (∀ z, ‖z‖ ≤ R → p.BoundedAt A t z ∧ f.BoundedAt A t z) ∧
        ∀ z z', ‖z‖ ≤ R → ‖z'‖ ≤ R →
          |p.drift (t,z)-p.drift (t,z')| ≤ L t * ‖z-z'‖ ∧
          (p.diffusion₁ (t,z)-p.diffusion₁ (t,z'))^2 +
            (p.diffusion₂ (t,z)-p.diffusion₂ (t,z'))^2 +
            (f.diffusion₁ (t,z)-f.diffusion₁ (t,z'))^2 +
            (f.diffusion₂ (t,z)-f.diffusion₂ (t,z'))^2 ≤ (L t)^2 * ‖z-z'‖^2 ∧
          (z.2-z'.2)*(f.drift (t,z)-f.drift (t,z')) ≤ ell t * (z.2-z'.2)^2

/-- A continuous state remains in a compact ball; its drift therefore
has a pathwise Lebesgue integral under the compact coefficient bounds. -/
theorem PlanarLocalOneSidedBounds.integrable_drift
    {T : ℝ} (hT : 0 ≤ T) {p f : TwoDriverScalarCoefficients}
    (hreg : PlanarLocalOneSidedBounds T p f)
    (c : TwoDriverScalarCoefficients)
    (hp : ∀ A t z, p.BoundedAt A t z ∧ f.BoundedAt A t z → c.BoundedAt A t z)
    (S : VectorPath T) :
    IntegrableOn (fun s => c.drift (s,S (scalarTimeClamp T hT s))) (Ioc 0 T) := by
  let clamp := scalarTimeClamp T hT
  let ν := volume.restrict (Ioc 0 T)
  obtain ⟨A,M,l,hA,_,_,h⟩ := hreg (‖S‖+1) (by positivity)
  apply (integrable_const A : Integrable (fun _ : ℝ => A) ν).mono'
  · exact (c.drift_measurable.comp
      (measurable_id.prodMk (S.continuous.measurable.comp clamp.continuous.measurable))).aestronglyMeasurable
  · filter_upwards [h] with t ht
    rw [Real.norm_eq_abs]
    exact (hp A t _ (ht.2.2.1 _ ((S.norm_coe_le_norm _).trans (by linarith)))).1

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}

private def planarCoordinateDifference (i : ℝ × ℝ → ℝ) (hi : Continuous i)
    (X Y : Ω → VectorPath d.T) (ξ : Ω) : C(Icc (0 : ℝ) d.T, ℝ) :=
  ⟨fun t => i (X ξ t)-i (Y ξ t), (hi.comp (X ξ).continuous).sub (hi.comp (Y ξ).continuous)⟩

/-- Stopped difference for two solutions with pathwise integrable drifts.
No bound on the drift outside the localization domain is needed. -/
theorem HasTwoDriverCoordinate.stopped_difference_of_integrable
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    (c : TwoDriverScalarCoefficients) (i : ℝ × ℝ → ℝ) (hi : Continuous i)
    (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t)) (hYa : StronglyAdapted ℱ (fun t ξ => Y ξ t))
    (U V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U) (hV : FiniteHorizonBrownian d.T hT.le μ ℱ V)
    (hUc : ∀ ξ, Continuous (U · ξ)) (hVc : ∀ ξ, Continuous (V · ξ))
    (hUV : Martingale (fun t ξ => U t ξ * V t ξ) ℱ μ)
    (hX : d.HasTwoDriverCoordinate hT.le c i μ ℱ X U V)
    (hY : d.HasTwoDriverCoordinate hT.le c i μ ℱ Y U V)
    (hDX : ∀ᵐ ξ ∂μ, IntegrableOn
      (fun r => c.drift (r,X ξ (scalarTimeClamp d.T hT.le r))) (Ioc 0 d.T))
    (hDY : ∀ᵐ ξ ∂μ, IntegrableOn
      (fun r => c.drift (r,Y ξ (scalarTimeClamp d.T hT.le r))) (Ioc 0 d.T))
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hS : ∀ᵐ ξ ∂μ, ∀ t, |i (X ξ (min t (τ ξ)))-i (Y ξ (min t (τ ξ)))| ≤ R)
    (hbd : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)),
      z.2 ≤ (τ z.1).val →
        c.BoundedAt A z.2 (X z.1 (scalarTimeClamp d.T hT.le z.2)) ∧
        c.BoundedAt A z.2 (Y z.1 (scalarTimeClamp d.T hT.le z.2))) :
    let clamp := scalarTimeClamp d.T hT.le
    ∃ Q : BoundedScalarItoData μ ℱ (2*R+(2*A)*d.T) (2*A),
      Q.state = (fun t ξ => i (X ξ (min t (τ ξ)))-i (Y ξ (min t (τ ξ)))) ∧
      ∀ s ∈ Ioc 0 d.T, ∀ ξ,
        let x := X ξ (clamp s)
        let y := Y ξ (clamp s)
        Q.drift s ξ = d.stoppedBracketDensity (fun r w =>
          c.drift (r,X w (clamp r))-c.drift (r,Y w (clamp r))) τ s ξ ∧
        (Q.diff s ξ)^2 = ((c.diffusion₁ (s,x)-c.diffusion₁ (s,y))^2 +
          (c.diffusion₂ (s,x)-c.diffusion₂ (s,y))^2) *
          d.stoppedBracketDensity (fun _ _ => 1) τ s ξ := by
  intro clamp
  let Z := planarCoordinateDifference i hi X Y
  let b := fun r ξ => c.drift (r,X ξ (clamp r))-c.drift (r,Y ξ (clamp r))
  have hZa : StronglyAdapted ℱ (fun t ξ => Z ξ t) := fun t =>
    (hi.comp_stronglyMeasurable (hXa t)).sub (hi.comp_stronglyMeasurable (hYa t))
  have hm (W : Ω → VectorPath d.T) (hWa : StronglyAdapted ℱ (fun t ξ => W ξ t)) :
      Measurable (fun z : ℝ × Ω => c.drift (z.1,W z.2 (clamp z.1))) := by
    have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2
      (fun t => ((hWa t).mono (ℱ.le t)).measurable)
    exact c.drift_measurable.comp (measurable_fst.prodMk (continuous_eval.measurable.comp
      ((hWm.comp measurable_snd).prodMk (clamp.continuous.measurable.comp measurable_fst))))
  obtain ⟨J₁,K₁,hJ₁,hK₁,hEX⟩ := hX
  obtain ⟨J₂,K₂,hJ₂,hK₂,hEY⟩ := hY
  have hEZ : ∀ᵐ ξ ∂μ, ∀ t, Z ξ t = Z ξ ⟨0,le_rfl,hT.le⟩+
      ((J₁ ξ t-J₂ ξ t)+(K₁ ξ t-K₂ ξ t)) + ∫ r in Ioc 0 t.val,b r ξ := by
    filter_upwards [hEX,hEY,hDX,hDY] with ξ hX hY hdx hdy t
    have ht : Ioc 0 t.val ⊆ Ioc 0 d.T := Ioc_subset_Ioc_right t.2.2
    dsimp only [Z,planarCoordinateDifference,ContinuousMap.coe_mk,b]
    rw [integral_sub (hdx.mono_set ht) (hdy.mono_set ht), hX t, hY t]
    unfold planarPathCoefficientIntegral
    ring
  have hprogX := adapted_path_coefficient_progressive ℱ X hXa
  have hprogY := adapted_path_coefficient_progressive ℱ Y hYa
  obtain ⟨Q,hstate,hb,hq⟩ :=
    exists_stopped_two_driver_difference_ito_data (hT := hT) hc U V _ _ _ _
      hU hV hUc hVc hUV (hprogX _ c.diffusion₁_measurable) (hprogY _ c.diffusion₁_measurable)
      (hprogX _ c.diffusion₂_measurable) (hprogY _ c.diffusion₂_measurable) Z J₁ J₂ K₁ K₂
      hZa hJ₁ hJ₂ hK₁ hK₂ b ((hm X hXa).sub (hm Y hYa)) hEZ τ hτ R (2*A) A hR
      (by positivity) hA hS (by
        filter_upwards [hbd,Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
          with z h hz hbz
        obtain ⟨⟨hbx,hx₁,hx₂⟩,⟨hby,hy₁,hy₂⟩⟩ := h hbz
        have ht := scalarTimeClamp_value d.T hT.le z.2 (Ioc_subset_Icc_self hz)
        exact ⟨(abs_sub _ _).trans ((add_le_add hbx hby).trans_eq (by ring)),
          by simpa only [progressiveRealExtension,ht] using hx₁,
          by simpa only [progressiveRealExtension,ht] using hy₁,
          by simpa only [progressiveRealExtension,ht] using hx₂,
          by simpa only [progressiveRealExtension,ht] using hy₂⟩)
  refine ⟨Q,hstate,fun s hs ξ => ⟨congrFun (congrFun hb s) ξ,?_⟩⟩
  simpa only [progressiveRealExtension, scalarTimeClamp_value d.T hT.le s (Ioc_subset_Icc_self hs)]
    using hq s ξ

set_option maxHeartbeats 5500000 in
/-- Fixed-coefficient pathwise uniqueness for planar equations with the same
two Brownian inputs and the same initial state. No marginal is prescribed. -/
theorem planar_pathwise_unique_of_local_one_sided
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (p f : TwoDriverScalarCoefficients)
    (hreg : PlanarLocalOneSidedBounds d.T p f)
    (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ξ => X ξ t)) (hYa : StronglyAdapted ℱ (fun t ξ => Y ξ t))
    (U V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U) (hV : FiniteHorizonBrownian d.T hT.le μ ℱ V)
    (hUc : ∀ ξ, Continuous (U · ξ)) (hVc : ∀ ξ, Continuous (V · ξ))
    (hUV : Martingale (fun t ξ => U t ξ * V t ξ) ℱ μ)
    (hXp : d.HasTwoDriverCoordinate hT.le p Prod.fst μ ℱ X U V)
    (hYp : d.HasTwoDriverCoordinate hT.le p Prod.fst μ ℱ Y U V)
    (hXf : d.HasTwoDriverCoordinate hT.le f Prod.snd μ ℱ X U V)
    (hYf : d.HasTwoDriverCoordinate hT.le f Prod.snd μ ℱ Y U V)
    (hinit : ∀ᵐ ξ ∂μ, X ξ ⟨0,le_rfl,hT.le⟩ = Y ξ ⟨0,le_rfl,hT.le⟩) :
    X =ᵐ[μ] Y := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  let χ (R : ℝ) (ξ : Ω) := min (planarPathExit d.T hT.le R (X ξ)) (planarPathExit d.T hT.le R (Y ξ))
  let clamp := scalarTimeClamp d.T hT.le
  let ν := volume.restrict (Ioc 0 d.T)
  have hstop (R : ℝ) (hR : 0 < R) : ∀ᵐ ξ ∂μ, ∀ t,
      X ξ (min t (χ R ξ)) = Y ξ (min t (χ R ξ)) := by
    obtain ⟨A,L,ell,hA,hL,hell,hℓ⟩ := hreg R hR
    let τ := χ R
    have hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))) := by
      simpa only [τ,χ,WithTop.coe_min] using (planarPathExit_adapted ℱ X hXa R).min
        (planarPathExit_adapted ℱ Y hYa R)
    have hbefore (ξ : Ω) (r : ℝ) (hr : r ∈ Ioc 0 d.T) (h : r ≤ (τ ξ).val) :
        ‖X ξ (clamp r)‖ ≤ R ∧ ‖Y ξ (clamp r)‖ ≤ R := by
      exact ⟨norm_le_of_positive_time_before_planar_exit hT.le (Ioc_subset_Icc_self hr) hr.1 _ (h.trans (min_le_left _ _)),
        norm_le_of_positive_time_before_planar_exit hT.le (Ioc_subset_Icc_self hr) hr.1 _ (h.trans (min_le_right _ _))⟩
    have hS (i : ℝ × ℝ → ℝ) (hi : ∀ z, |i z| ≤ ‖z‖) : ∀ᵐ ξ ∂μ, ∀ t,
        |i (X ξ (min t (τ ξ)))-i (Y ξ (min t (τ ξ)))| ≤ 2*R := by
      filter_upwards [hinit] with ξ h0 t
      let u := min t (τ ξ)
      by_cases h : 0 < u.val
      · have hb := hbefore ξ u.val ⟨h,u.2.2⟩ (min_le_right _ _)
        have hu : clamp u.val = u := Subtype.ext (scalarTimeClamp_value d.T hT.le u.val u.2)
        rw [hu] at hb
        exact (abs_sub _ _).trans ((add_le_add ((hi _).trans hb.1) ((hi _).trans hb.2)).trans_eq (by ring))
      · have hu : u = t₀ := Subtype.ext (le_antisymm (le_of_not_gt h) u.2.1)
        change |i (X ξ u)-i (Y ξ u)| ≤ 2*R
        rw [hu,show X ξ t₀ = Y ξ t₀ from h0,sub_self,abs_zero]
        positivity
    have hcoeff (c : TwoDriverScalarCoefficients)
        (hp : ∀ t z, p.BoundedAt A t z ∧ f.BoundedAt A t z → c.BoundedAt A t z) :
        ∀ᵐ z : Ω × ℝ ∂μ.prod ν, z.2 ≤ (τ z.1).val →
          c.BoundedAt A z.2 (X z.1 (clamp z.2)) ∧ c.BoundedAt A z.2 (Y z.1 (clamp z.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hℓ,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hl hz ht
      obtain ⟨hx,hy⟩ := hbefore z.1 z.2 hz ht
      exact ⟨hp _ _ (hl.2.2.1 _ hx), hp _ _ (hl.2.2.1 _ hy)⟩
    have hfst (z : ℝ × ℝ) : |z.1| ≤ ‖z‖ := norm_fst_le z
    have hsnd (z : ℝ × ℝ) : |z.2| ≤ ‖z‖ := norm_snd_le z
    obtain ⟨P,hP,hPg⟩ := HasTwoDriverCoordinate.stopped_difference_of_integrable (hT := hT)
      hc p Prod.fst continuous_fst X Y hXa hYa U V hU hV hUc hVc hUV hXp hYp
      (ae_of_all _ fun ξ => (hreg.integrable_drift hT.le p (fun _ _ _ h => h.1)) (X ξ))
      (ae_of_all _ fun ξ => (hreg.integrable_drift hT.le p (fun _ _ _ h => h.1)) (Y ξ)) τ hτ (2*R) A (by positivity) hA (hS _ hfst)
      (hcoeff p (fun _ _ h => h.1))
    obtain ⟨F,hF,hFg⟩ := HasTwoDriverCoordinate.stopped_difference_of_integrable (hT := hT)
      hc f Prod.snd continuous_snd X Y hXa hYa U V hU hV hUc hVc hUV hXf hYf
      (ae_of_all _ fun ξ => (hreg.integrable_drift hT.le f (fun _ _ _ h => h.2)) (X ξ))
      (ae_of_all _ fun ξ => (hreg.integrable_drift hT.le f (fun _ _ _ h => h.2)) (Y ξ)) τ hτ (2*R) A (by positivity) hA (hS _ hsnd)
      (hcoeff f (fun _ _ h => h.2))
    let k (r : ℝ) := 2*L r+(L r)^2+2*ell r
    have hk : IntegrableOn k (Ioc 0 d.T) :=
      (((hL.integrable (by norm_num)).const_mul 2).add hL.integrable_sq).add (hell.const_mul 2)
    have h₀ : ∀ᵐ ξ ∂μ, P.state t₀ ξ = 0 ∧ F.state t₀ ξ = 0 := by
      filter_upwards [hinit] with ξ hξ
      simp only [hP,hF,min_eq_left (show t₀ ≤ τ ξ from (τ ξ).2.1),
        show X ξ t₀ = Y ξ t₀ from hξ,sub_self,and_self]
    have hG := bounded_planar_difference_zero hT.le (by positivity) (by positivity) P F k hk h₀
    have hz : ∀ᵐ ξ ∂μ, ∀ t, P.state t ξ = 0 ∧ F.state t ξ = 0 := by
      apply hG
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hℓ,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hl hz
      let u := clamp z.2
      have hu : u.val = z.2 := scalarTimeClamp_value d.T hT.le z.2 (Ioc_subset_Icc_self hz)
      obtain ⟨hPb,hPd⟩ := hPg z.2 hz z.1
      obtain ⟨hFb,hFd⟩ := hFg z.2 hz z.1
      rw [hPb,hPd,hFb,hFd]
      by_cases ht : z.2 ≤ (τ z.1).val
      · have ht' : u ≤ τ z.1 := by change u.val ≤ _; rwa [hu]
        simp only [stoppedBracketDensity,indicator_of_mem (show z.2 ∈ Iic (τ z.1).val from ht),mul_one,
          hP,hF]
        rw [show min (scalarTimeClamp d.T hT.le z.2) (τ z.1) = u from min_eq_left ht']
        let x := X z.1 u
        let y := Y z.1 u
        obtain ⟨hx,hy⟩ := hbefore z.1 z.2 hz ht
        obtain ⟨hpL,hdL,hfL⟩ := hl.2.2.2 x y hx hy
        have hn : ‖x-y‖^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2 := by
          rw [Prod.norm_def,max_def]
          change (if |x.1-y.1| ≤ |x.2-y.2| then |x.2-y.2| else |x.1-y.1|)^2 ≤ _
          split <;> rw [sq_abs]
          · exact le_add_of_nonneg_left (sq_nonneg _)
          · exact le_add_of_nonneg_right (sq_nonneg _)
        have hprod : (x.1-y.1)*(p.drift (z.2,x)-p.drift (z.2,y)) ≤
            L z.2*((x.1-y.1)^2+(x.2-y.2)^2) := by
          calc
            _ ≤ |(x.1-y.1)*(p.drift (z.2,x)-p.drift (z.2,y))| := le_abs_self _
            _ ≤ ‖x-y‖*(L z.2*‖x-y‖) := by
              rw [abs_mul]
              exact mul_le_mul (hfst (x-y)) hpL (abs_nonneg _) (norm_nonneg _)
            _ = L z.2*‖x-y‖^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hn hl.1
        have hd := hdL.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
        have hf := hfL.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (sq_nonneg (x.1-y.1))) hl.2.1)
        dsimp only [k]
        linarith only [hprod,hd,hf]
      · simp only [stoppedBracketDensity,indicator_of_notMem (show z.2 ∉ Iic (τ z.1).val from ht),
          mul_zero,add_zero]
        apply mul_nonneg _ (by positivity)
        dsimp [k]
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hl.1) (sq_nonneg _))
          (mul_nonneg (by norm_num) hl.2.1)
    filter_upwards [hz] with ξ hξ t
    obtain ⟨h₁,h₂⟩ := hξ t
    rw [hP] at h₁
    rw [hF] at h₂
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  have hall : ∀ᵐ ξ ∂μ, ∀ n : ℕ, ∀ t,
      X ξ (min t (χ (n+1 : ℝ) ξ)) = Y ξ (min t (χ (n+1 : ℝ) ξ)) :=
    ae_all_iff.2 (fun n => hstop (n+1 : ℝ) (by positivity))
  filter_upwards [hall] with ξ hξ
  ext t : 1
  obtain ⟨NX,hNX⟩ := planarPathAlive_exhausts (X ξ)
  obtain ⟨NY,hNY⟩ := planarPathAlive_exhausts (Y ξ)
  let n := max NX NY
  have hx := planarPathAlive_le_exit d.T hT.le (n+1 : ℝ) t (X ξ) (hNX n (le_max_left ..) t)
  have hy := planarPathAlive_le_exit d.T hT.le (n+1 : ℝ) t (Y ξ) (hNY n (le_max_right ..) t)
  have hu : min t (χ ((n : ℝ)+1) ξ) = t := min_eq_left (le_min hx hy)
  have he := hξ n t
  rw [hu] at he
  exact he

end OriginalLSVCoefficientValues
end LSV
