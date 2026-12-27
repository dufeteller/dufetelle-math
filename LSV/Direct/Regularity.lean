/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Scores
import LSV.Direct.Compactness
import LSV.Interval.SobolevExistence

/-!
# Variation, spatial approximation and the whole range of Sobolev exponents
-/

/-! ## Root and density fields -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def Direction (v : ℝ × ℝ) (u : ℕ → Cylinder → ℝ) : Prop :=
  (v = (1,0) ∧ u = S.X q) ∨ (v = (0,1) ∧ u = S.Y)

def rawField (u : ℕ → Cylinder → ℝ) (n : ℕ) :=
  d.extended (fun z => S.density q n z * u n z)

def rootField (u : ℕ → Cylinder → ℝ) (r : ℝ) (n : ℕ) (w : Point) :=
  rootGradient (1/r) (d.extended (S.density q n) w) (S.rawField q u n w)

theorem rootField_measurable (hu : S.Direction q v u) (n : ℕ) :
    Measurable (S.rootField q u r n) := by
  have hm : Measurable (u n) := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact S.measurable_X q n
    · exact S.measurable_Y n
  have hp := S.measurable q n
  exact (measurable_const.mul ((d.extended_measurable hp).pow_const (1/r-1))).mul
    (d.extended_measurable (hp.mul hm))

theorem rootField_bound (hu : S.Direction q v u) (hr : 1 < r) (hδ : 0 < δ)
    (n : ℕ) (w : Point) (ht : δ ≤ w.1) :
    |S.rootField q u r n w| ^ r ≤
      ((1/r)^r / δ^r) * d.extended (S.scoreDensity q r n) w := by
  have hr' := zero_lt_one.trans hr
  by_cases hb : w.2 ∈ d.band
  · let z : Cylinder := ((w.1,w.2.1),w.2.2)
    have hp := S.nonnegative q n z
    have hh : δ^r * |u n z|^r ≤ S.momentField q r n z := by
      calc
        _ ≤ |z.1.1 * u n z|^r := by
          rw [abs_mul,abs_of_pos (show 0 < z.1.1 from hδ.trans_le ht),
            Real.mul_rpow (hδ.trans_le ht).le (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow hδ.le ht hr'.le)
            (rpow_nonneg (abs_nonneg _) _)
        _ ≤ _ := by
          rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _)
          · exact le_add_of_nonneg_left (rpow_nonneg (abs_nonneg _) _)
    simp only [rootField,rawField,Model.extended,indicator_of_mem hb,Model.slice,scoreDensity]
    rw [rootGradient_power_identity r (S.density q n z) (u n z) _ hr hp rfl]
    rw [div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hδ r)]
    have hk : 0 ≤ (1/r)^r := by positivity
    convert mul_le_mul_of_nonneg_left hh (mul_nonneg hk hp) using 1 <;> ring
  simp [rootField,rawField,Model.extended,hb,rootGradient,Real.zero_rpow hr'.ne']

theorem rootField_budget (hu : S.Direction q v u) (hr : 1 < r) (hδ : 0 < δ)
    (hb : S.ScoreBudget q r) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      MemLp (S.rootField q u r n) (ENNReal.ofReal r) (d.slab δ) ∧
      Integrable (fun w => |S.rootField q u r n w|^r) (d.slab δ) ∧
      (∫ w, |S.rootField q u r n w|^r ∂d.slab δ) ≤ E := by
  obtain ⟨C,hC⟩ := hb
  let k := (1/r)^r / δ^r
  have hr' := zero_lt_one.trans hr
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨k * max C 0,mul_nonneg hk (le_max_right _ _),fun n => ?_⟩
  have hi := d.extended_integrable (hC n).1
  have h₀ := d.extended_nonnegative (S.scoreDensity_nonneg q r n)
  have hl := d.slab_le hδ.le
  have hle := (d.slab_times δ).mono fun w ht => S.rootField_bound q hu hr hδ n w ht.1
  have hm := S.rootField_measurable (r := r) q hu n
  have hj := (hi.mono_measure hl).const_mul k
  have hg : Integrable (fun w => |S.rootField q u r n w|^r) (d.slab δ) :=
    hj.mono_nonneg (hm.norm.pow_const r).aestronglyMeasurable
      (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _) hle
  refine ⟨memLp_of_integrable_abs_rpow _ _ hr' hm.aestronglyMeasurable hg,hg,
    (integral_mono_ae hg hj hle).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (integral_mono_measure hl (ae_of_all _ h₀) hi).trans
  rw [d.extended_integral]
  exact (hC n).2.trans (le_max_left _ _)

end PlaneSequence
end
end LSV.Interval

/-! ## Weak root derivatives on positive slabs -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

namespace PlaneSequence
variable (Z : ScalarRealization H μ) (S : PlaneSequence P μ Z.Q φ L)

theorem direction_slice (hu : S.Direction Z.density v u) (hr : 1 < r)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hs : Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane) :
    Integrable (fun z => S.rawField Z.density u n (t,z)) volume ∧
    HasWeakDirectionalDerivative (fun z => d.extended (S.density Z.density n) (t,z))
      (fun z => S.rawField Z.density u n (t,z)) v := by
  let q := Z.density
  let p := S.density q n
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  obtain ⟨hx,hy,_⟩ := score_variation ((S.W n).live ht).1 hr
    (p := Model.slice p t) (fun _ => S.nonnegative q _ _) hi hm
    (Model.slice_measurable (S.measurable_X q n) t)
    (Model.slice_measurable (S.measurable_Y n) t) hs
  have hb : Integrable (Model.slice (fun z => p z * u n z) t) d.plane := by
    rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hx
    · exact hy
  have hh := (Model.extended_slice hb).1
  refine ⟨hh,(Model.extended_slice hi).1.locallyIntegrable,hh.locallyIntegrable,?_⟩
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact S.plane_weak_price Z n ht hx
  · exact S.plane_weak_factor Z n ht hy

theorem direction_budget (hu : S.Direction Z.density v u) (hr : 1 < r)
    (hδ : 0 < δ) (hb : S.ScoreBudget Z.density r) :
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ n, MemLp (S.rootField Z.density u r n) (ENNReal.ofReal r) (d.slab δ)) ∧
      (∀ n, (∫ w, |S.rootField Z.density u r n w|^r ∂d.slab δ) ≤ E) ∧
      ∀ ψ : smoothCompactSpaceTimeTests, ∀ᶠ n in atTop,
        (∫ w, S.rootField Z.density u r n w * ψ w ∂d.slab δ) =
          -(∫ w, (d.extended (S.density Z.density n) w)^(1/r) *
            spaceTimeTestSpatialDerivative v ψ w ∂d.slab δ) := by
  obtain ⟨E,hE,hg⟩ := S.rootField_budget Z.density hu hr hδ hb
  refine ⟨E,hE,fun n => (hg n).1,fun n => (hg n).2.2,fun ψ => ?_⟩
  obtain ⟨C,hC⟩ := hb
  filter_upwards [S.starts.eventually (gt_mem_nhds hδ)] with n hn
  have hp := d.extended_integrable (S.integrable_density Z.density n)
  refine root_testing (D := S.rawField Z.density u n) hr
    (hp.mono_measure (d.slab_le hδ.le)) (d.extended_nonnegative (S.nonnegative Z.density n))
    ?_ (hg n).1 (hg n).2.1 ψ
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := δ) (b := d.T)),
    ae_mono (d.late_le hδ.le) (d.slice_integrable (hC n).1)] with t ht hs
  exact S.direction_slice Z hu hr n ⟨le_trans (le_of_lt hn) ht.1,ht.2⟩ hs

end PlaneSequence
end
end LSV.Interval

/-! ## Spatial smoothing -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

def variationBound : Prop := ∃ C : ℝ, ∀ n : ℕ, ∃ G : ℝ → ℝ,
  Integrable G d.clock ∧ (∫ t, G t ∂d.clock) ≤ C ∧
  ∀ᵐ t ∂d.clock, SpatialVariation (fun z => d.extended (S.density q n) (t,z)) t (G t)

theorem extended_mass (n : ℕ) (t : ℝ) :
    (∫ z, d.extended (S.density q n) (t,z)) ≤ 1 := by
  have he := d.extended_average (S.density q n) t (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  by_cases ht : t ∈ Icc (S.W n).τ d.T
  · exact ((S.W n).joint_slice q (S.θ n) (S.continuous n) ht).2.1.le
  simp [Model.slice,density,Window.joint,ht]

theorem smoothing_error (k n : ℕ) {t : ℝ}
    (hp : Integrable (fun z => d.extended (S.density q n) (t,z)) volume) :
    (∫ z, |S.smoothed q k n (t,z) - d.extended (S.density q n) (t,z)|) ≤ 2 := by
  let f (z : ℝ × ℝ) := d.extended (S.density q n) (t,z)
  have hi := lsvMollify_integrable k f hp
  have h₀ (z : ℝ × ℝ) : 0 ≤ f z := d.extended_nonnegative (S.nonnegative q n) _
  have hs := lsvMollify_nonneg k f (ae_of_all _ h₀)
  refine (integral_mono (hi.sub hp).abs (hi.fun_add hp) (fun z => ?_)).trans ?_
  · exact abs_sub_le_iff.mpr ⟨by linarith [h₀ z],by linarith [hs z]⟩
  rw [integral_add hi hp,lsvMollify_mass k _ hp]
  exact (add_le_add (S.extended_mass q n t) (S.extended_mass q n t)).trans_eq (by norm_num)

theorem smoothing_of_variation (h : S.variationBound q) : S.SmoothingBound q := by
  obtain ⟨C,hC⟩ := h
  intro ε hε
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  have htend : Tendsto (fun k : ℕ => 2/((k:ℝ)+1)/δ*C) atTop (𝓝 0) := by
    have hh := ((penalty_tends.const_mul 2).div_const δ).mul_const C
    simpa only [penalty,mul_one_div,mul_zero,zero_div,zero_mul] using hh
  obtain ⟨k,hk⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨k,fun n => ?_⟩
  obtain ⟨G,hi,hb,hg⟩ := hC n
  let c := 2/((k:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  let early := (Icc 0 δ).indicator (fun _ => (2:ℝ))
  have hi' : Integrable early d.clock := (integrable_const _).indicator measurableSet_Icc
  have he : (∫ t, early t ∂d.clock) ≤ 2*δ := by
    unfold early
    rw [integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hle : d.clock (Icc 0 δ) ≤ volume (Icc 0 δ) := Measure.restrict_le_self _
    exact (show d.clock.real (Icc 0 δ) ≤ volume.real (Icc 0 δ) from
      ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne hle).trans_eq
        (by rw [volume_real_Icc,sub_zero,max_eq_left hd.le])
  have hp := d.extended_integrable (S.integrable_density q n)
  have hm := spatialMollification_integrable d.clock k _
    (d.extended_measurable (S.measurable q n)) hp
  let E (w : Point) := |S.smoothed q k n w - d.extended (S.density q n) w|
  have hE : Integrable E d.ambient := (hm.sub hp).abs
  change (∫ w, E w ∂d.ambient) ≤ _
  rw [integral_prod E hE]
  refine (integral_mono_ae hE.integral_prod_left (hi'.fun_add (hi.const_mul (c/δ))) ?_).trans ?_
  · filter_upwards [hg,d.ae_clock,hp.prod_right_ae] with t hv ht hpt
    have hn : 0 ≤ ∫ z, E (t,z) := integral_nonneg fun _ => abs_nonneg _
    have hu : t * (∫ z, E (t,z)) ≤ c * G t := hv.approx ht.1.le k
    by_cases h' : t ≤ δ
    · have h₀ : 0 ≤ c/δ * G t := by
        rw [div_mul_eq_mul_div]
        exact div_nonneg ((mul_nonneg ht.1.le hn).trans hu) hd.le
      exact (S.smoothing_error q k n hpt).trans
        ((indicator_of_mem (show t ∈ Icc 0 δ from ⟨ht.1.le,h'⟩) (fun _ => (2:ℝ))).symm.le.trans
          (le_add_of_nonneg_right h₀))
    · have hh : early t = 0 := indicator_of_notMem (fun hx => h' hx.2) _
      rw [hh,zero_add,div_mul_eq_mul_div,le_div_iff₀' hd]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge h') hn).trans hu
  rw [integral_add hi' (hi.const_mul _),integral_const_mul]
  have hu := mul_le_mul_of_nonneg_left hb (div_pos hc hd).le
  change c/δ*C < ε/2 at hk
  linarith [show δ = ε/4 from rfl]

end PlaneSequence
end
end LSV.Interval

/-! ## Variation from the score estimates -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {r : ℝ}

namespace PlaneSequence
variable (Z : ScalarRealization H μ) (S : PlaneSequence P μ Z.Q φ L)

theorem slice_variation (hr : 1 < r) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)
    (hs : Integrable (Model.slice (S.scoreDensity Z.density r n) t) d.plane) :
    SpatialVariation (fun z => d.extended (S.density Z.density n) (t,z)) t
      (2 + d.spatialMass (S.scoreDensity Z.density r n) t) := by
  let q := Z.density
  let p := S.density q n
  let X := fun z => p z * S.X q n z
  let Y := fun z => p z * S.Y n z
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  obtain ⟨hx,hy,hb⟩ := score_variation ((S.W n).live ht).1 hr
    (p := Model.slice p t) (fun _ => S.nonnegative q _ _) hi hm
    (Model.slice_measurable (S.measurable_X q n) t)
    (Model.slice_measurable (S.measurable_Y n) t) hs
  have hx' : Integrable (Model.slice X t) d.plane := hx
  have hy' : Integrable (Model.slice Y t) d.plane := hy
  refine ⟨fun z => d.extended X (t,z),fun z => d.extended Y (t,z),
    (Model.extended_slice hi).1,(Model.extended_slice hx').1,(Model.extended_slice hy').1,
    S.plane_weak_price Z n ht hx',S.plane_weak_factor Z n ht hy',?_⟩
  rw [(Model.extended_slice hx').2,(Model.extended_slice hy').2]
  exact hb

theorem variation_of_scores (hr : 1 < r) (h : S.ScoreBudget Z.density r) :
    S.variationBound Z.density := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(∫ _ : ℝ, (2:ℝ) ∂d.clock) + C,fun n => ?_⟩
  let q := Z.density
  let G := fun t => 2 + d.spatialMass (S.scoreDensity q r n) t
  obtain ⟨hi,he⟩ := Model.spatial_mass_integral (hC n).1
  refine ⟨G,(integrable_const _).fun_add hi,?_,?_⟩
  · unfold G q
    rw [integral_add (integrable_const _) hi,he]
    exact add_le_add_right (hC n).2 _
  filter_upwards [d.slice_integrable (hC n).1] with t ht
  by_cases hw : t ∈ Icc (S.W n).τ d.T
  · exact S.slice_variation Z hr n hw ht
  have hz : (fun z => d.extended (S.density Z.density n) (t,z)) = 0 := by
    funext z
    by_cases h' : z ∈ d.band <;>
      simp [Model.extended,h',Model.slice,density,Window.joint,hw]
  rw [hz]
  have hn : 0 ≤ d.spatialMass (S.scoreDensity q r n) t :=
    integral_nonneg fun _ => S.scoreDensity_nonneg q r n _
  refine ⟨0,0,integrable_zero _ _ _,integrable_zero _ _ _,integrable_zero _ _ _,?_,?_,?_⟩
  · simp
  · simp
  simpa only [Pi.zero_apply,abs_zero,integral_zero,add_zero,mul_zero] using
    (show 0 ≤ G t from add_nonneg (by norm_num) hn)

end PlaneSequence
end
end LSV.Interval

/-! ## Closure for one direction -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

variable {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {σ : ℕ → ℕ}

theorem PlaneSequence.plane_direction (Z : ScalarRealization H μ)
    (S : PlaneSequence P μ Z.Q φ L) (hu : S.Direction Z.density v u)
    (hr : 1 < r) (hδ : 0 < δ) (hb : S.ScoreBudget Z.density r)
    (hσ : StrictMono σ) (hl : DensityLimit P (fun n => S.density Z.density (σ n)) p)
    (hc : InteriorEquation P μ Z.Q p C) :
    DirectionalRegularity (d.late δ) (d.extended p) r v := by
  obtain ⟨E,hE,hg,hgi,ht⟩ := S.direction_budget Z hu hr hδ hb
  obtain ⟨hp,hn,hs⟩ := hl.strong_late hδ
  have hp0 := d.extended_nonnegative hc.nonnegative
  obtain ⟨_,_,G,hG,hGr,hGi,_,hw,hD,hd,_⟩ :=
    spaceTime_density_root_and_raw_gradient_limit (d.late δ)
      (fun n => d.extended (S.density Z.density (σ n))) (d.extended p) hn hp
      (fun n => ae_of_all _ (d.extended_nonnegative (S.nonnegative Z.density (σ n))))
      (ae_of_all _ hp0) hs r hr v (fun n => S.rootField Z.density u r (σ n))
      (fun n => hg (σ n)) E hE (fun n => hgi (σ n))
      (fun ψ => hσ.tendsto_atTop.eventually (ht ψ))
  have hm := d.extended_measurable hc.measurable
  refine ⟨G,fun w => r * (d.extended p w ^ (1/r)) ^ (r-1) * G w,hG,
    (measurable_const.mul ((hm.pow_const (1/r)).pow_const (r-1))).mul hG,
    fun _ => rfl,hGr,hD,mixed_derivative hr hp hp0 (hc.late_mass hδ) hGi hD,?_⟩
  exact hw.and hd

end
end LSV.Interval

/-! ## Simultaneous spatial regularity -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → PlaneTest d} {L : ℝ} {H : Target d} {r δ : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {v : ℝ × ℝ} {u : ℕ → Cylinder → ℝ}

variable {D : Directions d} {p : Cylinder → ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}

theorem PlaneSequence.plane_sobolev (Z : ScalarRealization H μ)
    (S : PlaneSequence P μ Z.Q φ L) (hr : 1 < r) (hδ : 0 < δ)
    (hb : S.ScoreBudget Z.density r) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hl : DensityLimit P (fun n => S.density Z.density (σ n)) p)
    (hc : InteriorEquation P μ Z.Q p C) :
    Sobolev d (d.extended p) δ r := by
  have hp0 := d.extended_nonnegative hc.nonnegative
  refine ⟨density_root_memLp _ _ _ (zero_lt_one.trans hr) (hl.strong_late hδ).1 (ae_of_all _ hp0),
    ?_,S.plane_direction Z (u := S.X Z.density) (Or.inl ⟨rfl,rfl⟩) hr hδ hb hσ hl hc,
    S.plane_direction Z (u := S.Y) (Or.inr ⟨rfl,rfl⟩) hr hδ hb hσ hl hc⟩
  apply (memLp_const (1 : ℝ)).ae_eq
  filter_upwards [hc.late_mass hδ] with t ht
  simp only [abs_of_nonneg (hp0 _),ht]

end
end LSV.Interval
