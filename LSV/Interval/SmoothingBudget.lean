/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.StrongSubsequence

/-!
# Time-weighted spatial variation gives uniform smoothing

The total mass bound pays for the strip of times before δ. Later on
one divides by δ, not by the starting time of any approximation.
The two weak derivatives need only be integrable on almost every slice.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def SpatialVariation (p : ℝ × ℝ → ℝ) (t M : ℝ) : Prop :=
  ∃ X Y : ℝ × ℝ → ℝ, Integrable p volume ∧ Integrable X volume ∧ Integrable Y volume ∧
    (∀ φ : smoothCompactTests, (∫ z, X z * φ z) = -(∫ z, p z * testDx φ z)) ∧
    (∀ φ : smoothCompactTests, (∫ z, Y z * φ z) = -(∫ z, p z * testDy φ z)) ∧
    t * ((∫ z, |X z|) + ∫ z, |Y z|) ≤ M

theorem SpatialVariation.approx {p : ℝ × ℝ → ℝ} {t M : ℝ}
    (h : SpatialVariation p t M) (ht : 0 ≤ t) (k : ℕ) :
    t * (∫ z, |lsvMollify k p z - p z|) ≤ 2/((k:ℝ)+1) * M := by
  obtain ⟨X,Y,hi,hx,hy,h₁,h₂,h₃⟩ := h
  have he := weak_mollification_L1_error p X Y hi hx hy h₁ h₂ k
  refine (mul_le_mul_of_nonneg_left he ht).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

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

end Approximation
end
end LSV.Interval
