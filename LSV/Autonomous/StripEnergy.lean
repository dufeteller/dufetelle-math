/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.Strip
import LSV.Autonomous.LogPower

/-!
# Uniform spatial Sobolev energies integrated on time strips
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

variable {φ : ℕ → PlaneTest d} {L : ℝ} {M δ K : ℝ} {p : Cylinder → ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {Z : ScalarRealization A μ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L)
def lm (n : ℕ) (w : ℝ × ℝ) :=
  ((S.W n).family w.1).logMean (S.θ n w.1) w.2

def ld (D : Directions d) (n : ℕ) (w : ℝ × ℝ) :=
  ((S.W n).family w.1).logSlope (planePrefix φ n) (S.θ n w.1) D w.2

theorem lm_meas (n : ℕ) : Measurable (S.lm n) :=
  ((S.W n).mean_measurable (S.continuous n)).log

theorem ld_meas (D : Directions d) (n : ℕ) : Measurable (S.ld D n) :=
  (S.W n).logSlope_measurable D (planePrefix φ n) (S.continuous n)

def logEnergy (D : Directions d) (r : ℝ) (n : ℕ) (w : ℝ × ℝ) :=
  |S.lm n w|^r + |S.ld D n w|^r

theorem logEnergy_meas (D : Directions d) (r : ℝ) (n : ℕ) :
    Measurable (S.logEnergy D r n) :=
  ((S.lm_meas n).norm.pow_const r).add ((S.ld_meas D n).norm.pow_const r)

theorem logEnergy_nn (D : Directions d) (r : ℝ) (n : ℕ) (w : ℝ × ℝ) :
    0 ≤ S.logEnergy D r n w := by unfold logEnergy; positivity

variable (S : PlaneSequence P μ Z.Q φ L)

theorem log_slices (hr : B.Allows r) (hδ : 0 < δ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ n : ℕ, ∀ t ∈ Icc (S.W n).τ d.T, δ ≤ t → RegularTime B A t →
      Integrable (Model.slice (S.gradientDensity Z.density n) t) d.plane →
      Integrable (fun x => S.logEnergy D r n (t,x)) (Z.Q t : Measure ℝ) ∧
      (∫ x, S.logEnergy D r n (t,x) ∂(Z.Q t : Measure ℝ)) ≤
        C*S.gradientMass Z.density n t + K*S.confinement Z.density n t := by
  obtain ⟨C,K,hC,hK,h⟩ := Bounds.log_powers A hr hδ
  refine ⟨C,K,hC,hK,?_⟩
  intro n t ht h₀ hreg hi
  let W := S.W n
  let F := W.family t
  let θ := S.θ n
  let ψ := planePrefix φ n
  let q := Z.density
  let G := fun x => t^2 * ∫ y, F.plane_dissipation ψ (θ t) x y ∂(W.state θ (t,x)).law
  have he : F.t = t := W.time_eq ht
  have hf : ∀ᵐ x ∂(Z.Q t : Measure ℝ),
      S.logEnergy D r n (t,x) ≤ C*G x + K*W.costR θ t x := by
    have hu : RegularTime B A F.t := he.symm ▸ hreg
    filter_upwards [(Z.ac_price (W.live ht)).ae_le hu.sections] with x hx
    have hb := h _ F ψ (θ t) x (he.symm ▸ h₀) hx.1 (hx.2.2 _ (F.fibre (θ t) x).ac)
    rw [he] at hb
    exact hb
  obtain ⟨hg,hg'⟩ := S.gradient_average q n ht hi
  have hk := W.costR_integrable (S.continuous n) ht (Z.Q t)
  have hu := (hg.const_mul C).fun_add (hk.const_mul K)
  have hd : Integrable (fun x => S.logEnergy D r n (t,x)) (Z.Q t : Measure ℝ) := by
    refine hu.mono' ((S.logEnergy_meas D r n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact hf.mono fun x hx => (Real.norm_of_nonneg (S.logEnergy_nn _ _ _ _)).trans_le hx
  refine ⟨hd,(integral_mono_ae hd hu hf).trans ?_⟩
  rw [integral_add (hg.const_mul _) (hk.const_mul _),integral_const_mul C,integral_const_mul K,hg']
  have hR : (∫ x, W.costR (S.θ n) t x ∂(Z.Q t : Measure ℝ)) = S.confinement q n t :=
    S.costR_eq q n ht
  rw [hR]


theorem strip_budget (hr : B.Allows r) (hδ : 0 < δ) (hK : 0 < K)
    (hz : Z.StripLower) (hM : S.Estimates Z.density M) :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ n : ℕ, (S.W n).τ ≤ δ →
      (∫⁻ t in Icc δ d.T, ∫⁻ x in Icc (-K) K, ENNReal.ofReal (S.logEnergy D r n (t,x))) ≤ b := by
  obtain ⟨C,N,hC,hN,h⟩ := S.log_slices hr hδ
  obtain ⟨k,hk,hlo⟩ := hz δ hδ K hK
  refine ⟨k⁻¹ * ENNReal.ofReal (C*M + N*M),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk.ne') ENNReal.ofReal_ne_top,fun n hn => ?_⟩
  let q := Z.density
  let R (z : Cylinder) := weightR P z * S.density q n z
  let G (t : ℝ) := C*S.gradientMass q n t + N*d.spatialMass R t
  obtain ⟨hi,hi'⟩ := Model.spatial_mass_integral (hM.integrable n)
  obtain ⟨hj,hj'⟩ := Model.spatial_mass_integral (S.weighted q n)
  have hg : Integrable G d.clock := (hi.const_mul C).fun_add (hj.const_mul N)
  have hg₀ : ∀ᵐ t ∂d.clock, 0 ≤ G t := by
    filter_upwards [S.confinement_mass q n,show ∀ᵐ t ∂d.clock, t ∈ Icc 0 d.T from
      ae_restrict_mem measurableSet_Icc] with t ht he
    unfold G R
    rw [← ht]
    exact add_nonneg (mul_nonneg hC.le (S.gradientMass_nonneg q n t))
      (mul_nonneg hN.le (S.confinement_nonneg q n t he))
  have hgi : (∫⁻ t, ENNReal.ofReal (G t) ∂d.clock) ≤ ENNReal.ofReal (C*M + N*M) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg hg₀]
    apply ENNReal.ofReal_le_ofReal
    change (∫ t, C*d.spatialMass (S.gradientDensity Z.density n) t +
      N*d.spatialMass (fun z => weightR P z * S.density q n z) t ∂d.clock) ≤ _
    rw [integral_add (hi.const_mul C) (hj.const_mul N),integral_const_mul C,integral_const_mul N,hi',hj']
    exact add_le_add (mul_le_mul_of_nonneg_left (hM.gradients n) hC.le)
      (mul_le_mul_of_nonneg_left (hM.confinement n) hN.le)
  have hsub : volume.restrict (Icc δ d.T) ≤ d.clock :=
    Measure.restrict_mono (Icc_subset_Icc hδ.le le_rfl) le_rfl
  refine le_trans ?_ (mul_le_mul_right (le_trans
    (lintegral_mono' hsub (le_refl (fun t => ENNReal.ofReal (G t)))) hgi) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hk.ne')]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_mono hsub) (B.regular_times A),(ae_mono hsub) (d.slice_integrable (hM.integrable n)),
    (ae_mono hsub) (S.confinement_mass q n)] with t ht hreg ht' he
  have hw : t ∈ Icc (S.W n).τ d.T := ⟨hn.trans ht.1,ht.2⟩
  obtain ⟨hu,hv⟩ := h n t hw ht.1 hreg ht'
  have hl : (∫⁻ x, ENNReal.ofReal (S.logEnergy D r n (t,x)) ∂(Z.Q t : Measure ℝ)) ≤
      ENNReal.ofReal (G t) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun x => S.logEnergy_nn _ _ _ _)]
    apply ENNReal.ofReal_le_ofReal
    unfold G R
    rw [← he]
    exact hv
  have hm : Measurable (fun x => ENNReal.ofReal (S.logEnergy D r n (t,x))) := ((S.logEnergy_meas D r n).comp
    ((measurable_const (a := t)).prodMk measurable_id)).ennreal_ofReal
  have hq : Measurable (fun x => ENNReal.ofReal (q.q (t,x))) := (q.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)).ennreal_ofReal
  rw [← q.law _ ((S.W n).live hw),lintegral_withDensity_eq_lintegral_mul _ hq hm] at hl
  refine le_trans ?_ (mul_le_mul_right hl k⁻¹)
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hk.ne')]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (μ := volume) (s := Icc (-K) K)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hk' := hlo t ht x hx
  have hn' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk'
  simp only [Pi.mul_apply, ← mul_assoc]
  exact le_trans (by rw [ENNReal.inv_mul_cancel hk.ne' hn',one_mul])
    (mul_le_mul_left (mul_le_mul_right hk' k⁻¹) _)

end PlaneSequence

end
end LSV.Interval
