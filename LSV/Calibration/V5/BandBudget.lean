/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Coercivity
import LSV.Calibration.V5.ScoreRate

/-!
# The discounted estimate on every positive time interval
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {ε : ℝ}

namespace Band
variable (W : Band P ι) (J : Stage.Projection W.A Z ε) (φ : ι → smoothCompactTests)
  (hφ : W.A.test = fun i => boundedTest (φ i))
  {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  (h : Dissipates Y H W.A.L) (hε : 0 < ε)

def energy (m : ℝ → ι → ℝ) (s : ℝ) := J.energy m (W.date s) + P.offset

def drain (m : ℝ → ι → ℝ) (s : ℝ) :=
  (W.family s).drain φ (W.optimizer J m s) (Z.Q s)

theorem drain_measurable (eq : PriceEquation d.a d.T Z.Q)
    {m : ℝ → ι → ℝ} (hm : Continuous m) : Measurable (W.drain J φ m) := by
  let z (w : ℝ × ℝ) : Inputs d ι := (W.date w.1,W.optimizer J m w.1,w.2)
  have hz : Measurable z :=
    (((W.time_continuous.subtype_mk _).comp continuous_fst).prodMk
      (((W.optimizer_continuous J hm).comp continuous_fst).prodMk continuous_snd)).measurable
  have hr := scalar_narrow_pairing_measurable Z.Q eq.1 (W.A.mean (Potential.lift P.R) ∘ z)
    ((W.A.mean_measurable P.growth.1.measurable).comp hz)
  have hd := scalar_narrow_pairing_measurable Z.Q eq.1 (W.A.dissipationMean φ ∘ z)
    ((W.A.dissipation_measurable φ).comp hz)
  exact hr.measurable.add (((W.time_continuous.measurable.pow_const 2).div_const 8).mul hd.measurable)

include h in
theorem lower (m : ℝ → ι → ℝ) (s : ℝ) (hs : s ∈ Icc W.τ d.T) :
    W.A.L/2 * (W.family s).budget (W.optimizer J m s) (Z.Q s) P.U +
      ε/2 * ∑ i, (W.optimizer J m s i)^2 ≤ W.energy J m s := by
  let A := W.family s
  let v := W.optimizer J m s
  have ht := W.time_eq hs
  have he : J.energy m (W.date s) =
      (A.problem (Z.Q s)).free ((A.problem (Z.Q s)).density v) + ε/2 * ∑ i, (v i)^2 := by
    have hh := J.value (W.date s,m (W.date s))
    dsimp only at hh
    unfold Stage.Projection.energy
    rw [hh]
    have he' : (W.date s : ℝ) = s := ht
    dsimp only [Stage.system,optimizer,v]
    rw [he']
    rfl
  have hl := A.coercivity (Z.Q s) h.coercive (A.admissible (Z.Q s) W.large v)
  rw [A.budget_potential _ _ W.large] at hl
  unfold energy Potential.offset
  rw [he]
  change A.L/2 * A.budget v (Z.Q s) P.U + ε/2 * ∑ i, (v i)^2 ≤ _
  linarith only [hl]

theorem budget_nonneg (m : ℝ → ι → ℝ) (s : ℝ) :
    0 ≤ W.A.L/2 * (W.family s).budget (W.optimizer J m s) (Z.Q s) P.U :=
  mul_nonneg (half_pos W.A.positive).le
    ((W.family s).budget_nonneg _ _ fun y hy => zero_le_one.trans
      (P.lower _ (W.time_domain s) y hy))

include h hε in
theorem energy_nonneg (m : ℝ → ι → ℝ) (s : ℝ) (hs : s ∈ Icc W.τ d.T) :
    0 ≤ W.energy J m s :=
  (add_nonneg (W.budget_nonneg J m s) (mul_nonneg (half_pos hε).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans (W.lower J h m s hs)

include h hε hφ in
theorem rate_bound (m : ℝ → ι → ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc W.τ d.T), W.power J φ m s + W.drain J φ m s ≤
      2*P.C * W.energy J m s + Y.forcing H s := by
  have he := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_left W.hτ.1.le) h.rate
  filter_upwards [he,ae_restrict_mem measurableSet_Icc] with s hs ht
  have hu := hs (W.family s) φ (W.time_eq ht) hφ rfl (W.optimizer J m s)
  have hl := W.lower J h m s ht
  have hp : 0 ≤ ε/2 * ∑ i, (W.optimizer J m s i)^2 := by positivity
  unfold power drain
  linarith only [hu,mul_le_mul_of_nonneg_left hl P.C_pos.le,
    mul_nonneg P.C_pos.le hp]

include h hε hφ in
theorem discounted (eq : PriceEquation d.a d.T Z.Q)
    {m : ℝ → ι → ℝ} (hm : Continuous m) {b : ℝ} (hb : b ∈ Icc W.τ d.T)
    (hs : J.Solves φ m b) :
    IntegrableOn (W.drain J φ m) (Icc W.τ b) ∧
    W.energy J m b + (∫ s in Ioc W.τ b, W.drain J φ m s) ≤
      exp (2*P.C*b) * (W.energy J m W.τ + ∫ s in Ioc W.τ b, Y.forcing H s) := by
  have hsub : Icc W.τ b ⊆ Icc W.τ d.T := Icc_subset_Icc_right hb.2
  have hsub' : Icc W.τ b ⊆ Icc 0 d.T := hsub.trans (Icc_subset_Icc_left W.hτ.1.le)
  have hc := (W.evolution J φ hφ B H hε eq hm hb hs).1
  have he (s : ℝ) (hu : s ∈ Icc W.τ b) :
      W.energy J m s - W.energy J m W.τ = ∫ r in Ioc W.τ s, W.power J φ m r := by
    have hh : J.Solves φ m s := ⟨hs.1.mono_set (Icc_subset_Icc_right hu.2),
      fun r hr => hs.2 _ (Icc_subset_Icc_right hu.2 hr)⟩
    rw [energy,energy,add_sub_add_right_eq_sub]
    exact (W.evolution J φ hφ B H hε eq hm (hsub hu) hh).2
  exact forced_discount W.hτ.1.le hb.1 (mul_nonneg (by norm_num) P.C_pos.le) hc he
    (fun s ht => W.energy_nonneg J h hε m s (hsub ht))
    ((Y.integrable H).mono_set hsub') (Y.nonneg H) (W.drain_measurable J φ eq hm)
    (fun s => (W.family s).drain_nonneg _ _ _)
    (ae_restrict_of_ae_restrict_of_subset hsub (W.rate_bound J φ hφ h hε m))

end Band
end
end LSV.Calibration.V5
