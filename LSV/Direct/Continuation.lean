/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.InitialEnergy
import LSV.Direct.Dissipation

/-!
# Continuation without any growth assumption on the inverse moment field

The entropy estimate holds up to an arbitrary terminal time b. It bounds
the actual corrected moments, so a first contact with a sufficiently
large truncation radius is impossible.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

namespace Basis
variable (F : Basis P ι) (Z : ScalarRealization A μ) (φ : ι → PlaneTest d)

theorem energy_balance (B : Bounds P D) (hφ : F.test = fun i => (φ i).bounded)
    (hε : 0 < ε) {m : ℝ → ι → ℝ} (hm : Continuous m)
    {b : ℝ} (hs : F.Solves Z φ ε m b) {W : Window P ι} (hw : F.Fits W)
    (hb : b ∈ Icc W.τ d.T) :
    let θ := W.invPath Z ε m
    let E := fun t => (W.family t).energy (Z.Q t) ε (θ t)
    let g := fun t => W.planePower Z.Q φ (W.frozenRate Z.Q) t (θ t)
    IntegrableOn g (Icc W.τ b) ∧ (∀ t ∈ Icc W.τ b, E t - E W.τ = ∫ s in Ioc W.τ t, g s) ∧
    AbsolutelyContinuousOnInterval E W.τ b ∧
    ∀ᵐ t ∂volume.restrict (Icc W.τ b), HasDerivAt E (g t) t := by
  intro θ E g
  have ht := hw.1.trans hφ
  obtain ⟨hc,hg⟩ := W.plane_control φ ht
  have hθ : Continuous θ := W.invPath_continuous Z hε hm
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuousOn (s := Icc W.τ b))
  obtain ⟨K,hK,hspeed⟩ := F.speed_bound B A Z.Q φ M
  obtain ⟨hi,he⟩ := F.restrict_solution Z φ hs hw hb hε
  obtain ⟨hi',he'⟩ := W.plane_evolution Z.Q hb φ (m W.τ) hε θ hθ hi hK
    (fun s h => hspeed W hw s _ (hM s h)) he (W.frozenRate Z.Q)
    (fun v => ⟨W.frozenRate_integrable Z hc hg (v := fun _ => v) continuous_const,
      W.plane_frozen_increment Z φ ht v⟩)
    (W.frozenRate_integrable Z hc hg hθ)
    (W.frozenRate_diagonal Z hc hg hθ)
  exact ⟨hi',he',integral_balance_regular hb.1 (F := E) hi' he'⟩

theorem prefix_bound (B : Bounds P D) (hφ : F.test = fun i => (φ i).bounded)
    (hd : Dissipates P A F.L) (hε : 0 < ε) {m : ℝ → ι → ℝ} (hm : Continuous m)
    {b : ℝ} (hs : F.Solves Z φ ε m b) {W : Window P ι} (hw : F.Fits W)
    (hb : b ∈ Icc W.τ d.T) :
    let θ := W.invPath Z ε m
    let E := fun t => (W.family t).energy (Z.Q t) ε (θ t) + offset P F.L
    E b ≤ exp (2*P.C*d.T) * E W.τ := by
  intro θ E
  obtain ⟨_,_,hc,he⟩ := F.energy_balance Z φ B hφ hε hm hs hw hb
  have hθ : Continuous θ := W.invPath_continuous Z hε hm
  have hc' : AbsolutelyContinuousOnInterval E W.τ b := by
    simpa only [E,AbsolutelyContinuousOnInterval,dist_add_right] using hc
  have he' := he.mono fun t ht => ht.add_const (offset P F.L)
  have hk : 0 ≤ 2*P.C := mul_nonneg (by norm_num) P.C_pos.le
  have hp (s : ℝ) (_ : s ∈ Icc W.τ b) : 0 ≤ E s := by
    have hu := W.lower θ hθ s ε (Z.Q s)
    rw [hw.2] at hu
    exact (add_nonneg (mul_nonneg (half_pos F.hL).le (integral_nonneg fun x =>
      (W.state θ (s,x)).cost_nonneg)) (mul_nonneg (half_pos hε).le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans hu
  have hr := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hb.2)
    (hd.bound Z W φ (hw.1.trans hφ) hw.2 hθ hε)
  have hh := discounted_bound W.hτ.1.le hb.1 hk hc' he' hp
    (g := fun _ => 0) (integrable_const _) (ae_of_all _ fun _ => le_rfl)
    (hr.mono fun t ht => by rw [add_zero]; exact ht) b (right_mem_Icc.mpr hb.1)
  simp only [integral_zero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.2 hk)) (hp _ (left_mem_Icc.mpr hb.1)))

def capEnergy (μ : ProbabilityMeasure (ℝ × ℝ)) :=
  exp (2*P.C*d.T) * (F.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1 + offset P F.L)

theorem moment_bound (B : Bounds P D) (hφ : F.test = fun i => (φ i).bounded)
    (hd : Dissipates P A F.L) (hμ : P.Initial μ) (hε : 0 < ε)
    {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = F.start.initial μ)
    {b : ℝ} (hb : b ∈ Ioc 0 d.T) (hs : F.Solves Z φ ε m b) :
    ‖m b‖ ≤ F.testNorm + sqrt (2*ε*F.capEnergy μ) := by
  obtain ⟨n,hn,hi⟩ := ((F.start.tends.eventually (gt_mem_nhds hb.1)).and
    (entry F.start Z hμ hε hm h₀ zero_lt_one)).exists
  let W := F.start.window n
  let θ := W.invPath Z ε m
  have hw : F.Fits W := ⟨rfl,rfl⟩
  have he := F.prefix_bound Z φ B hφ hd hε hm hs hw (show b ∈ Icc W.τ d.T from ⟨hn.le,hb.2⟩)
  have hh : (W.family b).energy (Z.Q b) ε (θ b) + offset P F.L ≤ F.capEnergy μ :=
    he.trans (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (exp_pos _).le)
  have hl := W.lower θ (W.invPath_continuous Z hε hm) b ε (Z.Q b)
  rw [hw.2] at hl
  have hcost : 0 ≤ ∫ x, W.meanCost θ b x ∂(Z.Q b : Measure ℝ) :=
    integral_nonneg fun x => (W.state θ (b,x)).cost_nonneg
  have hs' := (le_add_of_nonneg_left (mul_nonneg (half_pos F.hL).le hcost)).trans (hl.trans hh)
  have hz : 0 ≤ F.testNorm := norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hsqi : (θ b i)^2 ≤ ∑ j, (θ b j)^2 :=
    Finset.single_le_sum (f := fun j => (θ b j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hp : (ε * θ b i)^2 ≤ 2*ε*F.capEnergy μ := by
    have hj := (mul_le_mul_of_nonneg_left hsqi (half_pos hε).le).trans hs'
    linarith only [mul_le_mul_of_nonneg_left hj hε.le]
  have hid : (W.family b).raw (Z.Q b) (θ b) i + ε * θ b i = m b i :=
    congrFun ((W.family b).project_spec (Z.Q b) hε (m b)) i
  rw [← hid]
  exact (norm_add_le _ _).trans (add_le_add (F.raw_bound hw _ _ _ _)
    ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hp)))

end Basis

end
end LSV.Interval.Direct
