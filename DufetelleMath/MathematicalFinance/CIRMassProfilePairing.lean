/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L2Space

/-! Differentiation of a mass test in the central light pivot. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T B : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "I" => Icc (0 : ℝ) T
local notation "J" => Ioo (0 : ℝ) T

private theorem massProfile_pointwise_lipschitz (p q : ℝ → ℝ) (hc : ContinuousOn p I)
    (hd : ∀ t ∈ J, HasDerivAt p (q t) t) (hb : ∀ t ∈ J, ‖q t‖ ≤ B)
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    ‖p s - p t‖ ≤ B * ‖s-t‖ := by
  have bound {a b : ℝ} (ha : a ∈ I) (hb' : b ∈ I) (hab : a < b) :
      ‖p b - p a‖ ≤ B * ‖b-a‖ := by
    have sub : Ioo a b ⊆ J := Ioo_subset_Ioo ha.1 hb'.2
    obtain ⟨c,hc',eq⟩ := exists_hasDerivAt_eq_slope p q hab
      (hc.mono (Icc_subset_Icc ha.1 hb'.2)) (fun x hx => hd x (sub hx))
    rw [← (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb c (sub hc')) (norm_nonneg _)
  rcases lt_trichotomy t s with h|h|h
  · exact bound ht hs h
  · simp [h]
  · rw [norm_sub_rev,norm_sub_rev s t]
    exact bound hs ht h

private theorem massProfile_integral (u y : H) (p : ℝ → ℝ)
    (he : ∀ᵐ z ∂μ, y z = p z.1) :
    Integrable (fun z : ℝ × ℝ => u z * p z.1) μ ∧
      inner ℝ u y = ∫ z : ℝ × ℝ, u z * p z.1 ∂μ := by
  have eq : (fun z => u z * y z) =ᵐ[μ] (fun z => u z * p z.1) :=
    he.mono fun z hz => congrArg (u z * ·) hz
  refine ⟨((Lp.memLp u).integrable_mul (Lp.memLp y)).congr eq, ?_⟩
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae eq

include hν hr in
/-- A time derivative on the open interval suffices to differentiate the
pairing against any fixed light pivot vector. The pointwise profiles need
only realize the designated classes separately at each date. -/
theorem hasDerivAt_cirMassProfile_inner (f g : ℝ → ℝ → ℝ) (v : ℝ → H)
    (hv : ∀ t ∈ I, ∀ᵐ z ∂μ, v t z = f t z.1)
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    (hB : ∀ t ∈ J, ∀ x, ‖g t x‖ ≤ B)
    (t : ℝ) (ht : t ∈ J) (w : H) (hw : ∀ᵐ z ∂μ, w z = g t z.1) (u : H) :
    HasDerivAt (fun s => inner ℝ u (v s)) (inner ℝ u w) t := by
  let _ : IsFiniteMeasure μ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  let F (s : ℝ) (z : ℝ × ℝ) := u z * f s z.1
  let G (s : ℝ) (z : ℝ × ℝ) := u z * g s z.1
  let b (z : ℝ × ℝ) := ‖u z‖ * B
  have hi (s : ℝ) (hs : s ∈ J) := massProfile_integral u (v s) (f s) (hv s (Ioo_subset_Icc_self hs))
  have hw' := massProfile_integral u w (g t) hw
  have hn : J ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    eventually_of_mem hn fun s hs => (hi s hs).1.aestronglyMeasurable
  have hb : Integrable b μ :=
    (((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm).mul_const B
  have hg : ∀ᵐ z ∂μ, ∀ s ∈ J, ‖G s z‖ ≤ b z := by
    refine ae_of_all _ fun z s hs => ?_
    unfold G b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB s hs z.1) (norm_nonneg _)
  have he : ∀ᵐ z ∂μ, ∀ s ∈ J, HasDerivAt (fun r => F r z) (G s z) s :=
    ae_of_all _ fun z s hs => (hd s hs z.1).const_mul (u z)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hn hm (hi t ht).1 hw'.1.aestronglyMeasurable hg hb he).2
  rw [hw'.2]
  exact h.congr_of_eventuallyEq (eventually_of_mem hn fun s hs => (hi s hs).2)

include hν hr in
/-- On the closed time interval the derivative bound controls increments in
the light pivot, including increments from or to either endpoint. -/
theorem exists_cirMassProfile_lipschitz (f g : ℝ → ℝ → ℝ) (v : ℝ → H)
    (hv : ∀ t ∈ I, ∀ᵐ z ∂μ, v t z = f t z.1)
    (hc : ∀ x, ContinuousOn (fun s => f s x) I)
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    (hB : ∀ t ∈ J, ∀ x, ‖g t x‖ ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ I, ∀ t ∈ I, ‖v s - v t‖ ≤ K*‖s-t‖ := by
  let _ : IsFiniteMeasure μ := cirEnergyMeasure_finite (zero_lt_one.trans hν) hr 0 false
  have h1 : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  let e : H := h1.toLp _
  have he : ∀ᵐ z ∂μ, e z = 1 := h1.coeFn_toLp
  refine ⟨max B 0 * ‖e‖,mul_nonneg (le_max_right _ _) (norm_nonneg _),?_⟩
  intro s hs t ht
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he,hv s hs,hv t ht,Lp.coeFn_sub (v s) (v t)] with z hz hz₁ hz₂ hz₃
  rw [hz, norm_one, mul_one, hz₃, Pi.sub_apply, hz₁, hz₂]
  exact (massProfile_pointwise_lipschitz (fun r => f r z.1) (fun r => g r z.1)
    (hc z.1) (fun r h => hd r h z.1) (fun r h => hB r h z.1) s hs t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end DufetelleMath.MathematicalFinance
