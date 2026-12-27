/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Caratheodory

/-!
# Bounded Carathéodory fields with a singular starting time

Use a delayed integral equation and compactness. No Lipschitz bound in
the moment vector or continuity at time zero is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ}

private theorem delayed (hT : 0 ≤ T) (x : E) (G : ℝ → E → E)
    (hi : ∀ u : ℝ → E, Continuous u → IntegrableOn (fun s => G s (u s)) (Icc 0 T))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = x ∧
      ∀ t ∈ Icc 0 T, u t = x + ∫ s in Ioc 0 t, G s (u (max 0 (s-δ))) := by
  let lag (s : ℝ) := max 0 (s-δ)
  have hc : Continuous lag := by unfold lag; fun_prop
  have aux (n : ℕ) : ∃ u : ℝ → E, Continuous u ∧ u 0 = x ∧
      ∀ t ∈ Icc 0 T, t ≤ n*δ → u t = x + ∫ s in Ioc 0 t, G s (u (lag s)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => x, continuous_const, rfl, fun t ht he => ?_⟩
      simp only [Nat.cast_zero,zero_mul] at he
      simp [le_antisymm he ht.1]
    | succ n ih =>
      obtain ⟨u,hu,h₀,he⟩ := ih
      let g (s : ℝ) := G s (u (lag s))
      let v (t : ℝ) := x + ∫ s in Ioc 0 (projIcc 0 T hT t : ℝ), g s
      have hg : IntegrableOn g (Icc 0 T) := hi _ (hu.comp hc)
      have hv : Continuous v := continuous_const.add
        ((intervalIntegral.continuousOn_primitive hg).domRestrict.comp continuous_projIcc)
      have hv' (t : ℝ) (ht : t ∈ Icc 0 T) : v t = x + ∫ s in Ioc 0 t, g s := by
        unfold v
        rw [projIcc_of_mem _ ht]
      refine ⟨v,hv,by simp [hv' 0 (left_mem_Icc.mpr hT)],fun t ht ht' => ?_⟩
      rw [hv' _ ht]
      refine congrArg (x + ·) (setIntegral_congr_fun measurableSet_Ioc ?_)
      intro s hs
      have hst := hs.2
      have hs' : lag s ∈ Icc 0 T :=
        ⟨le_max_left _ _,max_le hT (by linarith [ht.2])⟩
      have hle : lag s ≤ n * δ := by
        rw [Nat.cast_succ] at ht'
        exact max_le (by positivity) (by linarith)
      have hEq : u (lag s) = v (lag s) := (he _ hs' hle).trans (hv' _ hs').symm
      exact congrArg (G s) hEq
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  obtain ⟨u,hu,h₀,he⟩ := aux n
  exact ⟨u,hu,h₀,fun t ht => he t ht (ht.2.trans ((div_lt_iff₀ hd).mp hn).le)⟩

theorem bounded_evolution [ProperSpace E] (hT : 0 ≤ T) (x : E) (G : ℝ → E → E)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t v, ‖G t v‖ ≤ C)
    (hi : ∀ u : ℝ → E, Continuous u → IntegrableOn (fun s => G s (u s)) (Icc 0 T))
    (hc : ∀ t ∈ Ioc 0 T, Continuous (G t)) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = x ∧ IntegrableOn (fun t => G t (u t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t = x + ∫ s in Ioc 0 t, G s (u s) := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu h₀ he using fun n => delayed hT x G hi (hd n)
  let lag (n : ℕ) (s : ℝ) := max 0 (s-δ n)
  let g (n : ℕ) (s : ℝ) := G s (u n (lag n s))
  have hg (n : ℕ) : IntegrableOn (g n) (Icc 0 T) :=
    hi _ ((hu n).comp (show Continuous (lag n) by unfold lag; fun_prop))
  refine Direct.compact_evolution hT x G u g hC (fun _ _ => hb _ _) h₀ hg he ?_
  intro σ hσ t ht z hz
  have hdist (n : ℕ) : dist (u n (lag n t)) (u n t) ≤ C * δ n := by
    have hl : lag n t ≤ t := max_le ht.1.le (sub_le_self _ (hd n).le)
    have hl' : lag n t ∈ Icc 0 T := ⟨le_max_left _ _,hl.trans ht.2⟩
    rw [dist_comm,dist_eq_norm,he _ t (Ioc_subset_Icc_self ht),he _ _ hl',
      add_sub_add_left_eq_sub,primitive_increment (hg n) hl' (Ioc_subset_Icc_self ht) hl]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (lag n t) t) (f := g n) measure_Ioc_lt_top (fun _ _ => hb _ _)
    rw [volume_real_Ioc,max_eq_left (sub_nonneg.mpr hl)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_comm.mp (le_max_right _ _)) hC)
  have htend : Tendsto (fun n => dist (u (σ n) (lag (σ n) t)) (u (σ n) t)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => hdist (σ n))
      (by simpa using (hlim.comp hσ.tendsto_atTop).const_mul C)
  apply ((hc t ht).tendsto z).comp (f := fun n => u (σ n) (lag (σ n) t))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (u (σ n) t) _)
    (by simpa using htend.add (tendsto_iff_dist_tendsto_zero.mp hz))

end
end LSV.Calibration.V5
