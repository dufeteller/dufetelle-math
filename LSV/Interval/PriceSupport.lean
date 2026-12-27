/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SpatialContinuity

/-!
# Reduction to a compact price set at fixed rank

Outside a fixed compact set of prices all test functions vanish. The
time derivative is then independent of price, while the spatial part
is zero. These facts concern the log-partition only and impose no
continuity on the market coefficients.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*}

structure Controlled (F : Parameter ι → ℝ) : Prop where
  continuous : Continuous F
  reduction : ∃ K : Set ℝ, IsCompact K ∧ ∀ x : ℝ, ∃ y ∈ K,
    ∀ (t : ℝ) (v : ι → ℝ), F (t,v,x) = F (t,v,y)

theorem Controlled.bound {F : Parameter ι → ℝ} (H : Controlled F)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {τ : X → ℝ} (ht : Continuous τ) {v : X → ι → ℝ} (hv : Continuous v) :
    ∃ C : ℝ, ∀ w ∈ s, ∀ x, ‖F (τ w,v w,x)‖ ≤ C := by
  obtain ⟨K,hK,hr⟩ := H.reduction
  have hc : Continuous (fun w : X × ℝ => F (τ w.1,v w.1,w.2)) :=
    H.continuous.comp ((ht.comp continuous_fst).prodMk ((hv.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨C,h⟩ := (hs.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun w hw x => ?_⟩
  obtain ⟨y,hy,he⟩ := hr x
  rw [he]
  exact h (w,y) ⟨hw,hy⟩

theorem Controlled.modulus {F : Parameter ι → ℝ} (H : Controlled F)
    {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsCompact s)
    {τ : X → ℝ} (ht : Continuous τ) {v : X → ι → ℝ} (hv : Continuous v) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ s, ∀ u ∈ s, dist w u < δ →
      ∀ x, ‖F (τ w,v w,x) - F (τ u,v u,x)‖ ≤ ε := by
  intro ε hε
  obtain ⟨K,hK,hr⟩ := H.reduction
  have hc : Continuous (fun w : X × ℝ => F (τ w.1,v w.1,w.2)) :=
    H.continuous.comp ((ht.comp continuous_fst).prodMk ((hv.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hs.prod hK).uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨δ,hδ,fun w hw u h hd x => ?_⟩
  obtain ⟨y,hy,he⟩ := hr x
  rw [he,he,← dist_eq_norm]
  exact (hu (w,y) ⟨hw,hy⟩ (u,y) ⟨h,hy⟩ (by simp [Prod.dist_eq,hd])).le

variable [Fintype ι] {d : Model} {P : Potential d}

namespace Window
variable (W : Window P ι)

theorem control (φ : ι → InteriorTest d) (hφ : W.test = fun i => (φ i).bounded) :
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
      rw [hφ,InteriorTest.bounded_apply]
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
  · refine ⟨W.spatial_continuous φ hφ,insert y K,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ K
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    exact ⟨y,mem_insert _ _,fun t v => (hs x h t v).trans (hs _ hy t v).symm⟩

end Window
end
end LSV.Interval
