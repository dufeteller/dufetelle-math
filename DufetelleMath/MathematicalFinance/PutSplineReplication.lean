/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.OneFixingHedge
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Replication of an arbitrary continuous piecewise affine spline by its quoted puts. -/

open Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

/-- The condition of being affine between the quoted knots, extended to
the endpoints of any closed interval containing no interior knot. -/
def AffineBetweenPutKnots (knots : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b, a < b → (∀ k ∈ knots, k ≤ a ∨ b ≤ k) → ∃ u v : ℝ, ∀ x ∈ Icc a b, f x = u + v*x

private theorem putPayoff_eq_zero_of_le {k x : ℝ} (h : k ≤ x) : putPayoff k x = 0 := by
  exact max_eq_right (sub_nonpos.mpr h)

private theorem putPayoff_eq_sub_of_le {k x : ℝ} (h : x ≤ k) : putPayoff k x = k - x := by
  exact max_eq_left (sub_nonneg.mpr h)

private theorem AffineBetweenPutKnots.peel
    {S : Finset ℝ} {p : ℝ} (hp : p ∉ S) {f : ℝ → ℝ}
    (hf : AffineBetweenPutKnots (insert p S) f) :
    ∃ d : ℝ, AffineBetweenPutKnots S (fun x => f x - d*putPayoff p x) := by
  classical
  have ho : IsOpen ((S : Set ℝ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho p hp
  let l := p - ε/2
  let r := p + ε/2
  have hL : l < p := by dsimp [l]; linarith
  have hR : p < r := by dsimp [r]; linarith
  have hExcluded : ∀ k ∈ S, k ≤ l ∨ r ≤ k := by
    intro k hk
    by_contra! h
    have hkball : k ∈ Metric.ball p ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [l,r] at h
      constructor <;> linarith [h.1,h.2]
    exact (hball hkball) hk
  obtain ⟨aL,bL,hl⟩ := hf l p hL (fun k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inr le_rfl
    · exact (hExcluded k hk).imp id (hR.le.trans ·))
  obtain ⟨aR,bR,hr⟩ := hf p r hR (fun k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Or.inl le_rfl
    · exact (hExcluded k hk).imp (·.trans hL.le) id)
  refine ⟨bR-bL,fun a b hab hS => ?_⟩
  by_cases ha : p ≤ a
  · obtain ⟨u,v,h⟩ := hf a b hab (fun k hk =>
      (Finset.mem_insert.mp hk).elim (fun he => Or.inl (he.symm ▸ ha)) (hS k))
    exact ⟨u,v,fun x hx => by
      dsimp only
      rw [h x hx,putPayoff_eq_zero_of_le (ha.trans hx.1),mul_zero,sub_zero]⟩
  by_cases hb : b ≤ p
  · obtain ⟨u,v,h⟩ := hf a b hab (fun k hk =>
      (Finset.mem_insert.mp hk).elim (fun he => Or.inr (he.symm ▸ hb)) (hS k))
    refine ⟨u - (bR-bL)*p, v+(bR-bL),fun x hx => ?_⟩
    dsimp only
    rw [h x hx,putPayoff_eq_sub_of_le (hx.2.trans hb)]
    ring
  have hap := lt_of_not_ge ha
  have hpb := lt_of_not_ge hb
  obtain ⟨uL,vL,hLL⟩ := hf a p hap (fun k hk =>
      (Finset.mem_insert.mp hk).elim (fun he => Or.inr (he.symm ▸ le_rfl))
        (fun hk => (hS k hk).imp id (hpb.le.trans ·)))
  obtain ⟨uR,vR,hRR⟩ := hf p b hpb (fun k hk =>
      (Finset.mem_insert.mp hk).elim (fun he => Or.inl (he.symm ▸ le_rfl))
        (fun hk => (hS k hk).imp (·.trans hap.le) id))
  have hmax : max a l < p := max_lt hap hL
  have hmin : p < min b r := lt_min hpb hR
  have hSlopeL : vL = bL := by
    have h₁ := (hLL p ⟨hap.le,le_rfl⟩).symm.trans (hl p ⟨hL.le,le_rfl⟩)
    have h₂ := (hLL (max a l) ⟨le_max_left _ _,hmax.le⟩).symm.trans
      (hl (max a l) ⟨le_max_right _ _,hmax.le⟩)
    have h₃ : (vL-bL)*(p-max a l) = 0 := by linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hmax.ne'))
  have hSlopeR : vR = bR := by
    have h₁ := (hRR p ⟨le_rfl,hpb.le⟩).symm.trans (hr p ⟨le_rfl,hR.le⟩)
    have h₂ := (hRR (min b r) ⟨hmin.le,min_le_left _ _⟩).symm.trans
      (hr (min b r) ⟨hmin.le,min_le_right _ _⟩)
    have h₃ : (vR-bR)*(min b r-p) = 0 := by linear_combination h₂ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hmin.ne'))
  refine ⟨f p - bR*p,bR,fun x hx => ?_⟩
  dsimp only
  by_cases hxp : x ≤ p
  · rw [putPayoff_eq_sub_of_le hxp, hLL x ⟨hx.1,hxp⟩, hLL p ⟨hap.le,le_rfl⟩, hSlopeL]
    ring
  · have hpx := (lt_of_not_ge hxp).le
    rw [putPayoff_eq_zero_of_le hpx, hRR x ⟨hpx,hx.2⟩, hRR p ⟨le_rfl,hpb.le⟩, hSlopeR]
    ring

/-- The spline is a static portfolio of cash, underlying and the puts
whose strikes are the knots. Both affine tails use the same portfolio. -/
theorem exists_put_spline_replication (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : AffineBetweenPutKnots S f) :
    ∃ a b : ℝ, ∃ w : ℝ → ℝ,
      ∀ x, f x = a + b*x + ∑ k ∈ S, w k*putPayoff k x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f 0, f 1 - f 0, 0, fun x => ?_⟩
    let l := min x 0
    let r := max x 1
    have hl : l ≤ 0 := min_le_right _ _
    have hr : 1 ≤ r := le_max_right _ _
    have hlt : l < r := lt_of_le_of_lt hl (lt_of_lt_of_le zero_lt_one hr)
    obtain ⟨u,v,h⟩ := hf l r hlt (by simp)
    have h₀ := h 0 ⟨hl,zero_le_one.trans hr⟩
    have h₁ := h 1 ⟨hl.trans zero_le_one,hr⟩
    have hx := h x ⟨min_le_left _ _,le_max_left _ _⟩
    simp [h₀,h₁,hx]
  | @insert p S hp ih =>
    obtain ⟨d,hd⟩ := AffineBetweenPutKnots.peel hp hf
    obtain ⟨a,b,w,hw⟩ := ih _ hd
    let w' (k : ℝ) := if k = p then d else w k
    refine ⟨a,b,w',fun x => ?_⟩
    rw [Finset.sum_insert hp]
    have he : ∑ k ∈ S, w' k*putPayoff k x = ∑ k ∈ S, w k*putPayoff k x := by
      exact Finset.sum_congr rfl (fun k hk => by simp [w',ne_of_mem_of_not_mem hk hp])
    rw [he, show w' p = d by simp [w']]
    linarith [hw x]

namespace OneFixingMarket

/-- A reference spline on an injectively indexed quoted grid is tradable
by a static portfolio of that market's quoted puts. -/
theorem exists_staticCertificate_of_putSpline {K : Type*} [Fintype K]
    (market : OneFixingMarket K) (hinj : Function.Injective market.strikes) (S : ℝ → ℝ)
    (hS : AffineBetweenPutKnots (Finset.univ.image market.strikes) S) :
    ∃ g : StaticCertificate K, market.hedgeValue g = S := by
  classical
  obtain ⟨a,b,w,h⟩ := exists_put_spline_replication (Finset.univ.image market.strikes) S hS
  refine ⟨⟨a,b,w ∘ market.strikes,0⟩,?_⟩
  funext x
  rw [h x, Finset.sum_image (fun _ _ _ _ he => hinj he)]
  rfl

end OneFixingMarket
end DufetelleMath.MathematicalFinance
