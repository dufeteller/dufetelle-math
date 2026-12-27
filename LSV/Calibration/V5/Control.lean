/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SpaceBand
import LSV.Interval.RateAverages

/-!
# Compact reduction for temporal and spatial rates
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

open LSV.Interval (Controlled)

namespace Band
variable (W : Band P ι)

theorem control (φ : ι → smoothCompactTests) (hφ : W.A.test = fun i => boundedTest (φ i)) :
    Controlled W.temporal ∧ Controlled W.spatial := by
  let K := ⋃ i, Prod.fst '' tsupport ((φ i) : ℝ × ℝ → ℝ)
  have hk : IsCompact K :=
    isCompact_iUnion fun i => IsCompact.image (φ i).property.2 continuous_fst
  obtain ⟨M,hM⟩ := hk.bddAbove
  let y := M + 1
  have hy : y ∉ K := fun h => (show M < y by unfold y; linarith).not_ge (hM h)
  have he (x : ℝ) (hx : x ∉ K) (s : ℝ) (v : ι → ℝ) :

      W.E (s,v,x) = W.E (s,0,0) := by
    have hz (i : ι) (u : ℝ) : W.A.test i (x,u) = 0 := by
      rw [hφ]
      change φ i (x,u) = 0
      by_contra hn
      exact hx (mem_iUnion.mpr ⟨i,(x,u),subset_tsupport _ hn,rfl⟩)
    funext u
    simp only [E,Stage.exponent,family,Stage.atTime,hz,mul_zero,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero]
  have hz (x : ℝ) (hx : x ∉ K) (s : ℝ) (v : ι → ℝ) :
      W.Z (s,v,x) = W.Z (s,0,0) := by
    change (∫ y in d.I, exp (W.E (s,v,x) y)) = ∫ y in d.I, exp (W.E (s,0,0) y)
    rw [he x hx]
  have hs (x : ℝ) (hx : x ∉ K) (s : ℝ) (v : ι → ℝ) : W.spatial (s,v,x) = 0 := by
    have h₀ : (W.family s).deviation v =ᶠ[𝓝 x] 0 := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with u hu
      change (W.family s).scale * log (W.Z (s,v,u)) -
        (W.family s).scale * log (W.Z (s,0,0)) = 0
      rw [hz u hu,sub_self]
    change deriv (deriv ((W.family s).deviation v)) x - deriv ((W.family s).deviation v) x = 0
    rw [h₀.deriv.deriv.eq_of_nhds,h₀.deriv.eq_of_nhds]
    simp
  constructor
  · refine ⟨W.temporal_continuous,insert y K,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ K
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    refine ⟨y,mem_insert _ _,fun t v => ?_⟩
    unfold temporal partitionRate tiltRate
    rw [hz x h,hz y hy,he x h,he y hy]
  · refine ⟨W.spatial_continuous φ hφ,insert y K,hk.insert _,fun x => ?_⟩
    by_cases h : x ∈ K
    · exact ⟨x,mem_insert_of_mem _ h,fun _ _ => rfl⟩
    exact ⟨y,mem_insert _ _,fun t v => (hs x h t v).trans (hs _ hy t v).symm⟩

end Band
end
end LSV.Calibration.V5
