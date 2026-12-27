/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorProfiles

/-!
# Extension of local profiles to the line

A common compact support in the open interval makes all extensions
identically zero in a neighborhood of each finite endpoint.
Time derivatives at zero and at the horizon are relative derivatives.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

namespace Model
variable (d : Model)

abbrev strip := (Icc 0 d.T) ×ˢ d.I
def fill (u : ℝ × ℝ → ℝ) := d.strip.indicator u

theorem fill_eq {t y : ℝ} (ht : t ∈ Icc 0 d.T) (hy : y ∈ d.I) (u : ℝ × ℝ → ℝ) :
    d.fill u (t,y) = u (t,y) :=
  indicator_of_mem (show (t,y) ∈ d.strip from ⟨ht,hy⟩) _

theorem fill_profile {K : Set ℝ} (hk : IsCompact K) (hsub : K ⊆ d.I) {u : ℝ × ℝ → ℝ}
    (hc : ContinuousOn u d.strip)
    (hz : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, y ∉ K → u (t,y) = 0) :
    Profile d K (d.fill u) := by
  classical
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) (hy : y ∉ K) : d.fill u (t,y) = 0 := by
    by_cases h : y ∈ d.I
    · exact (d.fill_eq ht h _).trans (hz t ht y h hy)
    exact indicator_of_notMem (show (t,y) ∉ d.strip from fun h' => h h'.2) _
  refine ⟨?_,?_,he⟩
  · have hm := hc.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const
      (measurableSet_Icc.prod d.isOpen.measurableSet)
    convert hm using 1
    funext w
    by_cases hw : w ∈ d.strip <;> simp only [fill,indicator,piecewise,hw,ite_true,ite_false]
  · rintro ⟨t,y⟩ ⟨ht,_⟩
    by_cases hy : y ∈ d.I
    · have hnear : ∀ᶠ z in 𝓝[(Icc 0 d.T ×ˢ (univ : Set ℝ))] (t,y), z ∈ d.strip := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt (d.isOpen.mem_nhds hy))]
          with z hz h
        exact ⟨hz.1,h⟩
      exact ((hc _ ⟨ht,hy⟩).mono_of_mem_nhdsWithin hnear).congr_of_eventuallyEq
        (hnear.mono fun _ hw => indicator_of_mem hw _) (d.fill_eq ht hy _)
    have ha : y ∉ K := by
      exact fun h => hy (hsub h)
    refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (he _ ht _ ha)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt (hk.isClosed.isOpen_compl.mem_nhds ha))]
      with z hz h
    exact he _ hz.1 _ h

theorem fill_time {u v : ℝ × ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I,
      HasDerivWithinAt (fun s => u (s,y)) (v (t,y)) (Icc 0 d.T) t)
    (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) :
    HasDerivWithinAt (fun s => d.fill u (s,y)) (d.fill v (t,y)) (Icc 0 d.T) t := by
  by_cases hy : y ∈ d.I
  · rw [d.fill_eq ht hy v]
    exact (hd t ht y hy).congr (fun _ hs => d.fill_eq hs hy _) (d.fill_eq ht hy _)
  have he (f : ℝ × ℝ → ℝ) (s : ℝ) : d.fill f (s,y) = 0 :=
    indicator_of_notMem (show (s,y) ∉ d.strip from fun hh => hy hh.2) _
  simp only [he]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

theorem fill_space {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ d.I)
    {u v : ℝ × ℝ → ℝ} (hu : Profile d K (d.fill u)) (hv : Profile d K (d.fill v))
    (hd : ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, HasDerivAt (fun z => u (t,z)) (v (t,y)) y)
    (t : ℝ) (ht : t ∈ Icc 0 d.T) (y : ℝ) :
    HasDerivAt (fun z => d.fill u (t,z)) (d.fill v (t,y)) y := by
  by_cases hy : y ∈ d.I
  · rw [d.fill_eq ht hy v]
    exact (hd t ht y hy).congr_of_eventuallyEq
      ((d.isOpen.eventually_mem hy).mono fun _ hz => d.fill_eq ht hz _)
  have h : y ∉ K := fun hh => hy (hi hh)
  rw [hv.outside t ht y h]
  apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [hk.isClosed.isOpen_compl.eventually_mem h] with z hz
  exact hu.outside t ht z hz

end Model
end
end LSV.Interval
