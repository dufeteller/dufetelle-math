/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonCompactness
import LSV.NarrowStrongDensityIdentification
import LSV.Classical.OriginalGlobalOccupation
import LSV.Heston.Limits.CalibratedFluxes

/-! One outer extraction: initial data, all-time marginals and occupation
are identified on the SAME path law. Tightness and the mollification budget
are intermediate inputs to be discharged by the selected G0 estimates. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

abbrev PositivePath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)
abbrev PositiveSpaceTime := ℝ × (ℝ × ℝ)

def positiveCylinder (T : ℝ) : Measure PositiveSpaceTime :=
  (compactTimeMeasure T).prod (volume : Measure (ℝ × ℝ))

structure PositiveCommonLimit (T : ℝ) (hT : 0 < T)
    (Qn : ℕ → ProbabilityMeasure (PositivePath T))
    (pn : ℕ → PositiveSpaceTime → ℝ)
    (μlog : ProbabilityMeasure (ℝ × ℝ))
    (q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ) where
  pathLaw : ProbabilityMeasure (PositivePath T)
  index : ℕ → ℕ
  strict_index : StrictMono index
  path_convergence : Tendsto (fun n => Qn (index n)) atTop (𝓝 pathLaw)
  initial : pathLaw.map (fun u => u ⟨0,le_rfl,hT.le⟩) = μlog
  density : PositiveSpaceTime → ℝ
  measurable : Measurable density
  nonnegative : ∀ w, 0 ≤ density w
  integrable : Integrable density (positiveCylinder T)
  unit_slices : ∀ᵐ t ∂compactTimeMeasure T, (∫ z, density (t,z)) = 1
  strong_density : Tendsto (fun n => ∫ w, |pn (index n) w-density w|
    ∂positiveCylinder T) atTop (𝓝 0)
  ae_density : ∀ᵐ w ∂positiveCylinder T,
    Tendsto (fun n => pn (index n) w) atTop (𝓝 (density w))
  marginal_convergence : ∀ t : Icc (0 : ℝ) T,
    Tendsto (fun n => planarPathMarginal T hT.le (Qn (index n)) t)
      atTop (𝓝 (planarPathMarginal T hT.le pathLaw t))
  density_slices : ∀ᵐ t ∂compactTimeMeasure T,
    (planarPathMarginal T hT.le pathLaw t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (density (t,z)))
  occupation : (compactTimeMeasure T) ⊗ₘ
    narrowContinuousKernel (planarPathMarginal T hT.le pathLaw)
      (planarPathMarginal_continuous T hT.le pathLaw) =
    (positiveCylinder T).withDensity (fun w => ENNReal.ofReal (density w))
  calibrated : ∀ t : Icc (0 : ℝ) T,
    (planarPathMarginal T hT.le pathLaw t).map Prod.fst = q t

/-- Extract the path subsequence first, refine it for the density and retain
its initial limit and scalar marginal. No new extraction is needed for fluxes. -/
theorem positive_common_limit
    (T : ℝ) (hT : 0 < T) (Qn : ℕ → ProbabilityMeasure (PositivePath T))
    (pn : ℕ → PositiveSpaceTime → ℝ) (μlog : ProbabilityMeasure (ℝ × ℝ))
    (q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ)
    (ht : IsTightMeasureSet (range (fun n => (Qn n : Measure (PositivePath T)))))
    (hinit : Tendsto (fun n => (Qn n).map (fun u => u ⟨0,le_rfl,hT.le⟩))
      atTop (𝓝 μlog))
    (hpm : ∀ n, Measurable (pn n)) (hp0 : ∀ n w, 0 ≤ pn n w)
    (hpi : ∀ n, Integrable (pn n) (positiveCylinder T))
    (hunit : ∀ n, ∀ᵐ t ∂compactTimeMeasure T, (∫ z, pn n (t,z)) = 1)
    (hden : ∀ n, ∀ᵐ t ∂compactTimeMeasure T,
      (planarPathMarginal T hT.le (Qn n) t : Measure (ℝ × ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (pn n (t,z))))
    (hcal : ∀ n (t : Icc (0 : ℝ) T),
      (planarPathMarginal T hT.le (Qn n) t).map Prod.fst = q t)
    (hbudget : PositiveLocalMollificationBudget T pn) :
    Nonempty (PositiveCommonLimit T hT Qn pn μlog q) := by
  have hc : IsCompact (closure (range Qn)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨v,⟨n,rfl⟩,rfl⟩
    exact mem_range_self n
  obtain ⟨L,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let I := {v : ℝ × ℝ // 0 < v.1 ∧ v.1 < T ∧ 0 < v.2}
  let a := fun i : I => Icc i.1.1 T ×ˢ Metric.closedBall (0 : ℝ × ℝ) i.1.2
  have ha (i : I) : MeasurableSet (a i) :=
    measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  let f := fun n => pn (σ n)
  have hf (n : ℕ) : Integrable (f n) (positiveCylinder T) := hpi (σ n)
  have hloc (i : I) : TotallyBounded (range (fun n => ((hf n).restrict (s := a i)).toL1 (f n))) := by
    have hb : PositiveLocalMollificationBudget T f := by
      intro δ hδ hδT χ hχ hcχ
      obtain ⟨B,hB,h⟩ := hbudget δ hδ hδT χ hχ hcχ
      exact ⟨B,hB,fun n => h (σ n)⟩
    exact positive_local_density_totallyBounded T hT (fun n => Qn (σ n)) L hlim f
      (fun n => hpm (σ n)) (fun n => hp0 (σ n)) hf (fun n => hden (σ n)) hb
      i.1.1 i.2.1 i.2.2.1 i.1.2
  have htight : ∀ ε : ℝ, 0 < ε → ∃ i : I, ∀ n,
      (∫ w in (a i)ᶜ, |f n w| ∂positiveCylinder T) ≤ ε := by
    intro ε hε
    obtain ⟨δ,R,hδ,hδT,hR,hb⟩ := positive_space_time_tails T hT Qn pn hpi hp0 hunit hden ht ε hε
    exact ⟨⟨(δ,R),hδ,hδT,hR⟩,fun n => hb (σ n)⟩
  obtain ⟨k,hk,p,hm,h0,hi,hu,hconv,hae⟩ :=
    global_probability_density_subsequence (compactTimeMeasure T)
      (volume : Measure (ℝ × ℝ)) f hf (fun n => ae_of_all _ (hp0 (σ n)))
      (fun n => hunit (σ n)) a ha hloc htight
  let j := σ ∘ k
  have hj : StrictMono j := hσ.comp hk
  have hQ : Tendsto (fun n => Qn (j n)) atTop (𝓝 L) := hlim.comp hk.tendsto_atTop
  have hzero := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => Qn (j n)) L hQ (f := fun u => u ⟨0,le_rfl,hT.le⟩) (by fun_prop)
  have hI : L.map (fun u => u ⟨0,le_rfl,hT.le⟩) = μlog :=
    tendsto_nhds_unique hzero (hinit.comp hj.tendsto_atTop)
  have hn (t : Icc (0 : ℝ) T) : Tendsto (fun n => planarPathMarginal T hT.le (Qn (j n)) t)
      atTop (𝓝 (planarPathMarginal T hT.le L t)) := by
    simp only [planarPathMarginal_of_mem]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => Qn (j n)) L hQ (f := fun u => u t) (by fun_prop)
  have hD : ∀ᵐ t ∂compactTimeMeasure T, (planarPathMarginal T hT.le L t : Measure (ℝ × ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (p (t,z))) := by
    apply density_slices_of_narrow_and_spaceTime_L1 (compactTimeMeasure T)
      (fun n => planarPathMarginal T hT.le (Qn (j n))) (planarPathMarginal T hT.le L)
      (fun n => pn (j n)) p (fun n => hpi (j n)) hi
      (fun n => ae_of_all _ (hp0 (j n))) (ae_of_all _ h0) (fun n => hden (j n))
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T))]
        with t ht'
      exact hn ⟨t,ht'⟩
    · exact hconv
  have hC (t : Icc (0 : ℝ) T) : (planarPathMarginal T hT.le L t).map Prod.fst = q t := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hn t) continuous_fst
    have hh : Tendsto (fun _ : ℕ => q t) atTop (𝓝 ((planarPathMarginal T hT.le L t).map Prod.fst)) :=
      h.congr' (Eventually.of_forall (fun n => hcal (j n) t))
    exact tendsto_nhds_unique hh tendsto_const_nhds
  exact ⟨{
    pathLaw := L
    index := j
    strict_index := hj
    path_convergence := hQ
    initial := hI
    density := p
    measurable := hm
    nonnegative := h0
    integrable := hi
    unit_slices := hu
    strong_density := hconv
    ae_density := hae
    marginal_convergence := hn
    density_slices := hD
    occupation := continuous_curve_occupation_eq_density T _
      (planarPathMarginal_continuous T hT.le L) p hm hD
    calibrated := hC }⟩

end
end LSV.PositiveFactor.Scaffold
