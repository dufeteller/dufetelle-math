/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GaussianProcessL2Convergence
import LSV.LocalizedPredictableDensity
import LSV.UniformGridItoApproximation
import LSV.LocalizedItoRepresentatives

/-! Joint Gaussian laws for deterministic Itô integrals. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace LSV

private theorem gaussian_deterministic_elementary_integrals
    {Ω I E : Type*} [MeasurableSpace Ω] [LinearOrder I]
    {μ : Measure Ω} {W : I → Ω → ℝ} (hW : IsGaussianProcess W μ)
    (grid : ℕ → I) (N : ℕ) (c : E → ℕ → ℝ) :
    IsGaussianProcess (fun e : E × I => elementaryMartingaleProcess W grid (fun k _ => c e.1 k) N e.2) μ := by
  classical
  apply hW.of_isGaussianProcess
  intro e
  let a := fun k : Fin N => min e.2 (grid (k.val+1))
  let b := fun k : Fin N => min e.2 (grid k.val)
  let chosen : Finset I := (Finset.univ.image a) ∪ (Finset.univ.image b)
  let a₁ (k : Fin N) : chosen := ⟨a k,Finset.mem_union_left _ (mem_image_of_mem a (mem_univ _))⟩
  let b₁ (k : Fin N) : chosen := ⟨b k,Finset.mem_union_right _ (mem_image_of_mem b (mem_univ _))⟩
  let L := ∑ k : Fin N, c e.1 k.val •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chosen => ℝ) (a₁ k)-
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : chosen => ℝ) (b₁ k))
  refine ⟨chosen,L,fun ω => ?_⟩
  rw [elementaryMartingaleProcess,← Fin.sum_univ_eq_sum_range]
  simp only [elementaryMartingaleSegment,L,_root_.sum_apply,smul_apply,sub_apply,
    ContinuousLinearMap.proj_apply,Finset.restrict_def,a₁,b₁,a,b,smul_eq_mul]

namespace OriginalLSVCoefficientValues

/-- A family of bounded deterministic measurable integrands integrated against
a Gaussian unit-clock driver gives a jointly Gaussian Itô family. -/
theorem exists_deterministic_Ito_gaussian_process
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (f : E → Icc (0 : ℝ) d.T → ℝ)
    (hf : ∀ e, Measurable (f e)) (C : E → ℝ) (hC : ∀ e, 0 ≤ C e)
    (hBound : ∀ e t, |f e t| ≤ C e) :
    ∃ J : E → Icc (0 : ℝ) d.T → Ω → ℝ,
      (∀ e, Martingale (J e) ℱ μ ∧
        d.IsUniformGridItoIntegral hT.le μ ℱ W (fun s _ => f e (scalarTimeClamp d.T hT.le s)) (J e)) ∧
      IsGaussianProcess (fun i : E × Icc (0 : ℝ) d.T => J i.1 i.2) μ := by
  let I := Icc (0 : ℝ) d.T
  let grid := d.scalarNormalizationGrid hT.le
  let U := fun (e : E) (t : I) (_ : Ω) => f e t
  let H := fun e => d.predictablePastAverage hT.le (U e)
  let Q := fun (n : ℕ) (e : E) (t : I) => elementaryMartingaleProcess W (grid n) (H e n) (n+1) t
  have hW₂ (t : I) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hU (e : E) : IsStronglyProgressive ℱ (U e) := by
    intro t
    exact ((hf e).comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hUb (e : E) (t : I) (ω : Ω) : |U e t ω| ≤ C e := hBound e t
  have hE (e : E) := d.exists_uniformGridItoIntegral_of_progressive hT μ ℱ W hW hQ hW₂
    (U e) (hU e) (C e) (hC e) (hUb e)
  choose J hJM hJ using hE
  have hHb (e : E) (n k : ℕ) (ω : Ω) : |H e n k ω| ≤ C e :=
    d.predictablePastAverage_bound hT (U e) (C e) (hC e) (hUb e) n k ω
  let c (e : E) (n k : ℕ) : ℝ :=
    d.predictablePastAverage hT.le (fun t (_ : Unit) => f e t) n k ()
  have hHc (e : E) (n k : ℕ) (ω : Ω) : H e n k ω = c e n k := rfl
  have hQ₂ (n : ℕ) (i : E × I) : MemLp (Q n i.1 i.2) 2 μ :=
    elementaryMartingaleProcess_memLp_two μ W hW₂ (grid n) (H i.1 n) (n+1)
      (fun k _ => ((d.predictablePastAverage_adapted hT.le ℱ (U i.1) (hU i.1) n k).mono
        (ℱ.le _)).aestronglyMeasurable) (C i.1) (fun k _ => hHb i.1 n k) i.2
  have hStepGauss (n : ℕ) : IsGaussianProcess (fun i : E × I => Q n i.1 i.2) μ := by
    have hG := gaussian_deterministic_elementary_integrals hWg (grid n) (n+1) (fun i k => c i n k)
    apply hG.congr
    intro i
    exact ae_of_all _ (fun ω => by simp only [Q,elementaryMartingaleProcess,elementaryMartingaleSegment,hHc])
  refine ⟨J,fun e => ⟨hJM e,hJ e⟩,?_⟩
  have hQl (i : E × I) : Tendsto (fun n => ∫ ω,(Q n i.1 i.2 ω-J i.1 i.2 ω)^2 ∂μ) atTop (𝓝 0) := by
    obtain ⟨r,_,hr,hLe⟩ := (hJ i.1).uniform_approximation_error (hT := hT) (hJM i.1) hW hQ hW₂
      (H i.1) (fun _ => C i.1) (fun _ => hC i.1)
      (d.predictablePastAverage_adapted hT.le ℱ (U i.1) (hU i.1)) (hHb i.1)
      (d.predictablePastAverage_energy_tendsto hT μ ℱ (U i.1) (hU i.1) (C i.1) (hC i.1) (hUb i.1))
    exact squeeze_zero (fun n => integral_nonneg (fun ω => sq_nonneg _)) (fun n => hLe n i.2) hr
  let X (n : ℕ) (i : E × I) := (hQ₂ n i).toLp (Q n i.1 i.2)
  let Y (i : E × I) := ((hJ i.1).integral_memLp i.2).toLp (J i.1 i.2)
  have hX (n : ℕ) : IsGaussianProcess (fun i => (X n i : Ω → ℝ)) μ :=
    (hStepGauss n).congr (fun i => (hQ₂ n i).coeFn_toLp.symm)
  have hLim (i : E × I) : Tendsto (fun n => X n i) atTop (𝓝 (Y i)) :=
    tendsto_toLp_of_square_error μ (fun n => Q n i.1 i.2) (J i.1 i.2)
      (fun n => hQ₂ n i) ((hJ i.1).integral_memLp i.2) (hQl i)
  exact (DufetelleMath.Probability.isGaussianProcess_of_tendsto_L2 μ hX hLim).congr
    (fun i => ((hJ i.1).integral_memLp i.2).coeFn_toLp)

/-- A continuous unit-clock driver gives an almost surely continuous
version of every coordinate of the deterministic-integrand Gaussian family. -/
theorem exists_deterministic_Ito_gaussian_continuous_process
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (f : E → Icc (0 : ℝ) d.T → ℝ) (hf : ∀ e, Measurable (f e))
    (C : E → ℝ) (hC : ∀ e, 0 ≤ C e) (hBound : ∀ e t, |f e t| ≤ C e) :
    ∃ J : E → Icc (0 : ℝ) d.T → Ω → ℝ,
      (∀ e, Martingale (J e) ℱ μ ∧ (∀ᵐ ω ∂μ, Continuous (J e · ω)) ∧
        d.IsUniformGridItoIntegral hT.le μ ℱ W (fun s _ => f e (scalarTimeClamp d.T hT.le s)) (J e)) ∧
      IsGaussianProcess (fun i : E × Icc (0 : ℝ) d.T => J i.1 i.2) μ := by
  obtain ⟨J,hJ,hG⟩ := d.exists_deterministic_Ito_gaussian_process hT μ ℱ W hW hQ hWg f hf C hC hBound
  have hW₂ (t : Icc (0 : ℝ) d.T) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hExist (e : E) := (hJ e).2.exists_continuous_version (hT := hT) hW hW₂ hWc
  choose K hKM hKC hK using hExist
  refine ⟨K,fun e => ⟨hKM e,hKC e,hK e⟩,hG.congr (fun i => ?_)⟩
  exact (hJ i.1).2.unique (hT := hT) (hK i.1) hW hQ hW₂ i.2

end OriginalLSVCoefficientValues
end LSV
