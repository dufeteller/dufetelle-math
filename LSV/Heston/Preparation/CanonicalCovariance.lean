import LSV.Classical.WholeSpaceOriginalCovarianceMartingales
import LSV.Classical.OriginalGlobalBracketDrivers
import LSV.PlanarGeneratorTestBounds
import Mathlib.Tactic

/-! v1.1. Extraction of the generic portion of the two existing G0 proofs.
The law P is an input to this auxiliary reconstruction, so it CANNOT be
re-selected. The actual compact martingale problem and occupation L1
budgets must have been constructed by E2/E1. No coefficient of d other
than the horizon is used. Candidate, not elaborated in Lean. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.HestonPreparation
noncomputable section

abbrev Path (T : ℝ) := C(Icc (0:ℝ) T,ℝ×ℝ)

def occupation (T : ℝ) (hT : 0≤T) (P : ProbabilityMeasure (Path T)) : Measure (ℝ×(ℝ×ℝ)) :=
  (compactTimeMeasure T)⊗ₘ narrowContinuousKernel (planarPathMarginal T hT P)
    (planarPathMarginal_continuous T hT P)

def completedNatural (T : ℝ) (P : ProbabilityMeasure (Path T)) :=
  relativeCompletedFiltration (P:Measure (Path T)) (planarNaturalPathFiltration T)

theorem compact_generator_integrable
    (c : PlanarCoefficientField) (μ : Measure (ℝ×(ℝ×ℝ)))
    (hD : ∀ i, Integrable (c.drift i) μ)
    (hC : ∀ i, Integrable (c.covariance i) μ)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (c.generator φ) μ := by
  have hi (i:Fin 5) : Integrable (c.generatorVector i) μ := by
    fin_cases i
    · exact hD 0
    · exact hD 1
    · exact (hC 0).div_const 2
    · exact hC 1
    · exact (hC 2).div_const 2
  obtain ⟨B,hB,L,hjet⟩ := compact_spatialDifferentialJet_bounds_lipschitz φ hφ hc
  unfold PlanarCoefficientField.generator spatialLinearGenerator
  apply integrable_finsetSum
  intro i _
  exact (hi i).bdd_mul
    (((spatialTestJet_smooth φ hφ i.succ).continuous.measurable.comp measurable_snd).aestronglyMeasurable)
    (ae_of_all _ (fun w=>(hjet i).1 w.2))

theorem coefficient_timeLaw_integrable (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure (Path T)) (f : ℝ×(ℝ×ℝ)→ℝ)
    (hm : Measurable f) (hi : Integrable f (occupation T hT P)) :
    Integrable (fun w:ℝ×Path T=>f (w.1,w.2 (scalarTimeClamp T hT w.1)))
      ((volume.restrict (Ioc 0 T)).prod (P:Measure (Path T))) := by
  unfold occupation at hi
  rw [planarPathOccupation_eq_map T hT P] at hi
  have hev : Measurable (fun w:ℝ×Path T=>(w.1,w.2 (scalarTimeClamp T hT w.1))) := by fun_prop
  have hp := (integrable_map_measure hm.aestronglyMeasurable hev.aemeasurable).mp hi
  exact hp.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl)

-- Fixed-law version of exists_global_path_law_original_coordinate_localizers.
-- All the localizers below are exactly those in the existing proof.
theorem canonical_coordinate_localizers
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    (c : PlanarCoefficientField) (P : ProbabilityMeasure (Path d.T))
    (hD : ∀ i, Integrable (c.drift i) (occupation d.T hT.le P))
    (hC : ∀ i, Integrable (c.covariance i) (occupation d.T hT.le P))
    (hcompact : ∀ φ : ℝ×ℝ→ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (c.pathGeneratorCompensated φ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure (Path d.T))) :
    let μ : Measure (Path d.T) := P
    let ℱ := completedNatural d.T P
    ∃ V:Fin 2→Icc (0:ℝ) d.T→Path d.T→ℝ,
      (∀i,StronglyAdapted ℱ (V i)) ∧ (∀i u,Continuous (V i · u)) ∧ (∀i u,V i ⊥ u=0) ∧
      (∀i,ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ (V i) μ) ∧
      (∀ᵐu∂μ,∀i t,V i t u=c.pathCompensated d.T hT.le i t u) ∧
      ∃σ:ℕ→Path d.T→Icc (0:ℝ) d.T,
        (∀n,IsStoppingTime ℱ (fun u=>(σ n u:WithTop (Icc (0:ℝ) d.T)))) ∧
        (∀n u,σ n u≤planarPathExit d.T hT.le (n+1:ℝ) u) ∧
        (∀ᵐu∂μ,Monotone (σ · u)) ∧ (∀ᵐu∂μ,∃N:ℕ,∀n≥N,σ n u=⊤) ∧
        (∀n i t u,‖V i (min t (σ n u)) u‖≤(n+1:ℝ)) ∧
        ∀n i,Martingale (fun t u=>V i (min t (σ n u)) u) ℱ μ := by
  let μ : Measure (Path d.T) := P
  let ℱ := completedNatural d.T P
  have hi (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
      Integrable (c.generator φ) (occupation d.T hT.le P) :=
    compact_generator_integrable c _ hD hC φ hφ hc
  have hr (i:Fin 2) : ∃ V:Icc (0:ℝ) d.T→Path d.T→ℝ,
      StronglyAdapted ℱ V ∧ (∀u,Continuous (V · u)) ∧ (∀u,V ⊥ u=0) ∧
      (∀ᵐu∂μ,∀t,V t u=c.pathCompensated d.T hT.le i t u) ∧
      ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ V μ := by
    let M:=c.pathCompensated d.T hT.le i
    have hMa:StronglyAdapted ℱ M := by
      intro t
      apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)
      apply planarPathPast_stronglyMeasurable_of_measurable t (M t)
      · change Measurable (c.pathCompensated d.T hT.le i t)
        rw [←c.pathGeneratorCompensated_coordinate]
        exact c.pathGeneratorCompensated_measurable (planarPathCoordinate i) (planarPathCoordinate_smooth i) d.T hT.le t
      · exact c.pathCompensated_past d.T hT.le i t
    have hMl:ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ M μ := by
      have hh:=d.planar_smooth_generator_local_martingale_of_compact_tests hT c P hi hcompact
        (planarPathCoordinate i) (planarPathCoordinate_smooth i)
      rwa [c.pathGeneratorCompensated_coordinate] at hh
    have hgen : c.generator (planarPathCoordinate i)=c.drift i := funext (c.generator_coordinate i)
    have hGi : Integrable (c.generator (planarPathCoordinate i)) (occupation d.T hT.le P) :=
      hgen.symm ▸ hD i
    have hMc:=c.pathGeneratorCompensated_continuous_time_of_occupation (planarPathCoordinate i)
      (planarPathCoordinate_smooth i) d.T hT.le P hGi
    rw [c.pathGeneratorCompensated_coordinate] at hMc
    have hM0:∀u,M ⊥ u=0 := c.pathCompensated_zero d.T hT.le i
    obtain ⟨V,hVa,hVc,hV0,hVe,hVl⟩:=d.local_martingale_exists_regular_continuous_version hT μ ℱ M hMa hMl hMc hM0
    simp only [μ,ℱ,completedNatural,relativeCompletedFiltration_idempotent] at hVa hVl
    exact ⟨V,hVa,hVc,hV0,hVe,hVl⟩
  choose V hVa hVc hV0 hVe hVl using hr
  obtain ⟨σ,hσ,hσm,hσend,hb,hσM⟩:=d.continuous_local_martingale_pair_common_bounded_stops
    hT μ ℱ V hVl hVa hVc hV0
  let χ:=fun n:ℕ=>planarPathExit d.T hT.le (n+1:ℝ)
  have hχ (n:ℕ):IsStoppingTime ℱ (fun u=>(χ n u:WithTop (Icc (0:ℝ) d.T))) :=
    fun t=>le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t _
      (planarPathExit_isStoppingTime d.T hT.le (n+1:ℝ) t)
  let ζ:=fun (n:ℕ) u=>min (σ n u) (χ n u)
  have hζ (n:ℕ):IsStoppingTime ℱ (fun u=>(ζ n u:WithTop (Icc (0:ℝ) d.T))) := by
    simpa only [ζ,WithTop.coe_min] using (hσ n).min (hχ n)
  refine ⟨V,hVa,hVc,hV0,hVl,ae_all_iff.mpr hVe,ζ,hζ,(fun n u=>min_le_right _ _),?_,?_,?_,?_⟩
  · filter_upwards [hσm] with u hu
    intro m n hmn
    apply min_le_min (hu hmn)
    exact energyLevelStop_mono_level (fun t (v:Path d.T)=>‖planarStoppedPath t v‖) u
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · filter_upwards [hσend] with u hu
    obtain ⟨N,hN⟩:=hu
    obtain ⟨K,hK⟩:=energyLevelStop_exhausts
      (fun t (v:Path d.T)=>‖planarStoppedPath t v‖) planarStoppedPath_norm_monotone u
    exact ⟨max N K,fun n hn=>by
      dsimp only [ζ,χ,planarPathExit]
      rw [hN n ((le_max_left N K).trans hn),hK n ((le_max_right N K).trans hn),min_self]⟩
  · intro n i t u
    have hh:=hb n i (min t (ζ n u)) u
    rw [min_eq_left ((min_le_right _ _).trans (min_le_left (σ n u) (χ n u)))] at hh
    exact hh
  · intro n i
    have hh:=d.continuous_martingale_stopped hT μ ℱ _ (hσM n i)
      (fun u=>(hVc i u).comp (continuous_id.min continuous_const)) (χ n) (hχ n)
    convert hh using 1
    funext t u
    congr 1
    dsimp only [ζ]
    ac_rfl

-- A certificate is a conclusion of the preceding construction, not a
-- terminal scientific hypothesis. The law and c are parameters, not fields.
structure CanonicalCovarianceCertificate (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)] (c : PlanarCoefficientField)
    (P : ProbabilityMeasure (Path d.T)) where
  coordinate : Fin 2→Icc (0:ℝ) d.T→Path d.T→ℝ
  adapted : ∀i, StronglyAdapted (completedNatural d.T P) (coordinate i)
  continuous : ∀i u, Continuous (coordinate i · u)
  zero : ∀i u, coordinate i ⊥ u=0
  actual : ∀ᵐu∂(P:Measure (Path d.T)),∀i t, coordinate i t u=c.pathCompensated d.T hT.le i t u
  local_coordinate : ∀i, ProbabilityTheory.Locally
    (fun X=>Martingale X (completedNatural d.T P) (P:Measure (Path d.T)))
    (completedNatural d.T P) (coordinate i) (P:Measure (Path d.T))
  local_covariance : ∀i j, ProbabilityTheory.Locally
    (fun X=>Martingale X (completedNatural d.T P) (P:Measure (Path d.T)))
    (completedNatural d.T P)
    (fun t u=>coordinate i t u*coordinate j t u-c.pathCovariance d.T hT.le
      (PlanarCoefficientField.coordinateCovarianceIndex i j) t u) (P:Measure (Path d.T))

theorem canonical_covariance_certificate
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    (c : PlanarCoefficientField) (P : ProbabilityMeasure (Path d.T))
    (hD : ∀i, Integrable (c.drift i) (occupation d.T hT.le P))
    (hC : ∀i, Integrable (c.covariance i) (occupation d.T hT.le P))
    (hcompact : ∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Martingale (c.pathGeneratorCompensated φ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure (Path d.T))) : Nonempty (CanonicalCovarianceCertificate d hT c P) := by
  let μ : Measure (Path d.T) := P
  let ℱ := completedNatural d.T P
  obtain ⟨V,hVa,hVc,hV0,hVl,hVe,σ,hσ,hspace,hσm,hσend,hb,hσM⟩ :=
    canonical_coordinate_localizers d hT c P hD hC hcompact
  have hi (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
      Integrable (c.generator φ) (occupation d.T hT.le P) :=
    compact_generator_integrable c _ hD hC φ hφ hc
  have hDt := fun i=>coefficient_timeLaw_integrable d.T hT.le P (c.drift i) (c.drift_measurable i) (hD i)
  have hCt := fun i=>coefficient_timeLaw_integrable d.T hT.le P (c.covariance i) (c.covariance_measurable i) (hC i)
  have hQM (n:ℕ) (i j:Fin 2):Martingale
      (fun t u=>V i (min t (σ n u)) u*V j (min t (σ n u)) u-
        c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) (min t (σ n u)) u) ℱ μ := by
    apply d.planar_covariance_martingale_on_common_stop hT c P hi hcompact hDt hCt V hVc hVe
      (σ n) (hσ n) (n+1) _ (hσM n) (n+1:ℝ) (hb n) i j
    simpa only [Nat.cast_add,Nat.cast_one] using hspace n
  refine ⟨⟨V,hVa,hVc,hV0,hVe,hVl,?_⟩⟩
  intro i j
  have hz:∀u,V i ⊥ u*V j ⊥ u-c.pathCovariance d.T hT.le
      (PlanarCoefficientField.coordinateCovarianceIndex i j) ⊥ u=0 := by
    intro u
    rw [hV0 i u,hV0 j u]
    change 0*0-c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i j) ⟨0,le_rfl,hT.le⟩ u=0
    rw [c.pathCovariance_zero,mul_zero,sub_zero]
  apply d.locally_martingale_of_compact_stops hT.le μ ℱ _ (ae_of_all _ hz) σ hσ hσm _ (fun n=>hQM n i j)
  filter_upwards [hσend] with u hu
  obtain ⟨N,hN⟩:=hu
  exact ⟨N,fun n hn=>congrArg Subtype.val (hN n hn)⟩

end
end LSV.HestonPreparation
