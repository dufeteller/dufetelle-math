import LSV.Heston.Preparation.CanonicalCovariance
import LSV.LocalizedGlobalBrownianReconstruction
import LSV.RegularProgressivePrimitive
import LSV.LocalMartingaleIndistinguishable

/-! Candidate extraction of OriginalGlobalBracketDrivers and
OriginalGlobalBrownianReconstruction, on a fixed path law with explicit c.
The diagonal positivity premise is a pointwise fact for the completed
physical field, NOT uniform ellipticity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.HestonPreparation
noncomputable section

variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  [Fact ((0:ℝ)≤d.T)] (c : PlanarCoefficientField)
  (P : ProbabilityMeasure (Path d.T))

def covProcess (k : Fin 3) (t : Icc (0:ℝ) d.T) (u : Path d.T) : ℝ :=
  c.covariance k (t.1,u t)

theorem covProcess_progressive (k : Fin 3) :
    IsStronglyProgressive (planarNaturalPathFiltration d.T) (covProcess d c k) :=
  planarPathCoefficient_progressive d.T _ (c.covariance_measurable k)

theorem covProcess_primitive (k : Fin 3) (t : Icc (0:ℝ) d.T) (u : Path d.T) :
    d.progressivePrimitive hT.le (covProcess d c k) t u = c.pathCovariance d.T hT.le k t u := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change c.covariance k ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s)) = _
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2.trans t.2.2⟩]

theorem covProcess_path_integrable
    (hC : ∀k,Integrable (c.covariance k) (occupation d.T hT.le P)) (k : Fin 3) :
    ∀ᵐ u ∂(P:Measure (Path d.T)), IntegrableOn
      (fun s=>d.progressiveRealExtension hT.le (covProcess d c k) s u) (Ioc 0 d.T) := by
  have hi := coefficient_timeLaw_integrable d.T hT.le P (c.covariance k) (c.covariance_measurable k) (hC k)
  filter_upwards [hi.prod_left_ae] with u hu
  apply hu.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change c.covariance k (s,u (scalarTimeClamp d.T hT.le s)) =
    c.covariance k ((scalarTimeClamp d.T hT.le s).1,u (scalarTimeClamp d.T hT.le s))
  rw [scalarTimeClamp_value d.T hT.le s ⟨hs.1.le,hs.2⟩]

theorem canonical_regular_covariances
    (hC : ∀k,Integrable (c.covariance k) (occupation d.T hT.le P))
    (hpos : ∀ i w,0<c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) w) :
    ∃ A : Fin 3→Icc (0:ℝ) d.T→Path d.T→ℝ,
      (∀k,StronglyAdapted (completedNatural d.T P) (A k)) ∧
      (∀k u,Continuous (A k · u)) ∧ (∀k u,A k ⊥ u=0) ∧
      (∀i u,Monotone (A (PlanarCoefficientField.coordinateCovarianceIndex i i) · u)) ∧
      (∀ᵐu∂(P:Measure (Path d.T)),∀k t,A k t u=c.pathCovariance d.T hT.le k t u) := by
  classical
  have hh (k : Fin 3) := d.exists_regular_progressive_primitive hT.le
    (P:Measure (Path d.T)) (planarNaturalPathFiltration d.T) (covProcess d c k)
    (covProcess_progressive d c k) (covProcess_path_integrable d hT c P hC k)
  choose A ha hc hz hm he using hh
  refine ⟨A,ha,hc,hz,?_,?_⟩
  · intro i
    exact hm _ (fun t u=>(hpos i (t.1,u t)).le)
  · filter_upwards [ae_all_iff.mpr he] with u hu
    exact fun k t=>(hu k t).trans (covProcess_primitive d hT c k t u)

-- Construct both bracket drivers on one common regular covariance family.
theorem canonical_positive_drivers
    (hC : ∀k,Integrable (c.covariance k) (occupation d.T hT.le P))
    (hpos : ∀i w,0<c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) w)
    (V : CanonicalCovarianceCertificate d hT c P) :
    ∃ L : Fin 2→d.PositiveLocalBracketDriver hT (P:Measure (Path d.T)) (completedNatural d.T P),
      (∀i,(L i).driver=V.coordinate i) ∧
      (∀i,(L i).density=covProcess d c (PlanarCoefficientField.coordinateCovarianceIndex i i)) := by
  classical
  let μ : Measure (Path d.T) := P
  let ℱ := completedNatural d.T P
  obtain ⟨A,ha,hc,hz,hm,he⟩ := canonical_regular_covariances d hT c P hC hpos
  have hp (k : Fin 3) : IsStronglyProgressive ℱ (covProcess d c k) := by
    intro t
    exact (covProcess_progressive d c k t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t)))
  have hs (i : Fin 2) : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t u=>(V.coordinate i t u)^2-A (PlanarCoefficientField.coordinateCovarianceIndex i i) t u) μ := by
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u=>V.coordinate i t u*V.coordinate i t u-c.pathCovariance d.T hT.le
        (PlanarCoefficientField.coordinateCovarianceIndex i i) t u) _ (V.local_covariance i i)
    · intro u
      rw [V.zero]
      change 0*0-c.pathCovariance d.T hT.le (PlanarCoefficientField.coordinateCovarianceIndex i i) ⟨0,le_rfl,hT.le⟩ u=0
      rw [c.pathCovariance_zero,mul_zero,sub_zero]
    · intro t
      exact ((V.adapted i t).pow 2).sub (ha _ t)
    · intro u
      exact ((V.continuous i u).pow 2).sub (hc _ u)
    · filter_upwards [he] with u hu
      intro t
      rw [hu]
      ring
  have hex (i : Fin 2) : ∃ L : d.PositiveLocalBracketDriver hT μ ℱ,
      L.driver=V.coordinate i ∧ L.density=covProcess d c (PlanarCoefficientField.coordinateCovarianceIndex i i) := by
    refine ⟨{
      driver := V.coordinate i
      compensator := A (PlanarCoefficientField.coordinateCovarianceIndex i i)
      density := covProcess d c (PlanarCoefficientField.coordinateCovarianceIndex i i)
      driver_continuous := V.continuous i
      driver_zero := V.zero i
      compensator_adapted := ha _
      compensator_continuous := hc _
      compensator_monotone := hm i
      compensator_zero := hz _
      driver_local := V.local_coordinate i
      square_local := hs i
      density_progressive := hp _
      density_positive := fun t u=>hpos i (t.1,u t)
      density_path_integrable := covProcess_path_integrable d hT c P hC _
      compensator_actual := ?_
    },rfl,rfl⟩
    filter_upwards [he] with u hu
    intro t
    exact (hu _ t).trans (covProcess_primitive d hT c _ t u).symm
  choose L hdriver hdensity using hex
  exact ⟨L,hdriver,hdensity⟩

-- A fully explicit reconstruction from the above certificate. rho is constant.
theorem canonical_brownian_reconstruction
    (hC : ∀k,Integrable (c.covariance k) (occupation d.T hT.le P))
    (hpos : ∀i w,0<c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) w)
    (V : CanonicalCovarianceCertificate d hT c P)
    (ρ : ℝ) (hρb : |ρ|≤1)
    (hmix : ∀w,c.covariance 1 w=ρ*Real.sqrt (c.covariance 0 w)*Real.sqrt (c.covariance 2 w)) :
    let μ : Measure (Path d.T) := P
    let ℱ := completedNatural d.T P
    ∃ W B I J : Path d.T→C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>B u t) ∧
      Martingale (fun t u=>W u t*B u t-d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun _ _=>ρ)) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>W u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>B u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 2 t u))) J ∧
      (∀ᵐu∂μ,∀t,I u t=c.pathCompensated d.T hT.le 0 t u ∧
        J u t=c.pathCompensated d.T hT.le 1 t u) := by
  classical
  let μ : Measure (Path d.T) := P
  let ℱ := completedNatural d.T P
  obtain ⟨L,hdriver,hdensity⟩ := canonical_positive_drivers d hT c P hC hpos V
  obtain ⟨A,ha,hc,hz,_,he⟩ := canonical_regular_covariances d hT c P hC hpos
  have hρ : IsStronglyProgressive ℱ (fun _ _=>ρ) := by
    intro t
    exact stronglyMeasurable_const
  have hL0 : (L 0).density=covProcess d c 0 := by
    simpa [PlanarCoefficientField.coordinateCovarianceIndex] using hdensity 0
  have hL1 : (L 1).density=covProcess d c 2 := by
    simpa [PlanarCoefficientField.coordinateCovarianceIndex] using hdensity 1
  have hmixed : (fun t u=>ρ*Real.sqrt ((L 0).density t u)*Real.sqrt ((L 1).density t u))=covProcess d c 1 := by
    funext t u
    rw [hL0,hL1]
    exact (hmix (t.1,u t)).symm
  have hAe : ∀ᵐu∂μ,∀t,A 1 t u=d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t u=>ρ*Real.sqrt ((L 0).density t u)*Real.sqrt ((L 1).density t u))) t u := by
    rw [hmixed]
    filter_upwards [he] with u hu
    exact fun t=>(hu 1 t).trans (covProcess_primitive d hT c 1 t u).symm
  have hAlocal : ProbabilityTheory.Locally (fun X=>Martingale X ℱ μ) ℱ
      (fun t u=>(L 0).driver t u*(L 1).driver t u-A 1 t u) μ := by
    rw [hdriver 0,hdriver 1]
    apply d.local_martingale_congr_indistinguishable hT μ ℱ
      (fun t u=>V.coordinate 0 t u*V.coordinate 1 t u-c.pathCovariance d.T hT.le 1 t u)
      _ (by simpa [PlanarCoefficientField.coordinateCovarianceIndex] using V.local_covariance 0 1)
    · intro u
      rw [V.zero 0 u,V.zero 1 u]
      change 0*0-c.pathCovariance d.T hT.le 1 ⟨0,le_rfl,hT.le⟩ u=0
      rw [c.pathCovariance_zero,mul_zero,sub_zero]
    · intro t
      exact ((V.adapted 0 t).mul (V.adapted 1 t)).sub (ha 1 t)
    · intro u
      exact ((V.continuous 0 u).mul (V.continuous 1 u)).sub (hc 1 u)
    · filter_upwards [he] with u hu
      exact fun t=>by rw [hu 1 t]
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hIJ⟩ :=
    d.local_drivers_exists_global_brownian_reconstruction hT μ ℱ (L 0) (L 1) (A 1)
      (fun _ _=>ρ) (hc 1) (hz 1) hρ (fun _ _=>hρb) hAe hAlocal
  simp only [μ,ℱ,completedNatural,relativeCompletedFiltration_idempotent] at hW hB hcorr hI hJ
  rw [hL0] at hI
  rw [hL1] at hJ
  refine ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,?_⟩
  filter_upwards [hIJ,V.actual] with u hu hv
  intro t
  exact ⟨(hu t).1.trans (by rw [hdriver 0]; exact hv 0 t),
    (hu t).2.trans (by rw [hdriver 1]; exact hv 1 t)⟩

end
end LSV.HestonPreparation
