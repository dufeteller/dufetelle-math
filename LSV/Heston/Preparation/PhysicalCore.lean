import LSV.Heston.Preparation.CanonicalBrownian
import LSV.Heston.Preparation.PriceMartingale
import LSV.Classical.OriginalCalibratedWeakExistence
import Mathlib.Tactic

/-! Candidate E1/E3/K0 endpoint. Explicit physical field and reconstruction
on the SAME path measure. This is the assembly FROM the analytic E1/E2
certificates, not a proof of their construction. Public existence must
construct every certificate from the original hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

def repairFactor (y : ℝ) : ℝ := if 0<y then y else 1

theorem repairFactor_pos (y : ℝ) : 0<repairFactor y := by
  unfold repairFactor
  split <;> positivity

theorem repairFactor_eq (y : ℝ) (hy : 0<y) : repairFactor y=y := by
  simp [repairFactor,hy]

theorem repairFactor_measurable : Measurable repairFactor := by
  exact measurable_id.piecewise (measurableSet_Ioi (a:=(0:ℝ))) measurable_const

def safeLocalVariance (d : OriginalLSVCoefficientValues) (tx : ℝ×ℝ) : ℝ :=
  if tx.1∈Icc 0 d.T then d.a tx else d.amin

theorem safeLocalVariance_pos (d : OriginalLSVCoefficientValues) (tx : ℝ×ℝ) :
    0<safeLocalVariance d tx := by
  unfold safeLocalVariance
  split
  · rename_i ht
    exact d.amin_pos.trans_le (d.a_bounds tx.1 ht tx.2).1
  · exact d.amin_pos

theorem safeLocalVariance_measurable (d : OriginalLSVCoefficientValues) : Measurable (safeLocalVariance d) :=
  d.a_measurable.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

def effectivePhysicalVariance (d : OriginalLSVCoefficientValues) (M : ℝ×ℝ→ℝ)
    (w : ℝ×(ℝ×ℝ)) : ℝ := safeLocalVariance d (w.1,w.2.1)*repairFactor w.2.2/M (w.1,w.2.1)

theorem effectivePhysicalVariance_pos (d : OriginalLSVCoefficientValues) (M : ℝ×ℝ→ℝ)
    (hM : ∀tx,0<M tx) (w : ℝ×(ℝ×ℝ)) : 0<effectivePhysicalVariance d M w :=
  div_pos (mul_pos (safeLocalVariance_pos d _) (repairFactor_pos _)) (hM _)

theorem effectivePhysicalVariance_measurable (d : OriginalLSVCoefficientValues) (M : ℝ×ℝ→ℝ)
    (hM : Measurable M) : Measurable (effectivePhysicalVariance d M) := by
  unfold effectivePhysicalVariance
  exact (((safeLocalVariance_measurable d).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (repairFactor_measurable.comp measurable_snd.snd)).div
    (hM.comp (measurable_fst.prodMk measurable_snd.fst))

def physicalField (d : OriginalLSVCoefficientValues) (κ θ ξ ρ : ℝ)
    (M : ℝ×ℝ→ℝ) (hM : Measurable M) : PlanarCoefficientField where
  drift := ![fun w=>-effectivePhysicalVariance d M w/2,fun w=>κ*(θ-repairFactor w.2.2)]
  covariance := ![effectivePhysicalVariance d M,
    fun w=>ρ*Real.sqrt (effectivePhysicalVariance d M w)*Real.sqrt (ξ^2*repairFactor w.2.2),
    fun w=>ξ^2*repairFactor w.2.2]
  drift_measurable := by
    intro i
    fin_cases i
    · exact (effectivePhysicalVariance_measurable d M hM).neg.div_const 2
    · exact measurable_const.mul (measurable_const.sub (repairFactor_measurable.comp measurable_snd.snd))
  covariance_measurable := by
    intro i
    fin_cases i
    · exact effectivePhysicalVariance_measurable d M hM
    · exact (measurable_const.mul (effectivePhysicalVariance_measurable d M hM).sqrt).mul
        (measurable_const.mul (repairFactor_measurable.comp measurable_snd.snd)).sqrt
    · exact measurable_const.mul (repairFactor_measurable.comp measurable_snd.snd)

theorem physicalField_diag_pos (d : OriginalLSVCoefficientValues) (κ θ ξ ρ : ℝ)
    (hξ : 0<ξ) (M : ℝ×ℝ→ℝ) (hM : Measurable M) (hMp : ∀tx,0<M tx)
    (i : Fin 2) (w : ℝ×(ℝ×ℝ)) :
    0<(physicalField d κ θ ξ ρ M hM).covariance (PlanarCoefficientField.coordinateCovarianceIndex i i) w := by
  fin_cases i
  · exact effectivePhysicalVariance_pos d M hMp w
  · exact mul_pos (sq_pos_of_pos hξ) (repairFactor_pos _)

theorem physicalField_mixed (d : OriginalLSVCoefficientValues) (κ θ ξ ρ : ℝ)
    (M : ℝ×ℝ→ℝ) (hM : Measurable M) (w : ℝ×(ℝ×ℝ)) :
    let c:=physicalField d κ θ ξ ρ M hM
    c.covariance 1 w=ρ*Real.sqrt (c.covariance 0 w)*Real.sqrt (c.covariance 2 w) := by rfl

theorem physicalField_harmonic_drift (d : OriginalLSVCoefficientValues) (κ θ ξ ρ : ℝ)
    (M : ℝ×ℝ→ℝ) (hM : Measurable M) (w : ℝ×(ℝ×ℝ)) :
    let c:=physicalField d κ θ ξ ρ M hM
    c.drift 0 w= -c.covariance 0 w/2 := by rfl

theorem physicalField_actual_variance (d : OriginalLSVCoefficientValues) (M : ℝ×ℝ→ℝ)
    (t x y : ℝ) (ht : t∈Icc 0 d.T) (hy : 0<y) :
    effectivePhysicalVariance d M (t,(x,y))=d.a (t,x)*y/M (t,x) := by
  simp [effectivePhysicalVariance,safeLocalVariance,ht,repairFactor,hy]

theorem physicalField_factor_sqrt (ξ y : ℝ) (hξ : 0<ξ) (hy : 0<y) :
    Real.sqrt (ξ^2*repairFactor y)=ξ*Real.sqrt y := by
  rw [repairFactor_eq y hy,Real.sqrt_mul (sq_nonneg ξ),Real.sqrt_sq hξ.le]

-- Construct stochastic witnesses from the compact problem, on a fixed P.
-- The equations use the completed coefficients, which equal the physical
-- ones for every t on the common positive-path event.
theorem physical_sde_from_compact_problem
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    (κ θ ξ ρ : ℝ) (hξ : 0<ξ) (hρ : |ρ|<1)
    (M : ℝ×ℝ→ℝ) (hM : Measurable M) (hMp : ∀tx,0<M tx)
    (P : ProbabilityMeasure (Path d.T))
    (hD : ∀i, Integrable ((physicalField d κ θ ξ ρ M hM).drift i) (occupation d.T hT.le P))
    (hC : ∀i, Integrable ((physicalField d κ θ ξ ρ M hM).covariance i) (occupation d.T hT.le P))
    (hcompact : ∀φ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Martingale ((physicalField d κ θ ξ ρ M hM).pathGeneratorCompensated φ d.T hT.le)
        (planarNaturalPathFiltration d.T) (P:Measure (Path d.T)))
    (hY : ∀ᵐu∂(P:Measure (Path d.T)),∀t:Icc (0:ℝ) d.T,0<(u t).2) :
    let c:=physicalField d κ θ ξ ρ M hM
    let μ:Measure (Path d.T):=P
    let ℱ:=completedNatural d.T P
    ∃W B I J:Path d.T→C(Icc (0:ℝ) d.T,ℝ),
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>W u t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱ (fun t u=>B u t) ∧
      Martingale (fun t u=>W u t*B u t-d.bracketDensityPrimitive
        (d.progressiveRealExtension hT.le (fun _ _=>ρ)) t u) ℱ μ ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>W u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 0 t u))) I ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t u=>B u t)
        (d.progressiveRealExtension hT.le (fun t u=>Real.sqrt (covProcess d c 2 t u))) J ∧
      (∀ᵐu∂μ,∀t,0<(u t).2 ∧
        I u t=c.pathCompensated d.T hT.le 0 t u ∧
        J u t=c.pathCompensated d.T hT.le 1 t u) := by
  let c:=physicalField d κ θ ξ ρ M hM
  obtain ⟨V⟩:=canonical_covariance_certificate d hT c P hD hC hcompact
  obtain ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,hIJ⟩:=canonical_brownian_reconstruction d hT c P hC
    (physicalField_diag_pos d κ θ ξ ρ hξ M hM hMp) V ρ hρ.le
    (physicalField_mixed d κ θ ξ ρ M hM)
  refine ⟨W,B,I,J,hW,hB,hcorr,hI,hJ,?_⟩
  filter_upwards [hIJ,hY] with u hu hy
  exact fun t=>⟨hy t,(hu t).1,(hu t).2⟩

end
end LSV.HestonPreparation
