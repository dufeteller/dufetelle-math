import DufetelleMath.MathematicalFinance.DeterministicItoGaussianProcess
import Foundations.Probability.GaussianTerminalProjection
import DufetelleMath.MathematicalFinance.MarkedItoChronologicalCovariance
import LSV.ContinuousPathLaw

/-! Independent Gaussian reserves for deterministic Itô paths. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- A deterministic-integrand Itô family has a standard terminal reserve
independent of all projected paths. Its projection coefficients are the
ordinary integrals of the products of the corresponding integrands. -/
theorem exists_deterministic_Ito_terminal_reserve
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (f : E → Icc (0 : ℝ) d.T → ℝ) (hf : ∀ e, Measurable (f e))
    (C : E → ℝ) (hC : ∀ e, 0 ≤ C e) (hBound : ∀ e t, |f e t| ≤ C e) (r : E)
    (hA : 0 < ∫ s in Ioc (0 : ℝ) d.T, (f r (scalarTimeClamp d.T hT.le s))^2) :
    let I := Icc (0 : ℝ) d.T
    let F := fun (e : E) s => f e (scalarTimeClamp d.T hT.le s)
    let B := fun (e : E) (t : I) => ∫ s in Ioc (0 : ℝ) t.val,F e s*F r s
    let A := ∫ s in Ioc (0 : ℝ) d.T,(F r s)^2
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    ∃ (J : E → I → Ω → ℝ) (Z : Ω → ℝ) (R : Ω → E → C(I,ℝ)),
      (∀ e, Martingale (J e) ℱ μ ∧ (∀ᵐ ω ∂μ, Continuous (J e · ω)) ∧
        d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s _ => F e s) (J e)) ∧
      IsGaussianProcess (fun i : E × I => J i.1 i.2) μ ∧
      (∀ ω, Z ω = J r tT ω/Real.sqrt A) ∧
      μ.map Z = gaussianReal 0 1 ∧ Measurable R ∧ IndepFun Z R μ ∧
      ∀ e, ∀ᵐ ω ∂μ, ∀ t, J e t ω = R ω e t+B e t/Real.sqrt A*Z ω := by
  intro I F B A tT
  obtain ⟨J,hJ,hG⟩ := d.exists_deterministic_Ito_gaussian_continuous_process hT μ ℱ W
    hW hQ hWg hWc f hf C hC hBound
  have hJI (e : E) := (hJ e).2.2.toFiniteEnergy (hJ e).1.stronglyAdapted
  let X := fun i : E × I => J i.1 i.2
  let v : E × I := (r,tT)
  let z : I := ⟨0,le_rfl,hT.le⟩
  have hW₂ (t : I) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hJM (e : E) (t : I) : Measurable (J e t) :=
    (((hJ e).1.stronglyMeasurable t).mono (ℱ.le t)).measurable
  have hMean (e : E) (t : I) : ∫ ω,J e t ω ∂μ = 0 := by
    have hZero : J e z =ᵐ[μ] 0 :=
      finiteEnergyIto_initial_zero (hT := hT) (hJI e) hW hQ hW₂
    have hz : z ≤ t := t.2.1
    have hEq := (hJ e).1.setIntegral_eq hz (s := univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at hEq
    rw [← hEq,integral_congr_ae hZero]
    simp
  have hCov (e : E) (t : I) : cov[J e t,J r tT;μ] = B e t := by
    rw [covariance_eq_sub ((hJI e).integral_memLp t) ((hJI r).integral_memLp tT),
      hMean e t,zero_mul,sub_zero]
    have hPair := integral_martingale_mul_measurable_at (hJ r).1
      (show t ≤ tT from t.2.2) ((hJ e).1.stronglyMeasurable t)
      ((hJI e).integral_memLp t) ((hJI r).integral_memLp tT)
    simp_rw [mul_comm (J r _ _) (J e _ _)] at hPair
    change (∫ ω,J e t ω*J r tT ω ∂μ) = B e t
    rw [hPair,(hJI e).covariance_identity (hT := hT) (hJI r) hW hQ hW₂ t]
    rw [integral_const,probReal_univ,one_smul]
  have hVar : Var[X v;μ] = A := by
    rw [← covariance_self (hJM r tT).aemeasurable]
    rw [hCov]
    simp only [B,A,tT,pow_two]
  have hP := gaussian_terminal_projection_independent μ X hG
    (fun i => hJM i.1 i.2) v (hMean r tT) (hVar.symm ▸ hA)
  dsimp only at hP
  rw [hVar] at hP
  obtain ⟨hLaw,hInd,hRep⟩ := hP
  let Z := fun ω => J r tT ω/Real.sqrt A
  let p (ω : Ω) (i : E × I) := X i ω-(cov[X i,X v;μ]/A)*X v ω
  have hmP : Measurable p := Measurable.of_eval (fun i => (hJM i.1 i.2).sub
    (measurable_const.mul (hJM r tT)))
  obtain ⟨decode,hDecode,hDecodeExact⟩ := continuousPath_process_decoder d.T
  let D (u : E × I → ℝ) (e : E) : C(I,ℝ) := decode (fun t => u (e,t))
  have hmD : Measurable D :=
    Measurable.of_eval (fun e => hDecode.comp (Measurable.of_eval (fun t => measurable_pi_apply (e,t))))
  refine ⟨J,Z,D ∘ p,fun e => ⟨(hJ e).1,(hJ e).2.1,hJI e⟩,hG,fun _ => rfl,hLaw,
    hmD.comp hmP,hInd.comp measurable_id hmD,?_⟩
  intro e
  have hProd : IntegrableOn (fun s => F e s*F r s) (Icc (0 : ℝ) d.T) volume := by
    refine (integrable_const (C e*C r)).mono' ?_ (ae_of_all _ (fun s => ?_))
    · exact (((hf e).comp (scalarTimeClamp d.T hT.le).measurable).mul
        ((hf r).comp (scalarTimeClamp d.T hT.le).measurable)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hBound e _) (hBound r _) (norm_nonneg _) (hC e)
  have hBc : Continuous (B e) :=
    continuousOn_iff_continuous_domRestrict.mp (intervalIntegral.continuousOn_primitive hProd)
  filter_upwards [(hJ e).2.1] with ω hω
  have hp : Continuous (fun t => p ω (e,t)) := by
    have he : (fun t => p ω (e,t)) = fun t => J e t ω-B e t/A*J r tT ω := by
      funext t
      change J e t ω-(cov[J e t,J r tT;μ]/A)*J r tT ω = _
      rw [hCov]
    rw [he]
    exact hω.sub ((hBc.div_const _).mul continuous_const)
  have hDp : D (p ω) e = ⟨fun t => p ω (e,t),hp⟩ := hDecodeExact ⟨_,hp⟩
  intro t
  change J e t ω = D (p ω) e t+B e t/Real.sqrt A*Z ω
  rw [hDp]
  change X (e,t) ω = p ω (e,t)+B e t/Real.sqrt A*Z ω
  rw [← hCov e t]
  exact hRep ω (e,t)

end DufetelleMath.MathematicalFinance
