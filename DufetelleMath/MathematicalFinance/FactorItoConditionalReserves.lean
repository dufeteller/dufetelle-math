/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FrozenFactorItoFiberLaw
import DufetelleMath.MathematicalFinance.DeterministicItoGaussianReserves
import Foundations.MeasureTheory.MeasurablePrefixIntegral

/-! Reserves of actual factor-dependent Itô integrals on independent product inputs. -/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Probability

/-- Conditional Gaussian reserves of the actual factor-dependent Itô
integrals are independent of the factor and all projected paths. -/
theorem exists_factor_Ito_orthogonal_reserves
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {A Ω E K : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Countable E] [Fintype K]
    (ν : Measure A) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hWg : IsGaussianProcess W μ) (hWc : ∀ ω, Continuous (W · ω))
    (f : E → Icc (0 : ℝ) d.T → A → ℝ) (hfm : ∀ e, Measurable (Function.uncurry (f e)))
    (C : A → E → ℝ) (hC : ∀ a e, 0 ≤ C a e) (hB : ∀ a e t, |f e t a| ≤ C a e)
    (J : E → Icc (0 : ℝ) d.T → A × Ω → ℝ)
    (hJm : ∀ e t, Measurable (J e t)) (hJc : ∀ e, ∀ᵐ z ∂ν.prod μ, Continuous (J e · z))
    (hJ : ∀ e, d.IsFiniteEnergyItoIntegral hT.le (ν.prod μ) (revealedFactorFiltration ℱ)
      (fun t (z : A × Ω) => W t z.2) (fun s z => f e (scalarTimeClamp d.T hT.le s) z.1) (J e))
    (r : K → E) (hOrth : ∀ a j k, j ≠ k → ∀ t, f (r j) t a*f (r k) t a = 0)
    (hMass : ∀ᵐ a ∂ν, ∀ k, 0 < ∫ s in Ioc (0 : ℝ) d.T,
      (f (r k) (scalarTimeClamp d.T hT.le s) a)^2) :
    let I := Icc (0 : ℝ) d.T
    let F := fun (e : E) (s : ℝ) (a : A) => f e (scalarTimeClamp d.T hT.le s) a
    let B := fun e (t : I) a k => ∫ s in Ioc (0 : ℝ) t.val,F e s a*F (r k) s a
    let Q := fun a k => ∫ s in Ioc (0 : ℝ) d.T,(F (r k) s a)^2
    let tT : I := ⟨d.T,hT.le,le_rfl⟩
    ∃ (Z : A × Ω → K → ℝ) (R : A × Ω → E → C(I,ℝ)), Measurable Z ∧ Measurable R ∧
      (∀ z k, Z z k = J (r k) tT z/Real.sqrt (Q z.1 k)) ∧
      (ν.prod μ).map Z = Measure.pi (fun _ => gaussianReal 0 1) ∧
      IndepFun Z (fun z => (z.1,R z)) (ν.prod μ) ∧
      ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e t, J e t (a,ω) = R (a,ω) e t+
        ∑ k,B e t a k/Real.sqrt (Q a k)*Z (a,ω) k := by
  intro I F B Q tT
  obtain ⟨L,hL,hEq⟩ := d.exists_finiteEnergy_factor_Ito_frozen_gaussian_versions hT ν μ ℱ W
    hW hQ hWg hWc f hfm C hC hB J hJc hJ
  have hW₂ (t : I) : MemLp (W t) 2 μ := (hWg.hasGaussianLaw_eval t).memLp_two
  have hmF (e : E) : Measurable (fun z : A × ℝ => F e z.2 z.1) :=
    (hfm e).comp (((scalarTimeClamp d.T hT.le).measurable.comp measurable_snd).prodMk measurable_fst)
  have hmB (e : E) (t : I) (k : K) : Measurable (fun a => B e t a k) :=
    (DufetelleMath.MeasureTheory.measurable_prefix_setIntegral
      (fun z => F e z.2 z.1*F (r k) z.2 z.1) ((hmF e).mul (hmF (r k)))).comp
      (measurable_id.prodMk measurable_const)
  have hmQ (k : K) : Measurable (fun a => Q a k) :=
    (DufetelleMath.MeasureTheory.measurable_prefix_setIntegral
      (fun z => (F (r k) z.2 z.1)^2) ((hmF (r k)).pow_const 2)).comp (measurable_id.prodMk measurable_const)
  let Z := fun (z : A × Ω) (k : K) => J (r k) tT z/Real.sqrt (Q z.1 k)
  have hmZ : Measurable Z := Measurable.of_eval (fun k => (hJm (r k) tT).div
    (Real.continuous_sqrt.measurable.comp ((hmQ k).comp measurable_fst)))
  let raw := fun (z : A × Ω) (e : E) (t : I) =>
    J e t z-∑ k,B e t z.1 k/Real.sqrt (Q z.1 k)*Z z k
  obtain ⟨decode,hDecode,hDecodeExact⟩ := continuousPath_process_decoder d.T
  let R := fun z e => decode (raw z e)
  have hmR : Measurable R := by
    apply Measurable.of_eval
    intro e
    apply hDecode.comp
    apply Measurable.of_eval
    intro t
    exact (hJm e t).sub (Finset.measurable_sum _ (fun k _ =>
      (((hmB e t k).comp measurable_fst).div
        (Real.continuous_sqrt.measurable.comp ((hmQ k).comp measurable_fst))).mul
          ((measurable_pi_apply k).comp hmZ)))
  have hJcf : ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ e, Continuous (J e · (a,ω)) :=
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hJc)
  have hFiber : ∀ᵐ a ∂ν,
      (μ.map (fun ω => Z (a,ω)) = Measure.pi (fun _ => gaussianReal 0 1) ∧
        IndepFun (fun ω => Z (a,ω)) (fun ω => R (a,ω)) μ) ∧
      ∀ᵐ ω ∂μ, ∀ e t, J e t (a,ω) = R (a,ω) e t+∑ k,B e t a k/Real.sqrt (Q a k)*Z (a,ω) k := by
    filter_upwards [hEq,hJcf,hMass] with a ha hca hm
    obtain ⟨J',Z',R',hJ',_,hZ',hG,hRm',hInd',hRep⟩ :=
      exists_deterministic_Ito_orthogonal_reserves d hT μ ℱ W hW hQ hWg hWc
        (fun e t => f e t a) (fun e => (hfm e).comp (measurable_id.prodMk measurable_const))
        (C a) (hC a) (hB a) r hm (hOrth a)
    have hLc (e : E) : ∀ᵐ ω ∂μ, Continuous (L a e · ω) := by
      filter_upwards [ha,hca] with ω hω hcω
      rw [← funext (hω e)]
      exact hcω e
    have hEqual (e : E) : ∀ᵐ ω ∂μ, ∀ t, L a e t ω = J' e t ω :=
      ((hL a).2 e).2.toFiniteEnergy (((hL a).2 e).1.stronglyAdapted) |>.unique_continuous
        (hT := hT) (hJ' e).2.2 hW hQ hW₂ (hLc e) (hJ' e).2.1
    have hE : ∀ᵐ ω ∂μ, ∀ e t, J e t (a,ω) = J' e t ω := by
      filter_upwards [ha,ae_all_iff.mpr hEqual] with ω hb hc
      exact fun e t => (hb e t).trans (hc e t)
    have hZE : (fun ω => Z (a,ω)) =ᵐ[μ] Z' := by
      filter_upwards [hE] with ω hω
      funext k
      rw [hZ' ω k]
      change J (r k) tT (a,ω)/Real.sqrt (Q a k) = J' (r k) tT ω/Real.sqrt (Q a k)
      rw [hω]
    have hRaw : ∀ᵐ ω ∂μ, ∀ e, raw (a,ω) e = fun t => R' ω e t := by
      filter_upwards [hE,hZE,ae_all_iff.mpr hRep] with ω hω hZe hRe
      intro e
      funext t
      have hs (k : K) : Z (a,ω) k = Z' ω k := congrFun hZe k
      change J e t (a,ω)-(∑ k,B e t a k/Real.sqrt (Q a k)*Z (a,ω) k) = R' ω e t
      rw [hω,show J' e t ω = R' ω e t+∑ k,B e t a k/Real.sqrt (Q a k)*Z' ω k from hRe e t]
      simp only [hs,add_sub_cancel_right]
    have hRE : (fun ω => R (a,ω)) =ᵐ[μ] R' := by
      filter_upwards [hRaw] with ω hω
      funext e
      change decode (raw (a,ω) e) = R' ω e
      rw [hω,hDecodeExact]
    refine ⟨⟨(Measure.map_congr hZE).trans hG,hInd'.congr hZE.symm hRE.symm⟩,?_⟩
    filter_upwards [hE,hZE,hRE,ae_all_iff.mpr hRep] with ω hω hZe hRe hRep'
    intro e t
    rw [hω,show R (a,ω) = R' ω from hRe,show Z (a,ω) = Z' ω from hZe]
    exact hRep' e t
  have ⟨hLaw,hInd⟩ := independent_reserve_of_constant_fiber_law ν μ Z R _ hmZ hmR
    (hFiber.mono (fun _ h => h.1))
  exact ⟨Z,R,hmZ,hmR,fun _ _ => rfl,hLaw,hInd,hFiber.mono (fun _ h => h.2)⟩

end DufetelleMath.MathematicalFinance
