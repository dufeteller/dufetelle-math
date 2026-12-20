import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalFluxHardy
import DufetelleMath.MathematicalFinance.PerturbedCIRBoundary
import DufetelleMath.MathematicalFinance.CIRClosedVerticalGenerator

/-! The Hardy current is the original perturbed vertical flux on interior tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "π" => gammaPDFReal ν rate

/-- On the smooth core the closed current coincides with the derivative of
the original gamma-weighted diffusion and drift perturbations, divided
by the gamma density and the square root of the factor. -/
theorem cirPerturbedVerticalFluxHardy_core_ae (q d e : B) (a b : ℝ × ℝ → ℝ)
    (hq : q =ᵐ[μ] a) (he : e =ᵐ[μ] b)
    (hd : d =ᵐ[μ] fun z => z.2*deriv (fun y => a (z.1,y)) z.2/2)
    (ha : ∀ z : ℝ × ℝ, 0 < z.2 → DifferentiableAt ℝ (fun y => a (z.1,y)) z.2)
    (u : cirInteriorTests) :
    let U := cirInteriorTestOnGraph ν rate μ u
    cirPerturbedVerticalFluxHardy hν hr j heavy q d e U =ᵐ[μ] fun z =>
      ((deriv (fun y => y*π y*a (z.1,y)*u.val (z.1,y)) z.2/2 -
        (1+z.2)*b z*π z.2*u.val z)/π z.2)/Real.sqrt z.2 := by
  intro U
  have hS := cirClosedEnergyGraph_component_on_test ν rate μ 0 u
  have hY := cirClosedEnergyGraph_component_on_test ν rate μ 2 u
  filter_upwards [cirPerturbedVerticalFluxHardy_ae hν hr j heavy q d e U,hq,hd,he,hS,hY,
    cirEnergyMeasure_ae_factor_pos (rate := rate) hν j heavy] with z hFlux hQ hD hE hValue hVert hz
  let f (y : ℝ) := u.val (z.1,y)
  let A (y : ℝ) := a (z.1,y)
  have hF := (u.prop.1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have hF' : HasDerivAt f (fderiv ℝ u.val z (0,1)) z.2 := hF
  have hπ := gammaPDFReal_pos (lt_trans zero_lt_one hν) hr hz
  have hAlg := perturbedCIR_normalizedFactorFlux π A f ν rate z.2 (b z) hz hπ
    (hasDerivAt_gammaPDFReal_interior ν rate z.2 hz) (ha z hz) hF'.differentiableAt
  have hValue' : cirClosedEnergyGraph_component ν rate μ 0 U z = u.val z := hValue
  have hVert' : cirClosedEnergyGraph_component ν rate μ 2 U z =
      Real.sqrt z.2 * deriv f z.2 :=
    hVert.trans (congrArg (Real.sqrt z.2 * ·) hF'.deriv.symm)
  rw [hFlux,hQ,hD,hE,hValue',hVert']
  change a z/2*(Real.sqrt z.2*deriv f z.2)+
    (((ν-rate*z.2)*a z/2+z.2*deriv A z.2/2-(1+z.2)*b z)/Real.sqrt z.2)*f z.2 =
      ((deriv (fun y => y*π y*A y*f y) z.2/2-(1+z.2)*b z*π z.2*f z.2)/π z.2)/Real.sqrt z.2
  rw [hAlg]
  have hSqrt : (Real.sqrt z.2)^2 = z.2 := Real.sq_sqrt hz.le
  have hNe := (Real.sqrt_pos.mpr hz).ne'
  field_simp [hNe]
  ring_nf
  rw [hSqrt]
  ring

end DufetelleMath.MathematicalFinance
