import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace
import DufetelleMath.MathematicalFinance.FactorVarianceGammaTimeProfiles
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! The exact physical price representative of the variance-marked trace. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)

local notation "γ" => gammaMeasure ν rate
local notation "ω" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "B" => (Lp ℝ ⊤ γ : Type)
local notation "A" => (Lp ℝ 2 γ : Type)
local notation "X" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "H" => (Lp ℝ 2 ω : Type)
local notation "Θ" => Icc (0 : ℝ) T

/-- At each time the perturbation moment is the original-gamma integral
of the physical state multiplied by the normalized relative variance change. -/
theorem cirVariancePerturbationMomentTrace_ae
    (e : C(Θ,B)) (u : C(Θ,X)) (t : Θ) :
    cirVariableGammaMomentTrace hν hr (j : ℝ) heavy
      (cirVariancePerturbationMomentValueTime hν hr e) u t =ᵐ[volume]
        fun x => ∫ y, ((rate*y/ν)*e t y)*u t (x,y) ∂γ := by
  let a := cirVariancePerturbationMomentValueTime hν hr e
  let P := cirPivotFactorPairing hν hr (j : ℝ) heavy (Lp.memLp (a t))
  have he : cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a u t = P (u t) :=
    congrArg (fun L : X →L[ℝ] H => L (u t)) (cirVariableGammaPivotPairing_apply hν hr (j : ℝ) heavy (a t))
  have hTrace : cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a u t =ᵐ[volume] P (u t) :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : H => z x) he
  have hWeight : volume ≪ ω := by
    have hc : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
    exact withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hMoment : P (u t) =ᵐ[volume] fun x => ∫ y, a t y*u t (x,y) ∂γ :=
    hWeight.ae_eq (cirPivotFactorPairing_ae hν hr heavy j (Lp.memLp (a t)) (u t))
  have hProfile : ∀ᵐ y ∂γ, a t y = (rate*y/ν)*e t y :=
    (cirVariancePerturbationMomentProfiles_ae hν hr (e t)).mono fun _ hy => hy.1
  have hInt : (fun x => ∫ y, a t y*u t (x,y) ∂γ) =ᵐ[volume]
      fun x => ∫ y, ((rate*y/ν)*e t y)*u t (x,y) ∂γ :=
    ae_of_all (volume : Measure ℝ) fun x => integral_congr_ae (hProfile.mono fun y hy => congrArg (·*u t (x,y)) hy)
  exact hTrace.trans (hMoment.trans hInt)

end DufetelleMath.MathematicalFinance
