import DufetelleMath.MathematicalFinance.CIRVariableGammaMomentTrace
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! The continuous variable-profile moment commutes with the physical change of center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "γ" => gammaMeasure ν rate
local notation "Θ" => Icc (0 : ℝ) T
local notation "X[" j "]" => (Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) heavy) : Type)
local notation "H[" j "]" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))) : Type)
local notation "A" => (Lp ℝ 2 γ : Type)

/-- The chosen continuous gamma profile can vary in time and the moment
still represents a common price field at every localization center. -/
theorem cirVariableGammaMomentTrace_changeCenter_of_eq_ae (j k : ℤ)
    (a : C(Θ,A)) (u : C(Θ,X[j])) (v : C(Θ,X[k])) (t : Θ)
    (he : cirEnergyPivot_changeCenter ν₀ hr heavy j k (u t) = v t) :
    cirVariableGammaMomentTrace hν hr (k : ℝ) heavy a v t =ᵐ[volume]
      cirVariableGammaMomentTrace hν hr (j : ℝ) heavy a u t := by
  let Q (n : ℤ) := cirPivotFactorPairing hν hr (n : ℝ) heavy (Lp.memLp (a t))
  have hPair (n : ℤ) (w : C(Θ,X[n])) :
      cirVariableGammaMomentTrace hν hr (n : ℝ) heavy a w t = Q n (w t) :=
    congrArg (fun L : X[n] →L[ℝ] H[n] => L (w t))
      (cirVariableGammaPivotPairing_apply hν hr (n : ℝ) heavy (a t))
  have hPairAE (n : ℤ) (w : C(Θ,X[n])) :
      cirVariableGammaMomentTrace hν hr (n : ℝ) heavy a w t =ᵐ[volume] Q n (w t) :=
    ae_of_all (volume : Measure ℝ) fun x => congrArg (fun z : H[n] => z x) (hPair n w)
  have hc : Q k (v t) =ᵐ[volume] Q j (u t) :=
    cirPivotFactorPairing_changeCenter_of_eq_ae hν hr heavy j k (Lp.memLp (a t)) (u t) (v t) he
  exact (hPairAE k v).trans (hc.trans (hPairAE j u).symm)

end DufetelleMath.MathematicalFinance
