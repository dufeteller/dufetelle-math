import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding
import DufetelleMath.MathematicalFinance.CIRConstantMeanProjector

/-! The additional vertical current does not act on factor-constant light tests. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- The light-weight vertical form pairs to zero with every test of zero vertical energy. -/
theorem cirPerturbedVerticalEnergyForm_light_zero_of_test (b : B × B × B) (u v : V)
    (hV : cirClosedEnergyGraph_component ν rate μ 2 v = 0) :
    cirPerturbedVerticalEnergyForm hν hr j false b 0 u v = 0 := by
  let F := cirPerturbedVerticalFluxHardy_bilinear hν hr j false b
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let T := cirFluxTestScoreCoefficientMap hν hr j false true
  have he : (Y+T 0) v = 0 := by
    rw [map_zero,add_zero]
    exact hV
  change ⟪F u,(Y+T 0) v⟫_ℝ + ⟪(0 : H),0⟫_ℝ = 0
  simp only [he,inner_zero_right,add_zero]

/-- In particular, adding the bounded vertical diffusion and drift corrections
preserves the marginal equation under the closed constant-factor tests. -/
theorem cirPerturbedVerticalEnergyForm_light_constantTest_zero (b : B × B × B) (u v : V) :
    cirPerturbedVerticalEnergyForm hν hr j false b 0 u (cirClosedConstantMeanLift hν hr j false v) = 0 := by
  apply cirPerturbedVerticalEnergyForm_light_zero_of_test hν hr j b u
  let w := cirClosedConstantMeanLift hν hr j false v
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 2
  apply Lp.ext
  filter_upwards [P.coeFn_compLpL w.val, cirClosedConstantMeanLift_ae hν hr j false v,
    Lp.coeFn_zero ℝ 2 μ] with z hP hW h0
  change (P.compLpL 2 μ w.val) z = _
  rw [hP,hW,h0]
  rfl

end DufetelleMath.MathematicalFinance
