/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerDivergence

/-!
# Pointwise entropy, moment and root-energy bounds with intrinsic derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B : ℝ}

variable {m : ℝ}


def hRoot (U : Pt → ℝ → ℝ) (z : Pt) (y : ℝ) := √(y*U z y/mean U z)
def vRoot (ν : ℝ) (U : Pt → ℝ → ℝ) (z : Pt) (y : ℝ) := √(Layer.relative ν (U z) y)

def rootCost (ν : ℝ) (U : Pt → ℝ → ℝ) (z : Pt) (y : ℝ) :=
  4*(deriv (fun x => hRoot U (z.1,x) y) z.2)^2 + 4*y^ν*(deriv (vRoot ν U z) y)^2

/-- All estimates are uniform at the level of a single conditional probability. -/
structure Controlled (ν B : ℝ) (U : Pt → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry U)
  pos : ∀ z y, 0 < y → 0 < U z y
  prob : ∀ z, Integrable (U z) ray ∧ (∫ y, U z y ∂ray) = 1
  moments : ∀ p : ℝ, 0 ≤ p → ∀ z, Integrable (fun y => U z y*y^p) ray ∧
    (∫ y, U z y*y^p ∂ray) ≤ 4*(Gamma (ν+p)/Gamma ν)
  range : ∀ z, mean U z ∈ Icc (ν/2) (2*ν)
  entropy : ∀ z, Integrable (Layer.entropy ν (U z)) ray ∧
    (∫ y, Layer.entropy ν (U z) y ∂ray) ≤ 2*ν+(2+|log (Gamma ν)|)
  dx : ∀ (z : Pt) y, 0 < y → DifferentiableAt ℝ (fun x => hRoot U (z.1,x) y) z.2
  dy : ∀ z y, 0 < y → DifferentiableAt ℝ (vRoot ν U z) y
  energy : ∀ z, Integrable (rootCost ν U z) ray ∧ (∫ y, rootCost ν U z y ∂ray) ≤ B

namespace Frequency
variable (F : Frequency)

theorem controlled (hν : ν ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hr : Fine r) : Controlled ν (Layer.budget ν (K+1)) (F.sectionLaw ν r) := by
  have hd := F.width_small hr
  let A := fun z => Layer.size ν (F.width r) * grad (F.probe r) z
  let D := F.signal ν r
  let U := F.sectionLaw ν r
  have hh (z : Pt) (y : ℝ) (hy : 0 < y) : HasDerivAt (fun x => hRoot U (z.1,x) y)
      (Layer.dx ν (F.width r) (D z) (A z) y) z.2 := by
    simp only [U,hRoot,F.mean_eq hν hr]
    exact Layer.dx_at hν hd (F.signal_deriv hr ν z.1 z.2) (F.signal_bound hr ν z) hy
  have hv (z : Pt) (y : ℝ) (hy : 0 < y) :
      HasDerivAt (vRoot ν U z) (Layer.dy ν (F.width r) (D z) y) y :=
    Layer.dy_at hν hd (F.signal_bound hr ν z) hy
  refine ⟨?_,fun z _ hy => (Layer.law_range hν hd (F.signal_bound hr ν z) hy).1,
    fun z => Layer.normalized hν hd _,fun p hp z => Layer.power_bound hν hd
      (F.signal_bound hr ν z) hp,?_,fun z => Layer.entropy_bound hν hd (F.signal_bound hr ν z),
    fun z y hy => (hh z y hy).differentiableAt,fun z y hy => (hv z y hy).differentiableAt,?_⟩
  · have hm := (F.probe_smooth hr.1).continuous.measurable
    unfold Function.uncurry sectionLaw Layer.law Layer.gamma Layer.ratio Layer.tilt
      Layer.mode Layer.shrink signal
    fun_prop
  · intro z
    rw [F.mean_eq hν hr]
    have he := Layer.exp_range (by rw [abs_neg]
                                   exact (F.signal_bound hr ν z).trans (Layer.size_le hν hd) :
      |-F.signal ν r z| ≤ 1/8)
    constructor <;> nlinarith [hν.1,he.1,he.2]
  intro z
  have he : rootCost ν U z =ᵐ[ray] Layer.energy ν (F.width r) (D z) (A z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [rootCost,(hh z y hy).deriv,(hv z y hy).deriv,Layer.energy]
  have hi := Layer.energy_bound hν hd (F.signal_bound hr ν z) (by positivity : 0 ≤ K+1)
    (F.signal_rate hk hK hr ν z.1 z.2)
  exact ⟨(integrable_congr he).mpr hi.1,(integral_congr_ae he).trans_le hi.2⟩

end Frequency

end Wave
end
end LSV.Calibration.CIR
