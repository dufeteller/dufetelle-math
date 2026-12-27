/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Conditioning
import LSV.Direct.CurrentLimit

/-!
# Convergence of the spatial generator tested against an arbitrary ambient test
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped BoundedContinuousFunction
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def Tests.lift (f : ℝ × ℝ →ᵇ ℝ) (z : Cylinder) := f (z.1.2,z.2)

variable {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

theorem Tests.strong {m : Measure Cylinder} (h : Strong m pn p) (f : ℝ × ℝ →ᵇ ℝ) :
    Strong m (fun n z => lift f z * pn n z) (fun z => lift f z * p z) :=
  h.bounded _ (f.continuous.measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (K := ‖f‖) (ae_of_all _ fun z => f.norm_coe_le_norm (z.1.2,z.2))

def Data.current (d : Data) (p : Cylinder → ℝ) (g : smoothCompactTests) (z : Cylinder) :=
  Tests.lift (priceTest g) z * d.priceFlux p z +
  Tests.lift (boundedTest (dy g)) z * d.driftFlux p z +
  Tests.lift (factorTest g) z * d.factorFlux p z +
  Tests.lift (boundedTest (dy (dx g))) z * d.mixedFlux p z

theorem DensityLimit.current (h : DensityLimit P pn p) (B : Bounds P D) (H : Target d)
    (g : smoothCompactTests) :
    Strong d.scalarModel.cylinder (fun n => d.current (pn n) g) (d.current p g) := by
  obtain ⟨ha,hb,he,hm⟩ := h.generator_fluxes B H
  exact (((Tests.strong ha (priceTest g)).plus (Tests.strong hb (boundedTest (dy g)))).plus
    (Tests.strong he (factorTest g))).plus (Tests.strong hm (boundedTest (dy (dx g))))

def Data.operator (d : Data) (a : ℝ) (g : smoothCompactTests) (w : Point) :=
  a/2 * (dx (dx g) w.2 - dx g w.2) + d.b w * dy g w.2 +
    d.eta w^2/2 * dy (dy g) w.2 + d.rho w * d.eta w * √a * dy (dx g) w.2

theorem Data.current_eq (d : Data) {z : Cylinder} (p : Cylinder → ℝ) (g : smoothCompactTests)
    (a : ℝ) (ha : d.priceFlux p z = a * p z)
    (hm : d.mixedFlux p z = d.rho (point z) * d.eta (point z) * √a * p z) :
    d.current p g z = p z * d.operator a g (point z) := by
  rw [current,ha,hm,driftFlux,factorFlux]
  change 2⁻¹ * (dx (dx g) (point z).2 - dx g (point z).2) * (a*p z) +
    dy g (point z).2 * (d.b (point z) * p z) +
    2⁻¹ * dy (dy g) (point z).2 * (d.eta (point z)^2 * p z) +
    dy (dx g) (point z).2 * _ = _
  unfold operator
  ring

theorem DensityLimit.current_eq (h : DensityLimit P pn p) (B : Bounds P D)
    (H : Target d) (hp : Measurable p) (g : smoothCompactTests) :
    d.current p g =ᵐ[d.scalarModel.cylinder] fun z => p z * d.operator (d.effective p z) g
      (point z) := by
  obtain ⟨ha,hm⟩ := h.effective_fluxes B H hp
  filter_upwards [ha,hm] with z hz hz'
  exact d.current_eq p g _ hz hz'

end
end LSV.Calibration.V5
