/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorTranslated

/-!
# Identification of the rate with the time-weighted Kolmogorov operator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}


theorem operator (p : Point) (hp : J.good p) (z : Cell) :
    W.rate J n p z = 2*(W.probe n z).val p.2 +
      p.1*(2*FirstMoment.Joint.raw D P (W.probe n z) (p.1,p.2.1)
        (J.M (p.1,p.2.1)) p.2.2) := by
  have he := formula D P (move_reg W.f.reg (rise_smooth n) z.1)
    (move_reg W.h.reg (kernel_reg n).1 z.2) (W.move_pos n z.2)
    (Ioc_subset_Icc_self hp.1) hp.2.1 p.2.1 (J.M (p.1,p.2.1))
  rw [mul_assoc 2 (drift P _),W.replace_drift] at he
  have hr : deriv (rise n) = bump n := funext fun x => (rise_deriv n x).deriv
  unfold probe
  rw [he,move_dd W.f.reg (rise_smooth n),move_diff W.f.reg (rise_smooth n),
    move_dd W.h.reg (kernel_reg n).1,move_diff W.h.reg (kernel_reg n).1,hr]
  simp only [rate,fluxY,VX,source,low,high,tilt,base,weight,
    ξ,ξ₁,ξ₂,η,η₁,η₂,k,k₁,e,j,j₁,j₂,Dynamics.a,Dynamics.b,test,tensor,move,Function.comp_apply]
  ring

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
