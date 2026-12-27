/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorFactors

/-!
# Domination of the source, flux, derivative and density fields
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


theorem dU : Dom J.m (W.U n) := (((W.dbase J).mul (de n)).mul (dj n P)).relax
theorem dUY : Dom J.m (W.UY n) := (((W.dbase J).mul (de n)).mul (dj₁ n P)).neg.relax
theorem dA : Dom J.m (W.A n) := (((W.dbase J).mul (dk n)).mul (dj n P)).relax
theorem dV : Dom J.m (W.V J n) := (((J.vol.mul W.dw).mul (dk n)).mul (dj n P)).relax
theorem dVX : Dom J.m (W.VX J n) := (((J.vol.mul W.dw).mul (dk₁ n)).mul (dj n P)).neg.relax
theorem dG : Dom J.m (W.G J n) := (((J.mixed.mul W.dw).mul (dk n)).mul (dj n P)).relax
theorem dres : Dom J.m (W.residual J n) := (((W.dtilt J).mul (de n)).mul (dj n P)).relax
theorem dflux : Dom J.m (W.flux J n) :=
  (W.dUY J n).sub (((W.dG J n).add (W.dres J n)).left (Dom.const 2))
theorem dfluxY : Dom J.m (W.fluxY J n) :=
  ((((W.dbase J).mul (de n)).mul (dj₂ n P)).add
    (((((J.mixed.mul W.dw).mul (dk n)).add ((W.dtilt J).mul (de n))).mul
      (dj₁ n P)).left (Dom.const 2))).relax

theorem dsource : Dom J.m (W.source J n) :=
  (((W.dlow J).mul (de n)).add ((W.dhigh J).relax.mul (dk n))).mul (dj n P)

theorem drate : Dom J.m (W.rate J n) :=
  ((W.dfluxY J n).add (W.dsource J n)).sub (W.dVX J n)

theorem dextra (P : Parameters) (C : ℝ) : Dom J.m (extra J n P C) :=
  (((Dom.scalar J.meas_r (m := J.r) fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (J.rp p)]).left (Dom.const C)).mul (dj n P)).relax

theorem dmass : Dom J.m (fun p _ => W.mass J p) := by
  refine Dom.relax (J := J) (Dom.scalar (((measurable_fst.mul
    (W.weight_cont.measurable.comp measurable_snd))).mul J.ma.sqrt) ?_)
  intro p
  have he : |√(J.a p)| ≤ 1+|J.a p| := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    rcases le_total (J.a p) 0 with hn | hp
    · rw [Real.sqrt_eq_zero_of_nonpos hn]; positivity
    rw [abs_of_nonneg hp]
    nlinarith [sq_sqrt hp,sq_nonneg (√(J.a p)-1)]
  have hw := W.weight_range p.2
  simp only [mass,base,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw.1,Dynamics.r]
  have hl := mul_le_mul (mul_le_of_le_one_right (abs_nonneg p.1) hw.2) he
    (abs_nonneg _) (abs_nonneg _)
  linarith only [hl,mul_nonneg (abs_nonneg p.1) (abs_nonneg (J.b p))]

theorem ddensity : Dom J.m (W.density J n) :=
  (W.dmass J).mul ((dk n).mul (dj n P))

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
