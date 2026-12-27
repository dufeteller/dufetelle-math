/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedBounds

/-!
# Measurability of spatial values and slopes when the direction varies
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}


open V5.Parabolic (Field)
namespace Test

def Diagonal (f : ℝ × ℝ → Test) :=
  Measurable (fun z => (f z).value z) ∧ Measurable (fun z => (f z).dx z)

variable {f g : ℝ × ℝ → Test}

theorem fixed (u : Test) : Diagonal (fun _ => u) := ⟨u.measurable,u.slope⟩

theorem frozen {u : Field} (h : Measurable u) : Diagonal (fun z => constant (u z)) :=
  ⟨h,measurable_const⟩

theorem Diagonal.sub (hf : Diagonal f) (hg : Diagonal g) :
    Diagonal (fun z => (f z).sub (g z)) := ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem Diagonal.plus (hf : Diagonal f) (hg : Diagonal g) :
    Diagonal (fun z => (f z).plus (g z)) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem Diagonal.mul (hf : Diagonal f) (hg : Diagonal g) :
    Diagonal (fun z => (f z).mul (g z)) :=
  ⟨hf.1.mul hg.1,(hf.2.mul hg.1).add (hf.1.mul hg.2)⟩

end Test

end Truncated
end
end LSV.Calibration.CIR
