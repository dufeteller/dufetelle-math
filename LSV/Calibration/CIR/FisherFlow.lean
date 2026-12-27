/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherAlgebra

/-!
# Regularized Fisher information for spatially smoothed scalar equations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

variable {p X XX V Y : Field}


def times (T : ℝ) := volume.restrict (Ioc 0 T)
def plane (T : ℝ) := (times T).prod (volume : Measure ℝ)

instance finite_times (T : ℝ) : IsFiniteMeasure (times T) := by unfold times; infer_instance

def Timed (T : ℝ) (p V : Field) :=
  ∀ x : ℝ, AbsolutelyContinuousOnInterval (fun t => p (t,x)) 0 T ∧
    ∀ᵐ t ∂times T, HasDerivAt (fun s => p (s,x)) (V (t,x)) t

structure Regular (T : ℝ) (p X XX V Y : Field) : Prop where
  horizon : 0 < T
  positive : ∀ z, 0 ≤ p z
  density : Bdd p
  gradient : Bdd X
  hessian : Bdd XX
  first : Integrable X (plane T)
  velocity : Integrable V (plane T)
  cross : Integrable Y (plane T)
  dx : ∀ t x, HasDerivAt (fun u => p (t,u)) (X (t,x)) x
  dxx : ∀ t x, HasDerivAt (fun u => X (t,u)) (XX (t,x)) x
  dy : ∀ᵐ t ∂times T, ∀ x, HasDerivAt (fun u => V (t,u)) (Y (t,x)) x
  dt : Timed T p V
  dtx : Timed T X Y

def quotient (p X : Field) (ε : ℝ) (z : ℝ × ℝ) := X z/(p z+ε)
def correction (p X XX : Field) (ε : ℝ) (z : ℝ × ℝ) :=
  quotient p XX ε z - quotient p X ε z^2

theorem bounded_quotient (hm : Bdd p) (hn : ∀ z, 0 ≤ p z) (hg : Bdd X) (he : 0 < ε) :
    Bdd (quotient p X ε) := by
  obtain ⟨M,hM,hx⟩ := hg.bound
  refine ⟨hg.meas.div (hm.meas.add_const _),M/ε,by positivity,fun z => ?_⟩
  rw [quotient,abs_div,abs_of_pos (add_pos_of_nonneg_of_pos (hn z) he)]
  exact div_le_div₀ hM (hx z) he (le_add_of_nonneg_left (hn z))

theorem bounded_product {g f : Field} (hg : Bdd g) (hf : Integrable f (plane T)) :
    Integrable (fun z => g z*f z) (plane T) := by
  obtain ⟨M,_,hh⟩ := hg.bound
  exact hf.bdd_mul hg.meas.aestronglyMeasurable (ae_of_all _ hh)

theorem time_product {f : Field} (hf : Integrable f (plane T)) (n : ℕ) :
    Integrable (fun z => z.1^n*f z) (plane T) := by
  refine hf.bdd_mul (measurable_fst.pow_const n).aestronglyMeasurable (c := T^n) ?_
  have h : ∀ᵐ t ∂times T, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg hz.1.le _)]
  exact pow_le_pow_left₀ hz.1.le hz.2 n

namespace Regular
variable (h : Regular T p X XX V Y) (he : 0 < ε)
include h he

theorem coeff : Bdd (quotient p X ε) :=
  bounded_quotient h.density h.positive h.gradient he

theorem shift : Bdd (correction p X XX ε) :=
  (bounded_quotient h.density h.positive h.hessian he).sub (h.coeff he).sq

theorem derivative (t x : ℝ) :
    HasDerivAt (fun y => quotient p X ε (t,y)) (correction p X XX ε (t,x)) x := by
  have hp := add_pos_of_nonneg_of_pos (h.positive (t,x)) he
  convert (h.dxx t x).div ((h.dx t x).add_const ε) hp.ne' using 1
  · rfl
  unfold correction quotient
  field_simp

end Regular

end Fisher

end
end LSV.Calibration.CIR
