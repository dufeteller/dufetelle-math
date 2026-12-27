/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualBalance

/-!
# Cost of differentiating the spatial cut-off and of freezing the coefficient
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}

variable {V : Flow} {q : ℝ}

def loss (M : ℝ) := 10 + 10*|M|

theorem loss_pos (M : ℝ) : 0 < loss M := by unfold loss; positivity

theorem residual {T w d A a b : ℝ} (hT : |T| ≤ 1) (hw : |w| ≤ 1) (hd : |d| ≤ 1)
    (hA : |A| ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ 1) (hl : |A-a| ≤ L)
    (u g f H G P : ℝ) :
    (A-a)*(T*w*g)*G + T*w*f*G + T*d*f*H - T*d*u*P -
    T*d*a*u*G + 2*T*A*u*H - T*d*b*u*H - T*d*A*u*G - w*u*H ≤
      loss M*(|u|+|f|)*(|H|+|G|+|P|) + L*|T*w*g| *|G| := by
  have hm := (abs_nonneg _).trans hA
  have hz : |(A-a)*(T*w*g)*G| ≤ L*|T*w*g| *|G| := by
    rw [abs_mul,abs_mul (A-a)]; gcongr
  have hu : |T*w*f*G| ≤ 1*1*|f| *|G| := by simp only [abs_mul]; gcongr
  have hv : |T*d*f*H| ≤ 1*1*|f| *|H| := by simp only [abs_mul]; gcongr
  have hp : |T*d*u*P| ≤ 1*1*|u| *|P| := by simp only [abs_mul]; gcongr
  have hx : |T*d*a*u*G| ≤ 1*1*M*|u| *|G| := by simp only [abs_mul]; gcongr
  have hy : |2*T*A*u*H| ≤ 2*1*M*|u| *|H| := by simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr
  have hi : |T*d*b*u*H| ≤ 1*1*1*|u| *|H| := by simp only [abs_mul]; gcongr
  have hj : |T*d*A*u*G| ≤ 1*1*M*|u| *|G| := by simp only [abs_mul]; gcongr
  have hk : |w*u*H| ≤ 1*|u| *|H| := by simp only [abs_mul]; gcongr
  rw [loss,abs_of_nonneg hm]
  linarith only [(le_abs_self _).trans hz,(le_abs_self _).trans hu,(le_abs_self _).trans hv,
    (neg_le_abs _).trans hp,(neg_le_abs _).trans hx,(le_abs_self _).trans hy,
    (neg_le_abs _).trans hi,(neg_le_abs _).trans hj,(neg_le_abs _).trans hk,
    show 0 ≤ (8+8*M)*|u| *|H| by positivity,
    show 0 ≤ (10+8*M)*|u| *|G| by positivity,
    show 0 ≤ (9+10*M)*(|u| *|P|+|f| *|H|+|f| *|G|) by positivity,
    show 0 ≤ (10+10*M)*|f| *|P| by positivity]

def bound (M L : ℝ) (U V : Flow) (A F : Field) : Field := fun z =>
  loss M*rev (data U A) z*(|V.u z|+|V.g z|+|F z|) + L*|slope U z| *|V.g z|

theorem absolute (hf : Bdd f) : Bdd (fun z => |f z|) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨continuous_abs.measurable.comp hf.meas,C,hC,fun z => by simpa using h z⟩

theorem bound_bdd (M L : ℝ) (U V : Flow) (ha : Bdd A) (hf : Bdd F) :
    Bdd (bound M L U V A F) :=
  bounded_add (((Bdd.const _).mul (rev_bdd (data_bdd U ha))).mul
    (bounded_add (bounded_add (absolute V.bu) (absolute V.bg)) (absolute hf)))
    (((Bdd.const _).mul (absolute (slope_bdd U))).mul (absolute V.bg))

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
