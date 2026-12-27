/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Stage
import LSV.Calibration.V5.LocalExistence
import LSV.Calibration.V5.ScalarSmoothing

/-!
# Scalar target and Borel correlation for a CIR factor
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- No spatial regularity of the correlation is used in the weak construction. -/
structure Market where
  T : ℝ
  pos : 0 < T
  a : ℝ × ℝ → ℝ
  H : V5.Elliptic a T
  ρ : ℝ × ℝ → ℝ
  measurable : Measurable ρ
  cap : ℝ
  strict : cap < 1
  bound : ∀ t ∈ Icc 0 T, ∀ x, |ρ (t,x)| ≤ cap

namespace Market
variable (D : Market) (P : Parameters)

/-- Coefficient restriction to the open half-line, used only to access
the scalar price coupling and the integration lemmas of V5. No assumption
about nonattainment of zero or about the initial factor is involved. -/
def data : V5.Data where
  T := D.T
  T_pos := D.pos
  I := Ioi 0
  isOpen := isOpen_Ioi
  interval := ordConnected_Ioi
  left := 1
  right := 2
  lt := one_lt_two
  segment := fun _ h => one_pos.trans_le h.1
  a := D.a
  b := fun w => P.drift w.2.2
  eta := fun w => P.σ * √w.2.2
  V := fun w => w.2.2
  rho := fun w => D.ρ (w.1,w.2.1)
  ma := D.H.measurable
  mb := by unfold Parameters.drift; fun_prop
  meta' := by fun_prop
  mV := by fun_prop
  mrho := D.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  eta_pos := fun _ _ _ _ hy => mul_pos P.hs (sqrt_pos_of_pos hy)
  V_pos := fun _ _ _ _ hy => hy
  correlation := fun t ht x _ _ => (D.bound t ht x).trans_lt D.strict

def target : V5.Target (D.data P) where
  amin := D.H.lo
  amax := D.H.hi
  K := D.H.K
  amin_pos := D.H.positive
  bounds := D.H.bounds
  lip := fun t ht x y => by
    simpa only [Real.dist_eq,data] using (D.H.lip t ht).dist_le_mul x y

abbrev Time := Ioc (0:ℝ) D.T
def temp (m : ℕ) (s : D.Time) : Ioi (0:ℝ) := ⟨s.val^m,pow_pos s.2.1 m⟩

theorem temp_continuous (m : ℕ) : Continuous (D.temp m) := by
  unfold temp
  fun_prop

theorem temp_bound (m : ℕ) (s : D.Time) : (D.temp m s).val ≤ D.T^m :=
  pow_le_pow_left₀ s.2.1.le s.2.2 m

theorem temp_limit {m : ℕ} (hm : 0 < m) {t : ℕ → D.Time}
    (ht : Tendsto (fun n => (t n).val) atTop (𝓝 0)) :
    Tendsto (fun n => (D.temp m (t n)).val) atTop (𝓝 0) := by
  simpa only [zero_pow hm.ne',temp] using ht.pow m

end Market
end
end LSV.Calibration.CIR
