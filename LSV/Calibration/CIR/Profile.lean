/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Endpoints

/-!
# Weighted vertical score and the first identities in Lemma 1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

/-- An absolutely continuous representative of the square root of the
relative density on each compact subinterval. No value at zero is used. -/
structure Profile (ν : ℝ) where
  positive : 0 < ν
  f : ℝ → ℝ
  d : ℝ → ℝ
  mf : Measurable f
  md : Measurable d
  nonnegative : ∀ y > 0, 0 ≤ f y
  ac : ∀ a > 0, ∀ b > 0, AbsolutelyContinuousOnInterval f a b
  derivative : ∀ᵐ y ∂ray, HasDerivAt f (d y) y
  density : Integrable (fun y => y^(ν-1)*f y^2) ray
  mass : (∫ y, y^(ν-1)*f y^2 ∂ray) = 1
  moment : Integrable (fun y => y^ν*f y^2) ray
  energy : Integrable (fun y => 4*y^ν*d y^2) ray

namespace Profile
variable {ν : ℝ} (P : Profile ν)

def u (y : ℝ) := y^(ν-1)*P.f y^2
def g (y : ℝ) := 2*P.d y/P.f y
def flux (y : ℝ) := y^ν*P.f y^2
def work (y : ℝ) := y^ν*(2*P.f y*P.d y)
def cost (y : ℝ) := 4*y^ν*P.d y^2
def M := ∫ y, P.flux y ∂ray
def I := ∫ y, P.cost y ∂ray

theorem u_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ P.u y := by unfold u; positivity
theorem cost_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ P.cost y := by unfold cost; positivity

theorem flux_eq {y : ℝ} (hy : 0 < y) : P.flux y = y*P.u y := by
  unfold flux u
  rw [Real.rpow_sub_one hy.ne']
  field_simp

theorem mean_eq : P.M = ∫ y, y*P.u y ∂ray :=
  integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => P.flux_eq hy))

theorem scores :
    ∀ᵐ y ∂ray, P.work y = y*P.g y*P.u y ∧ P.cost y = y*P.g y^2*P.u y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,P.derivative] with y hy hd
  have hp : 0 < y := hy
  unfold work g u cost
  by_cases hz : P.f y = 0
  · have hm : IsLocalMin P.f y := by
      filter_upwards [lt_mem_nhds hp] with x hx
      exact hz.trans_le (P.nonnegative x hx)
    simp [hm.hasDerivAt_eq_zero hd,hz]
  rw [Real.rpow_sub_one hp.ne']
  constructor <;> field_simp
  ring

theorem energy_eq : P.I = ∫ y, y*P.g y^2*P.u y ∂ray :=
  integral_congr_ae (P.scores.mono (fun _ h => h.2))

theorem work_sq (y : ℝ) : P.work y ^ 2 = P.flux y * P.cost y := by
  unfold work flux cost
  ring

theorem measurable_work : Measurable P.work := by
  unfold work
  have := P.mf
  have := P.md
  fun_prop

theorem cauchy :
    Integrable P.work ray ∧ (∫ y, P.work y ∂ray)^2 ≤ P.M*P.I := by
  refine integral_product_bound (f := P.flux) (g := P.cost)
    P.moment P.energy P.measurable_work.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact ⟨by rw [P.flux_eq hy]; exact mul_nonneg (le_of_lt hy) (P.u_nonneg hy),
    P.cost_nonneg hy,(P.work_sq y).le⟩

theorem power_ac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ν : ℝ) :
    AbsolutelyContinuousOnInterval (fun y => y^ν) a b := by
  have h : ContDiffOn ℝ 1 (fun y : ℝ => y^ν) (uIcc a b) := by
    intro x hx
    have hp : 0 < x := (lt_min ha hb).trans_le hx.1
    exact (contDiffAt_id.rpow_const_of_ne hp.ne').contDiffWithinAt
  exact h.absolutelyContinuousOnInterval

theorem flux_derivative :
    ∀ᵐ y ∂ray, HasDerivAt P.flux (ν*P.u y + P.work y) y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,P.derivative] with y hy hd
  have hp : 0 < y := hy
  have he := (hasDerivAt_rpow_const (x := y) (p := ν) (Or.inl hp.ne')).mul (hd.pow 2)
  convert he using 1
  · rfl
  unfold work u
  simp only [Pi.pow_apply]
  ring

theorem balance : (∫ y, P.work y ∂ray) = -ν := by
  have hh : (∫ y, ν*P.u y + P.work y ∂ray) = 0 := by
    apply integral_zero (G := fun y => ν*P.u y + P.work y) (u := P.u) P.density ((P.density.const_mul _).add P.cauchy.1)
    refine ⟨1,one_pos,fun a ha b hb hab => ?_⟩
    have hac := P.ac a ha.1 b (by linarith)
    have hep : AbsolutelyContinuousOnInterval P.flux a b := by
      unfold flux
      simpa only [pow_two] using (power_ac ha.1 (by linarith : 0 < b) ν).fun_mul
        (hac.fun_mul hac)
    rw [increment ha.1 hab.le hep P.flux_derivative,P.flux_eq ha.1,P.flux_eq (by linarith : 0 < b),
      add_comm]
    exact abs_sub _ _
  rw [integral_add (Integrable.const_mul (f := P.u) P.density _) P.cauchy.1,
    integral_const_mul,show (∫ y, P.u y ∂ray) = 1 from P.mass] at hh
  linarith

theorem score_mean : (∫ y, y*P.g y*P.u y ∂ray) = -ν :=
  (integral_congr_ae (P.scores.mono (fun _ h => h.1.symm))).trans P.balance

theorem inverse_mean_bound : ν^2 ≤ P.M*P.I := by
  simpa only [P.balance,neg_sq] using P.cauchy.2

end Profile

end
end LSV.Calibration.CIR
