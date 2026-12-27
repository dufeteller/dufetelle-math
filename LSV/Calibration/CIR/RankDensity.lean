/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LowMass
import LSV.Calibration.V5.RankDensity

/-!
# Borel joint densities and their exact price marginals at positive times
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model)

abbrev Market.model (D : Market) (P : Parameters) := (D.data P).scalarModel

def Market.date (D : Market) (s : ℝ) : D.Time :=
  if ht : s ∈ Ioc 0 D.T then ⟨s,ht⟩ else D.terminal

theorem Market.date_measurable (D : Market) : Measurable D.date :=
  (measurable_id (α := D.Time)).dite measurable_const measurableSet_Ioc

variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}
namespace Sequence
variable (F : Sequence D P μ φ)

def q : LSV.Interval.PriceDensity D.T F.Z.Q :=
  Classical.choice (LSV.Interval.priceDensity_of_kernel
    ((D.target P).elliptic.kernel D.pos.le) ((D.target P).gaussian F.equation))

def density (n : ℕ) (z : Cylinder) :=
  if z.1.1 ∈ Ioc 0 D.T ∧ 0 < z.2 then
    F.q.q z.1 * ((F.A n).slice (F.input n (D.date z.1.1) z.1.2)).u z.2 else 0

theorem measurable (n : ℕ) : Measurable (F.density n) := by
  let f (z : Cylinder) := (F.input n (D.date z.1.1) z.1.2,z.2)
  have hm : Measurable f :=
    ((F.input_continuous n).measurable.comp
      ((D.date_measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hh := (F.A n).u_measurable.comp hm
  simp only [Function.comp_def,f] at hh
  have he : MeasurableSet {z : Cylinder | z.1.1 ∈ Ioc 0 D.T ∧ 0 < z.2} :=
    ((measurable_fst.comp measurable_fst) measurableSet_Ioc).inter
      (measurable_snd (measurableSet_Ioi (a := 0)))
  exact Measurable.ite he ((F.q.measurable.comp measurable_fst).mul hh) measurable_const

theorem nonnegative (n : ℕ) (z : Cylinder) : 0 ≤ F.density n z := by
  unfold density
  split
  next h => exact mul_nonneg (F.q.positive _ h.1 _).le (Slice.u_pos _ h.2).le
  exact le_rfl

theorem density_eq (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    F.density n ((t,x),y) =
      F.q.q (t,x)*((F.A n).slice (F.input n ⟨t,ht⟩ x)).u y := by
  simp only [density,Market.date,ht,dite_true,hy,and_self,ite_true]

theorem marginal (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 D.T) (x : ℝ) :
    Integrable (fun y => F.density n ((t,x),y)) ray ∧
    (∫ y, F.density n ((t,x),y) ∂ray) = F.q.q (t,x) := by
  let S := (F.A n).slice (F.input n ⟨t,ht⟩ x)
  have he : (fun y => F.density n ((t,x),y)) =ᵐ[ray] fun y => F.q.q (t,x)*S.u y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => F.density_eq n ht x hy
  refine ⟨(S.integrable.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,S.probability,mul_one]

end Sequence

end
end LSV.Calibration.CIR
