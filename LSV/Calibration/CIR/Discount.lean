/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.IntegratedLoss
import LSV.Calibration.V5.ForcedDiscount

/-!
# A common discounted estimate on positive time strips for both potentials
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

def Market.offset (D : Market) (P : Parameters) (m : ℕ) :=
  ∫ y, majorant P.ν (D.T^m) y ∂ray

def Market.allowance (D : Market) (P : Parameters) (U : Potential)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (m : ℕ) (k : ℝ) (r : ℝ → ℝ) :=
  exp (2*k*D.T) * ((∫ z, U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + 1 + D.offset P m +
    ∫ t in Ioc 0 D.T, |r t|)

namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ) (u : ℝ → ι → ℝ)

def spending (s : J.D.Time) :=
  J.A.cost (J.Z.Q s) (J.D.temp J.m s) (J.dualPath u s)

def stock (s : J.D.Time) :=
  J.spending u s + J.ε * ∑ i, (J.dualPath u s i)^2

def level := J.extend (fun s => J.energy u s + J.D.offset J.A.P J.m)

theorem stock_bounds (s : J.D.Time) :
    0 ≤ J.spending u s ∧ J.spending u s ≤ J.stock u s ∧
    J.stock u s/2 ≤ J.level u s := by
  refine ⟨J.A.cost_nonneg _ _ _,le_add_of_nonneg_right
    (mul_nonneg J.penalty.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),?_⟩
  have hh := (J.A.optimized_energy (J.Z.Q s) (J.D.temp J.m s) (u s) J.penalty
    (J.D.temp_bound J.m s)).2
  rw [level,extend,dite_eq_left s.property]
  change J.spending u s/2 + J.ε/2 * (∑ i, (J.dualPath u s i)^2) -
    J.D.offset J.A.P J.m ≤ J.energy u s at hh
  unfold stock
  linarith only [hh]

theorem level_nonneg (s : J.D.Time) : 0 ≤ J.level u s := by
  obtain ⟨h₁,h₂,h₃⟩ := J.stock_bounds u s
  exact (div_nonneg (h₁.trans h₂) two_pos.le).trans h₃

variable (hQ : V5.PriceEquation J.D.a J.D.T J.Z.Q) (hu : Continuous u)
  (hs : J.Solves u J.D.T) {k : ℝ} {r g : ℝ → ℝ}
  (hk : 0 ≤ k) (hr : IntegrableOn r (Ioc 0 J.D.T)) (mg : Measurable g)
  (hg : ∀ s, 0 ≤ g s)
  (h : ∀ᵐ s ∂volume.restrict (Ioc 0 J.D.T), ∀ ht : s ∈ Ioc 0 J.D.T,
    J.flux u ⟨s,ht⟩ + g s ≤ k * J.spending u ⟨s,ht⟩ + r s)

include hQ hu hs hk hr mg hg h in
theorem discount (a b : J.D.Time) (hab : a.val ≤ b.val) :
    IntegrableOn g (Icc a.val b.val) ∧
    J.level u b + (∫ s in Ioc a.val b.val, g s) ≤
      exp (2*k*b.val) * (J.level u a + ∫ s in Ioc a.val b.val, |r s|) := by
  have hsub : Icc a.val b.val ⊆ Ioc 0 J.D.T :=
    fun _ hx => ⟨a.2.1.trans_le hx.1,hx.2.trans b.2.2⟩
  have he (s : ℝ) (ht : s ∈ Icc a.val b.val) :
      J.level u s - J.level u a = ∫ t in Ioc a.val s, J.extend (J.flux u) t := by
    simp only [level,extend,dite_eq_left (hsub ht),dite_eq_left a.property,add_sub_add_right_eq_sub]
    exact (J.balance u hQ hu hs a ⟨s,hsub ht⟩ ht.1).2
  refine V5.forced_discount a.2.1.le hab (mul_nonneg two_pos.le hk)
    (J.balance u hQ hu hs a b hab).1 he (fun s ht => J.level_nonneg u ⟨s,hsub ht⟩)
    ((hr.mono_set hsub).abs) (fun _ => abs_nonneg _) mg hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub h] with s hst hf
  let t : J.D.Time := ⟨s,hsub hst⟩
  have hl : J.spending u t ≤ 2*J.level u s := by
    obtain ⟨_,h₂,h₃⟩ := J.stock_bounds u t
    change J.stock u t/2 ≤ J.level u s at h₃
    linarith
  rw [extend,dite_eq_left (hsub hst)]
  exact (hf (hsub hst)).trans (add_le_add (by
    rw [mul_comm 2 k,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hk) (le_abs_self _))

end Scheme

end
end LSV.Calibration.CIR
