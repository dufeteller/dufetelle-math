/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerSections

/-!
# Proposition 3. Spatial energies alone cannot bound the price term
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

variable {ν K B : ℝ}

variable {m : ℝ}


def joint (q : Field) (U : Pt → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) := q (t,z.1)*U (t,z.1) z.2

structure JointLaw (q : Field) (U : Pt → ℝ → ℝ) (t : ℝ) : Prop where
  positive : ∀ x y, 0 < y → 0 < joint q U t (x,y)
  density : Integrable (joint q U t) (volume.prod ray)
  normalized : (∫ z, joint q U t z ∂volume.prod ray) = 1
  marginal : ∀ x, (∫ y, joint q U t (x,y) ∂ray) = q (t,x)

theorem Controlled.jointLaw {U : Pt → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hu : Controlled ν B U) (hq : SliceLaw μ (fun x => f (t,x))) :
    JointLaw f U t := by
  have hm : Measurable (joint f U t) := (hq.meas.comp measurable_fst).mul
    (hu.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hp (x y : ℝ) (hy : 0 < y) : 0 < joint f U t (x,y) :=
    mul_pos (hq.pos x) (hu.pos _ _ hy)
  have he (x : ℝ) : (∫ y, joint f U t (x,y) ∂ray) = f (t,x) := by
    simp only [joint]
    rw [integral_const_mul,(hu.prob _).2,mul_one]
  have hi : (∫ x, f (t,x)) = 1 := by
    simpa using (hq.integral (fun _ => 1)).symm
  have hj : Integrable (fun x => f (t,x)) :=
    .of_integral_ne_zero (hi.symm ▸ one_ne_zero)
  have hk : Integrable (joint f U t) (volume.prod ray) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x =>
      (hu.prob (t,x)).1.const_mul (f (t,x)),hj.congr ?_⟩
    filter_upwards with x
    refine (he x).symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (Real.norm_of_nonneg (hp x y hy).le).symm
  refine ⟨hp,hk,?_,he⟩
  rw [integral_prod _ hk]
  simpa only [he] using hi

/-- Proposition 3. The same coefficient, price densities and joint laws
work simultaneously for all real temporal powers at least zero. No joint
Fokker–Planck equation is imposed on the auxiliary laws. -/
theorem proposition_three (hν : ν ∈ Ioo (0:ℝ) 1) :
    ∃ (a q : Field) (Q : ℝ → ProbabilityMeasure ℝ) (B : ℝ) (U : ℕ → Pt → ℝ → ℝ),
      Nonempty (Elliptic a 1) ∧ PriceEquation a 1 Q ∧
      (∀ t ∈ Icc (0:ℝ) 1, SliceLaw (Q t) (fun x => q (t,x))) ∧
      (∀ n, Controlled ν B (U n)) ∧ (∀ n, ∀ t ∈ Icc (0:ℝ) 1, JointLaw q (U n) t) ∧
      ∀ m : ℝ, 0 ≤ m → Tendsto (fun n => priceTerm a q (U n) m) atTop atTop := by
  obtain ⟨F,hb,hf⟩ := Frequency.fast_exists hν.2
  obtain ⟨a,ha⟩ := F.admissible (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (by simp [Frequency.Fits])
  obtain ⟨Q,hQ,hq⟩ := F.equation ha
  obtain ⟨K,hk,hK⟩ := cut_bound
  have hu (n : ℕ) := F.controlled hν hk hK (Frequency.radius_fine n)
  exact ⟨_,_,Q,_,_,ha.elliptic,hQ,hq,hu,fun n t ht =>
    (hu n).jointLaw (f := density F.mass a) (hq t ht),fun _ hm => F.divergence ha hb hν hf hm⟩

end Wave
end
end LSV.Calibration.CIR
