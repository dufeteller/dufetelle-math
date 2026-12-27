/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorResponse

/-!
# Disintegration on a common full set of dates and weighted price testing
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)

open V5.Tests (value)
open Compensation (times)
open scoped ContDiff

open InteriorDensity (Dynamics Window avg)
variable {R : ℝ} (W : Window P R)


abbrev priceKernel (D : Market) (P : Parameters) (μ : ProbabilityMeasure Cell) :=
  narrowContinuousKernel ((D.target P).prices μ) (Classical.choose_spec ((D.target P).coupling μ)).1

instance pricesMarkov : IsMarkovKernel (priceKernel D P μ) :=
  narrowContinuousKernel_markov _ _

def conditionalAt (t : ℝ) :=
  L.barycentre.comap (Prod.mk t) (measurable_const.prodMk measurable_id)

instance (t : ℝ) : IsMarkovKernel (L.conditionalAt t) := by
  unfold conditionalAt
  infer_instance

theorem date_bary :
    ∀ᵐ t ∂times D.T, L.dateKernel t = priceKernel D P μ t ⊗ₘ L.conditionalAt t := by
  have he : times D.T ⊗ₘ L.dateKernel =
      times D.T ⊗ₘ (priceKernel D P μ ⊗ₖ L.barycentre) := by
    rw [← Measure.compProd_assoc']
    change L.occupation = (base D P μ ⊗ₘ L.barycentre).map LSV.Interval.point
    rw [L.barycentre_eq,L.point_map,L.occupation_eq]
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with t ht
  rw [ht]
  ext s hs
  rw [Measure.compProd_apply hs,Kernel.compProd_apply hs]
  rfl

def ratio (t : ℝ) (b : Cell) := b.2 / L.M hi (t,b.1)

theorem ratio_dates : ∀ᵐ t ∂times D.T, Integrable (L.ratio hi t) (L.dateKernel t) := by
  have hm : Measurable (L.share hi) :=
    measurable_snd.div ((L.M_meas hi).comp measurable_fst)
  have he : Integrable (fun p : Point => L.share hi (cylinderPoint p)) L.occupation := by
    rw [L.occupation_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable
      measurable_cylinderPoint.aemeasurable).mp (L.share_int hi)
  exact ((Measure.integrable_compProd_iff he.1).mp he).1

def factor (t : ℝ) (b : Cell) := 2*t*(1+D.H.hi*L.ratio hi t b)

theorem factor_dates : ∀ᵐ t ∂times D.T,
    Integrable (L.factor hi t) (L.dateKernel t) ∧
    ∀ g : ℝ → ℝ, Integrable (fun b => L.factor hi t b*g b.1) (L.dateKernel t) →
    (∫ b, L.factor hi t b*g b.1 ∂L.dateKernel t) =
      2*t*(1+D.H.hi)*(∫ x, g x ∂priceKernel D P μ t) := by
  have hm₀ : ∀ᵐ t ∂times D.T, ∀ᵐ x ∂priceKernel D P μ t,
      (∫ y, y ∂L.barycentre (t,x)) = L.M hi (t,x) :=
    Measure.ae_ae_of_ae_compProd (κ := priceKernel D P μ) (L.conditional_mean hi)
  filter_upwards [L.ratio_dates hi,L.date_bary,hm₀] with t hr he hm
  have hf : Integrable (L.factor hi t) (L.dateKernel t) :=
    ((integrable_const 1).fun_add (hr.const_mul D.H.hi)).const_mul _
  refine ⟨hf,fun g hg => ?_⟩
  rw [he] at hg hr ⊢
  rw [Measure.integral_compProd hg,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hm,((Measure.integrable_compProd_iff hr.1).mp hr).1] with x hx hy
  have hd : (∫ y, L.ratio hi t (x,y) ∂L.conditionalAt t x) = 1 := by
    simp only [ratio,integral_div]
    change (∫ y, y ∂L.barycentre (t,x)) / L.M hi (t,x) = 1
    rw [hx,div_self (L.M_pos hi _).ne']
  dsimp only [factor]
  rw [integral_mul_const,integral_const_mul,
    integral_add (integrable_const _) (hy.const_mul _),integral_const_mul,hd]
  simp


end Young

end FirstMoment

end
end LSV.Calibration.CIR
