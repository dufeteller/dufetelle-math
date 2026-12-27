/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceRegularization
import LSV.Calibration.CIR.ShiftedSequence
import LSV.Calibration.CIR.ConditionalPower

/-!
# Transport of integrated factor moments across different price targets
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


variable {D' : Market} {g : ℝ → ℝ} {φ : ℕ → smoothCompactTests} {F : Sequence D' P μ φ}
  (h : F.Limit)

theorem slice_formula (hg : Measurable g) :
    ∀ᵐ t ∂(D'.model P).clock,
      (Integrable (Model.slice (fun z => g z.2*h.p z) t) (D'.model P).plane ↔
        Integrable g ((h.ν t : Measure (ℝ × ℝ)).map Prod.snd)) ∧
      (D'.model P).spatialMass (fun z => g z.2*h.p z) t =
        ∫ y, g y ∂(h.ν t : Measure (ℝ × ℝ)).map Prod.snd := by
  filter_upwards [h.slices] with t hl
  have hp := Model.slice_measurable h.measurable t
  have hn (z) : 0 ≤ Model.slice h.p t z := h.nonnegative _
  have he : Model.slice (fun z => g z.2*h.p z) t =
      fun z => Model.slice h.p t z * g z.2 := funext fun _ => mul_comm _ _
  rw [Model.spatialMass,he,integrable_map_measure hg.aestronglyMeasurable
    measurable_snd.aemeasurable,integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    hl,Model.sliceLaw,integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hn),
    integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,Function.comp_def,iff_self,and_self,eq_self]

open LSV.Interval.Clock (Paths)

theorem transfer {L : ProbabilityMeasure (Paths D'.T)} (hL : h.WeakSolution L)
    (hφ : V5.Tests.Core φ) (ht : D.T = D'.T) (hg : Measurable g) (hp : ∀ y, 0 ≤ g y)
    (hi : Budget (D'.model P).cylinder (fun z => g z.2*h.p z) K) :
    Budget (D.model P).cylinder (fun z => g z.2*U.h.p z) K := by
  have he : (D.model P).clock = (D'.model P).clock := by
    change volume.restrict (Icc 0 D.T) = volume.restrict (Icc 0 D'.T)
    rw [ht]
  have hc := (D'.model P).spatial_mass_integral hi.integrable
  have hu : ∀ᵐ t ∂(D.model P).clock,
      Integrable (Model.slice (fun z => g z.2*U.h.p z) t) (D.model P).plane ∧
      (D.model P).spatialMass (fun z => g z.2*U.h.p z) t ≤
      (D'.model P).spatialMass (fun z => g z.2*h.p z) t := by
    have hs := slice_formula U.h hg
    rw [he] at hs ⊢
    filter_upwards [hs,slice_formula h hg,(D'.model P).slice_integrable hi.integrable,
      (D'.model P).ae_clock] with t h₁ h₂ h₃ h₄
    have hh := (U.solution.factor_transition U.core (show t ∈ Ioc 0 D.T by rw [ht];exact h₄)).marginal_unique
      (hL.factor_transition hφ h₄)
    rw [h₁.1,h₁.2,h₂.2,hh]
    exact ⟨h₂.1.mp h₃,le_rfl⟩
  have hj := Model.spatial_mass_bound ((hg.comp measurable_snd).mul U.h.measurable)
    (fun z => mul_nonneg (hp z.2) (U.h.nonnegative _)) (he.symm ▸ hc.1) hu
  refine ⟨hj.1,hj.2.trans ?_⟩
  rw [he,hc.2]
  exact hi.upper
variable {b : ℝ} {k : ℝ≥0}

theorem uniform_cylinder (P : Parameters) (D : Market) (m : ℕ) (hr : D.Spatial k) (hb : 1 < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T)
      {reg : Regime} (V : Construction (D.withTarget A) P μ m reg),
      Budget ((D.withTarget A).model P).cylinder (fun z => z.2^b*V.h.p z) B := by
  let A₀ := Regularization.elliptic D.H (Flux.radius_pos 0)
  obtain ⟨ψ,hψ,G,H,L,hL,he⟩ := Shifted.witness P hb (D.withTarget A₀)
    (D.withTarget_spatial hr) (Regularization.second D.H (Flux.radius_pos 0)) hx hy hi
  let g (y : ℝ) := |y^b|
  have hg : Measurable g := by unfold g;fun_prop
  have hh : Budget ((D.withTarget A₀).model P).cylinder (fun z => g z.2*H.p z) G.totalBudget := by
    have hc : Budget ((D.withTarget A₀).model P).cylinder (fun z => G.weight z*H.p z)
        G.totalBudget := ⟨H.weight_budget.1,H.weight_budget.2⟩
    obtain ⟨hj,hb'⟩ := hc.dominate (g := fun z => g z.2*H.p z)
      ((hg.comp measurable_snd).mul H.measurable).aestronglyMeasurable (by
        filter_upwards [((D.withTarget A₀).model P).ae_domain] with z hz
        have hp : 0 ≤ z.2 := hz.2.le
        rw [Sequence.weight,he,abs_mul,abs_of_nonneg (H.nonnegative _)]
        have hn : 0 ≤ g z.2 := abs_nonneg _
        rw [abs_of_nonneg hn]
        apply mul_le_mul_of_nonneg_right _ (H.nonnegative _)
        change |z.2^b| ≤ |(1+z.2)^b|
        rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
        exact rpow_le_rpow hp (by linarith) (zero_le_one.trans hb.le))
    exact ⟨hj,(le_abs_self _).trans hb'⟩
  refine ⟨G.totalBudget,?_⟩
  intro a A reg V
  have hu := V.transfer H hL hψ rfl hg (fun _ => abs_nonneg _) hh
  have hv : (fun z => g z.2*V.h.p z) =ᵐ[((D.withTarget A).model P).cylinder]
      fun z => z.2^b*V.h.p z := by
    filter_upwards [((D.withTarget A).model P).ae_domain] with z hz
    unfold g; rw [abs_of_nonneg (rpow_nonneg (show 0 ≤ z.2 from hz.2.le) b)]
  exact ⟨hu.integrable.congr hv,(integral_congr_ae hv.symm).le.trans hu.upper⟩

theorem uniform_positive (P : Parameters) (D : Market) (m : ℕ) (hr : D.Spatial k) (hb : 1 < b)
    (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun z => z.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T)
      {reg : Regime} (V : Construction (D.withTarget A) P μ m reg),
      Budget V.law (fun z => V.M z ^ b) B := by
  obtain ⟨B,hB⟩ := uniform_cylinder P D m hr hb hx hy hi
  exact ⟨D.T^m*B,fun {_} A {_} V => V.conditional_positive hb.le (hB A V)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
