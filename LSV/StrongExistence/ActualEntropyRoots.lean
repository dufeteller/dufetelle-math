/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualDissipationRepresentative
import LSV.WeakTorusCoordinateSwap
import LSV.StrongExistence.EntropyRootConvergence

/-! Strong roots of the actual Fourier subsequence, for use as multiplier
weights in the two signed weak scores. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- The probability-density root of the same selected limit converges
strongly in (L^2), with no lower bound on the limit. -/
theorem actual_entropy_density_root_L2 (L : S.StrongDensityLimit) :
    ∃ (hn : ∀ j, MemLp (fun w => Real.sqrt (S.density (L.index j) w)) 2 μ)
      (h : MemLp (fun w => Real.sqrt (L.density w)) 2 μ),
      Tendsto (fun j => (hn j).toLp (fun w => Real.sqrt (S.density (L.index j) w))) atTop
        (𝓝 (h.toLp (fun w => Real.sqrt (L.density w)))) := by
  obtain ⟨hi,hp,ht⟩ := S.actual_density_active_rect_L1 L
  refine ⟨_,_,tendsto_L2_sqrt_of_L1 _ _ (fun j => S.density_active_rect_integrable _) hi ?_ hp ht⟩
  exact fun j => ae_of_all _ (fun w => (S.trajectory (L.index j)).gridDensity_nonnegative w.1 w.2)

/-- The root of (wp), together with the inverse price weight used in
the finite numerator, converges on exactly the density subsequence. -/
theorem actual_entropy_price_roots_L2 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    (∃ (hn : ∀ j, MemLp (fun w => Real.sqrt (S.centeredPriceDensity (L.index j) w)) 2 μ)
      (h : MemLp (fun w => Real.sqrt (S.limitCenteredPriceDensity L w)) 2 μ),
      Tendsto (fun j => (hn j).toLp (fun w => Real.sqrt (S.centeredPriceDensity (L.index j) w))) atTop
        (𝓝 (h.toLp (fun w => Real.sqrt (S.limitCenteredPriceDensity L w))))) ∧
    (∃ (hn : ∀ j, MemLp (fun w => Real.sqrt (S.centeredPriceInverseDensity (L.index j) w)) 2 μ)
      (h : MemLp (fun w => Real.sqrt (S.limitCenteredPriceInverseDensity L w)) 2 μ),
      Tendsto (fun j => (hn j).toLp (fun w => Real.sqrt (S.centeredPriceInverseDensity (L.index j) w))) atTop
        (𝓝 (h.toLp (fun w => Real.sqrt (S.limitCenteredPriceInverseDensity L w))))) := by
  have ht := S.actual_centered_price_fields_L1 hg L
  have hcell (n : ℕ) : ∀ᵐ w ∂μ, ∃ i : Fin (n+1), w.1 ∈ gridTimeCell (g.tau (n+1)) i := by
    have hm : ∀ᵐ t ∂activeTimeMeasure g.T, t ∈ Ioc 0 g.T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with w hw
    rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at hw
    exact gridTimeCell_cover _ _ hw
  have hpn (n : ℕ) : 0 ≤ᵐ[μ] S.centeredPriceDensity n := by
    filter_upwards [hcell n] with w hw
    obtain ⟨i,hi⟩ := hw
    rw [(S.centeredPrice_fields_on_cell hg n i w.1 hi w.2).1]
    exact mul_nonneg (((S.trajectory n).D i.succ).w_pos w.2).le (((S.trajectory n).D i.succ).pp w.2).le
  have hIn (n : ℕ) : 0 ≤ᵐ[μ] S.centeredPriceInverseDensity n := by
    filter_upwards [hcell n] with w hw
    obtain ⟨i,hi⟩ := hw
    rw [(S.centeredPrice_fields_on_cell hg n i w.1 hi w.2).2.2]
    let d := (S.trajectory n).D i.succ
    exact div_nonneg (mul_nonneg (d.w_pos w.2).le (d.pp w.2).le) (d.pa w.2.1).le
  have hI := S.limitCenteredPriceInverseDensity_nonnegative hg L
  have hp : 0 ≤ᵐ[μ] S.limitCenteredPriceDensity L := by
    filter_upwards [hI] with w hw
    change 0 ≤ _/_ at hw
    by_contra! hneg
    exact (not_lt_of_ge hw) (div_neg_of_neg_of_pos hneg (g.positive_a w.1 w.2.1))
  exact ⟨⟨_,_,tendsto_L2_sqrt_of_L1 _ _ (fun _ => S.centeredPriceDensity_integrable hg _) ht.1.1
    (fun _ => hpn _) hp ht.1.2⟩,⟨_,_,tendsto_L2_sqrt_of_L1 _ _ (fun _ => S.centeredPriceInverseDensity_integrable hg _)
    ht.2.1.1 (fun _ => hIn _) hI ht.2.1.2⟩⟩

/-- The inverse factor weight used to identify the weak numerator
has a strongly convergent root on the same sequence. -/
theorem actual_entropy_factor_weight_root_L2 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    ∃ (hn : ∀ j, MemLp (fun w => Real.sqrt (S.factorInverseDensity (L.index j) w)) 2 μ)
      (h : MemLp (fun w => Real.sqrt (S.limitFactorInverseDensity L w)) 2 μ),
      Tendsto (fun j => (hn j).toLp (fun w => Real.sqrt (S.factorInverseDensity (L.index j) w))) atTop
        (𝓝 (h.toLp (fun w => Real.sqrt (S.limitFactorInverseDensity L w)))) := by
  have ht := S.actual_factor_inverse_density_L1 hg L
  have hp (n : ℕ) : ∀ w, 0 ≤ S.factorInverseDensity n w := by
    intro w
    unfold factorInverseDensity
    exact finiteCellStep_nonnegative _ _ (fun i =>
      div_nonneg (((S.trajectory n).D i.succ).pp w.2).le (sq_nonneg _)) _
  exact ⟨_,_,tendsto_L2_sqrt_of_L1 _ _ (fun _ => S.factorInverseDensity_integrable hg _) ht.1
    (fun _ => ae_of_all _ (hp _)) ht.2.1 ht.2.2⟩


/-- The factor (1/4) is the square of the chain-rule coefficient for
the square root. The automatic zero convention agrees with (15.34). -/
theorem memLp_sqrt_gradient {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (p D : X → ℝ) (hp : AEStronglyMeasurable p ν) (hn : 0 ≤ᵐ[ν] p)
    (hD : AEStronglyMeasurable D ν) (hF : Integrable (fun x => (D x)^2/p x) ν) :
    MemLp (fun x => rootGradient (1/2) (p x) (D x)) 2 ν := by
  have hm : AEStronglyMeasurable (fun x => rootGradient (1/2) (p x) (D x)) ν := by
    unfold rootGradient
    exact (aestronglyMeasurable_const.mul (hp.aemeasurable.pow_const _).aestronglyMeasurable).mul hD
  apply (memLp_two_iff_integrable_sq hm).2
  apply (hF.const_mul (1/4)).congr
  filter_upwards [hn] with x hx
  unfold rootGradient
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg hx,← Real.sqrt_eq_rpow]
  rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt hx]
  ring

/-- The same Fourier limit has both periodic weak square-root derivatives
in (L^2), with representatives vanishing at zero density. -/
theorem actual_entropy_sqrt_weak_H1 (L : S.StrongDensityLimit) :
    ∃ Gx Gy : ℝ × (ℝ × ℝ) → ℝ,
      MemLp (fun w => Real.sqrt (L.density w)) 2 μ ∧ MemLp Gx 2 μ ∧ MemLp Gy 2 μ ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun w => Real.sqrt (L.density w)) Gx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun w => Real.sqrt (L.density w)) Gy (0,1) ∧
      ∀ w, L.density w = 0 → Gx w = 0 ∧ Gy w = 0 := by
  obtain ⟨Dx,wx,ix,zx,_,_⟩ := S.actual_density_spatial_weak_derivative L 0
  obtain ⟨Dy,wy,iy,zy,_,_⟩ := S.actual_density_spatial_weak_derivative L 1
  obtain ⟨hi,hp,_⟩ := S.actual_density_active_rect_L1 L
  let Gx := fun w => rootGradient (1/2) (L.density w) (Dx w)
  let Gy := fun w => rootGradient (1/2) (L.density w) (Dy w)
  have hx := memLp_sqrt_gradient _ _ hi.aestronglyMeasurable hp wx.2.1.aestronglyMeasurable ix
  have hy := memLp_sqrt_gradient _ _ hi.aestronglyMeasurable hp wy.2.1.aestronglyMeasurable iy
  refine ⟨Gx,Gy,density_sqrt_memLp_two hi hp,hx,hy,?_,?_,?_⟩
  · rw [show (fun w => Real.sqrt (L.density w)) = fun w => (L.density w)^(1/2:ℝ) from
      funext (fun w => Real.sqrt_eq_rpow _)]
    exact periodic_price_root_chain _ _ _ g.initial.hLx g.initial.hLy _ _ _ wx hp (ae_of_all _ zx)
      (by norm_num) (by norm_num) (hx.integrable (by norm_num))
  · rw [show (fun w => Real.sqrt (L.density w)) = fun w => (L.density w)^(1/2:ℝ) from
      funext (fun w => Real.sqrt_eq_rpow _)]
    exact periodic_factor_root_chain _ _ _ g.initial.hLx g.initial.hLy _ _ _ wy hp (ae_of_all _ zy)
      (by norm_num) (by norm_num) (hy.integrable (by norm_num))
  · intro w hz
    simp [Gx,Gy,rootGradient,zx w hz,zy w hz]


namespace DissipationRepresentative

variable {S} {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Signed centered price field. Real division implements its zero value
on the vanishing-density set. -/
def fullEntropyPriceField (w : ℝ × (ℝ × ℝ)) : ℝ :=
  r.centeredDx w/Real.sqrt (S.limitCenteredPriceInverseDensity L w)

/-- Signed factor field from the same weak representative. -/
def fullEntropyFactorField (w : ℝ × (ℝ × ℝ)) : ℝ :=
  r.Dy w/Real.sqrt (S.limitFactorInverseDensity L w)

/-- Both signed fields belong to (L^2) and their squares recover the
original energy of the same selected limit. -/
theorem full_entropy_signed_fields (hg : g.SmoothFactorTimeProfile) :
    MemLp r.fullEntropyPriceField 2 μ ∧ MemLp r.fullEntropyFactorField 2 μ ∧
      (fun w => (r.fullEntropyPriceField w)^2+(r.fullEntropyFactorField w)^2) =ᵐ[μ] r.energy := by
  have hx := S.limitCenteredPriceInverseDensity_nonnegative hg L
  have hy := S.actual_factor_inverse_density_L1 hg L
  have hx' : AEStronglyMeasurable r.fullEntropyPriceField μ := by
    have hm := Real.continuous_sqrt.measurable.comp_aemeasurable
      (S.actual_centered_price_fields_L1 hg L).2.1.1.aemeasurable
    exact ((r.centeredDx_integrable hg).aemeasurable.div hm).aestronglyMeasurable
  have hy' : AEStronglyMeasurable r.fullEntropyFactorField μ :=
    (r.wy.2.1.aemeasurable.div
      (Real.continuous_sqrt.measurable.comp_aemeasurable hy.1.aemeasurable)).aestronglyMeasurable
  have hxs : (fun w => (r.fullEntropyPriceField w)^2) =ᵐ[μ]
      (fun w => (r.centeredDx w)^2/S.limitCenteredPriceInverseDensity L w) := by
    filter_upwards [hx] with w hw
    rw [fullEntropyPriceField,div_pow,Real.sq_sqrt hw]
  have hys : (fun w => (r.fullEntropyFactorField w)^2) =ᵐ[μ]
      (fun w => (g.timeEta (w.1,w.2.2))^2*(r.Dy w)^2/L.density w) := by
    filter_upwards [hy.2.1] with w hw
    rw [fullEntropyFactorField,div_pow,Real.sq_sqrt hw]
    dsimp [limitFactorInverseDensity,ClassicalPeriodicScalarCurve.timeFactorInverseWeight]
    rw [← div_eq_inv_mul,div_div_eq_mul_div]
    ring
  exact ⟨(memLp_two_iff_integrable_sq hx').2 (r.ix.congr hxs.symm),
    (memLp_two_iff_integrable_sq hy').2 (r.iy.congr hys.symm),hxs.add hys⟩

end DissipationRepresentative

end LSV.ClassicalSelectedFiniteDensitySequence
