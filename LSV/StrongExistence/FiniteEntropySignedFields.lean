/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualTotalDissipationDual
import LSV.FiniteCellSpatialField

/-! The two signed fields of the actual solved Fourier steps. -/

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace LSV

namespace TorusLSVData

def priceEntropyScore (d : TorusLSVData) (z : ℝ × ℝ) : ℝ := Real.sqrt (d.p z)*d.A z

def factorEntropyScore (d : TorusLSVData) (z : ℝ × ℝ) : ℝ := Real.sqrt (d.p z)*d.B z

theorem priceEntropyScore_continuous (d : TorusLSVData) : Continuous d.priceEntropyScore :=
  d.sp.continuous.sqrt.mul d.smooth_A.continuous

theorem factorEntropyScore_continuous (d : TorusLSVData) : Continuous d.factorEntropyScore :=
  d.sp.continuous.sqrt.mul d.smooth_B.continuous

/-- The signed price score multiplied by the root of the inverse weight
is the centered derivative of the calibrated density on the finite cell. -/
theorem priceEntropyScore_numerator (d : TorusLSVData) (z : ℝ × ℝ) :
    d.priceEntropyScore z*Real.sqrt (d.calibratedDensity z/d.a z.1) =
      partialX d.calibratedDensity z-d.centeredPriceShift z*d.calibratedDensity z := by
  rw [d.calibratedDensity_centered_derivative]
  unfold priceEntropyScore TorusLSVData.A TorusLSVData.aw calibratedDensity
  have ha := d.pa z.1
  have hw := d.w_pos z
  have hp := d.pp z
  have h : Real.sqrt (d.p z)*Real.sqrt (d.a z.1*d.w z)*Real.sqrt (d.w z*d.p z/d.a z.1) =
      d.w z*d.p z := by
    have hc : d.p z*(d.a z.1*d.w z)*(d.w z*d.p z/d.a z.1)=(d.w z*d.p z)^2 := by
      field_simp [ha.ne']
    rw [← Real.sqrt_mul hp.le,← Real.sqrt_mul (mul_nonneg hp.le (mul_nonneg ha.le hw.le)),hc,
      Real.sqrt_sq (mul_nonneg hw.le hp.le)]
  calc
    _ = (Real.sqrt (d.p z)*Real.sqrt (d.a z.1*d.w z)*Real.sqrt (d.w z*d.p z/d.a z.1))*
        (d.f z-d.m z.1) := by ring
    _ = _ := by rw [h]

/-- The factor score has the raw factor derivative as its numerator. -/
theorem factorEntropyScore_numerator (d : TorusLSVData) (z : ℝ × ℝ) :
    d.factorEntropyScore z*Real.sqrt (d.p z/(d.eta z.2)^2) = partialY d.p z := by
  rcases z with ⟨x,y⟩
  have he := d.peta y
  have hp := d.pp (x,y)
  unfold factorEntropyScore TorusLSVData.B
  rw [d.g_formula,Real.sqrt_div hp.le,Real.sqrt_sq he.le]
  field_simp [he.ne',hp.ne']
  rw [Real.sq_sqrt hp.le]
  ring

theorem entropyScore_square_sum (d : TorusLSVData) (z : ℝ × ℝ) :
    (d.priceEntropyScore z)^2+(d.factorEntropyScore z)^2 =
      d.p z*(d.A z^2+d.B z^2) := by
  simp only [priceEntropyScore,factorEntropyScore,mul_pow,Real.sq_sqrt (d.pp z).le]
  ring

end TorusLSVData

namespace ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

def finiteEntropyPriceField (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).priceEntropyScore w.2) w.1

def finiteEntropyFactorField (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).factorEntropyScore w.2) w.1

private theorem finiteEntropyField_memLp (n : ℕ) (F : Fin (n+1) → ℝ × ℝ → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    MemLp (fun w : ℝ × (ℝ × ℝ) => finiteCellStep (g.tau (n+1)) (fun i => F i w.2) w.1) 2 μ := by
  let f := fun w : ℝ × (ℝ × ℝ) => finiteCellStep (g.tau (n+1)) (fun i => F i w.2) w.1
  have hle : μ ≤ volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    Measure.prod_mono Measure.restrict_le_self (le_refl _)
  have hi := (finiteCell_spatial_field_integrable (g.tau (n+1)) g.initial.Lx g.initial.Ly F hF).mono_measure hle
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2
  have hsq := (finiteCell_spatial_field_integrable (g.tau (n+1)) g.initial.Lx g.initial.Ly
    (fun i z => (F i z)^2) (fun i => (hF i).pow 2)).mono_measure hle
  apply hsq.congr
  have ht : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂μ, w.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with w hw
  change w.1 ∈ Ioc 0 g.T at hw
  rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at hw
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hw
  change finiteCellStep (g.tau (n+1)) (fun i => (F i w.2)^2) w.1 = (f w)^2
  simp only [f,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i w.1 hi]

theorem finiteEntropyPriceField_memLp (n : ℕ) : MemLp (S.finiteEntropyPriceField n) 2 μ :=
  finiteEntropyField_memLp (g := g) n _ (fun i => ((S.trajectory n).D i.succ).priceEntropyScore_continuous)

theorem finiteEntropyFactorField_memLp (n : ℕ) : MemLp (S.finiteEntropyFactorField n) 2 μ :=
  finiteEntropyField_memLp (g := g) n _ (fun i => ((S.trajectory n).D i.succ).factorEntropyScore_continuous)

/-- The square budget is the actual finite dissipation budget, with no
separate uniform assumption on either signed field. -/
theorem finiteEntropyField_square_integral (n : ℕ) :
    (∫ w, (S.finiteEntropyPriceField n w)^2+(S.finiteEntropyFactorField n w)^2 ∂μ) =
      ∑ i : Fin (n+1), g.tau (n+1)*((S.trajectory n).D i.succ).dissipation := by
  let U := fun i : Fin (n+1) => ((S.trajectory n).D i.succ).dissipation
  let F := fun (i : Fin (n+1)) z =>
    (((S.trajectory n).D i.succ).priceEntropyScore z)^2+
      (((S.trajectory n).D i.succ).factorEntropyScore z)^2
  have hF (i : Fin (n+1)) : Continuous (F i) :=
    (((S.trajectory n).D i.succ).priceEntropyScore_continuous.pow 2).add
      (((S.trajectory n).D i.succ).factorEntropyScore_continuous.pow 2)
  have he (i : Fin (n+1)) : (∫ z, F i z ∂rectangleMeasure g.initial.Lx g.initial.Ly) = U i := by
    let d := (S.trajectory n).D i.succ
    unfold U
    change (∫ z, F i z ∂rectangleMeasure g.initial.Lx g.initial.Ly) = d.dissipation
    unfold rectangleMeasure
    rw [← rectIntegral_eq_product_integral _ _ _ (hF i)]
    have hpx : d.Lx = g.initial.Lx := (S.trajectory n).profile i.succ |>.1
    have hpy : d.Ly = g.initial.Ly := (S.trajectory n).profile i.succ |>.2.1
    change _ = rectIntegral d.Lx d.Ly _
    rw [hpx,hpy]
    simp only [F,TorusLSVData.entropyScore_square_sum,d]
  have hi := (S.finiteEntropyPriceField_memLp n).integrable_sq.add (S.finiteEntropyFactorField_memLp n).integrable_sq
  change Integrable (fun w => (S.finiteEntropyPriceField n w)^2+(S.finiteEntropyFactorField n w)^2) μ at hi
  rw [show μ = (activeTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly) from rfl,integral_prod _ hi]
  have ht : ∀ᵐ t ∂activeTimeMeasure g.T,
      (∫ z, (S.finiteEntropyPriceField n (t,z))^2+(S.finiteEntropyFactorField n (t,z))^2
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) = finiteCellStep (g.tau (n+1)) U t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change t ∈ Ioc 0 g.T at ht
    rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    have hτ := g.tau_positive (n+1) (Nat.succ_pos n)
    simp only [finiteEntropyPriceField,finiteEntropyFactorField,finiteCellStep_on_cell _ hτ _ i t hi]
    exact he i
  rw [integral_congr_ae ht, ← g.total_grid_time (n+1) (Nat.succ_pos n)]
  unfold activeTimeMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    finiteCellStep_outside _ (g.tau_positive _ (Nat.succ_pos n)).le _ t ht)]
  exact finiteCellStep_integral _ (g.tau_positive _ (Nat.succ_pos n)).le _

end ClassicalSelectedFiniteDensitySequence

end LSV
