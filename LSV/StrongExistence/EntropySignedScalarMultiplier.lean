/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.ActualJScalarMultiplier
import LSV.Classical.ActualConditionalSourceMoments

/-! The sign of the scalar multiplier in the unabsorbed entropy source. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV.ClassicalPeriodicScalarCurve

/-- The signed multiplier is evaluated with the actual averaged scalar
flux and the actual right-endpoint marginal. -/
def entropySignedScalarMultiplier (g : ClassicalPeriodicScalarCurve) (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  let f := g.averagedScalarField n (fun w => g.a w*g.q w) tx
  let d := g.averagedScalarField n (scalarProductJet g.a g.density.jet 1) tx
  (d+f)/Real.sqrt (f*g.sampledMarginal (n+1) tx)

def entropyLimitSignedScalarMultiplier (g : ClassicalPeriodicScalarCurve) (tx : ℝ × ℝ) : ℝ :=
  (scalarProductJet g.a g.density.jet 1 tx+g.a tx*g.q tx) /
    Real.sqrt ((g.a tx*g.q tx)*g.q tx)

/-- Signed analogue of the averaged-flux identity for the squared scalar
multiplier. The scalar flux and its derivative come from the original grid. -/
theorem entropySignedScalarMultiplier_on_cell (g : ClassicalPeriodicScalarCurve) (n : ℕ)
    (i : Fin (n+1)) (tx : ℝ × ℝ) (ht : tx.1 ∈ gridTimeCell (g.tau (n+1)) i) :
    g.entropySignedScalarMultiplier n tx =
      let a := (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a
      (deriv a tx.2+a tx.2+a tx.2*g.endpointScore (n+1) i tx.2)/Real.sqrt (a tx.2) := by
  let l := g.time (n+1) i.castSucc
  let r := g.time (n+1) i.succ
  let a := (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a
  let q := fun x => g.q (r,x)
  let F := fun w => g.a w*g.q w
  have hqr : ∀ x, 0 < q x := g.positive_q _ (g.time_mem _ (Nat.succ_pos n) _)
  have hA : 0 < a tx.2 := (g.averagedCoeff (n+1) (Nat.succ_pos n) i).pa tx.2
  have hprod : (fun x => a x*q x)=timeAverage l r F := averagedPrice_flux l r g.a g.q hqr
  have hder := smooth_product_first_derivative a q (timeAverage l r F)
    (g.averagedCoeff (n+1) (Nat.succ_pos n) i).sa (g.smooth_q_slice r)
    ((g.density.averagedFlux_smooth l r).div_const (r-l)) hprod tx.2
  have hq' : deriv q tx.2 = g.qx (r,tx.2) := (g.q_slice_derivative r tx.2).deriv
  have hA' : deriv (timeAverage l r F) tx.2 =
      timeAverage l r (scalarProductJet g.a g.density.jet 1) tx.2 :=
    ((timeSliceIntegral_jet_derivative l r (scalarProductJet g.a g.density.jet)
      g.density.fluxJet_continuous g.density.fluxJet_spatial 0 tx.2).div_const (r-l)).deriv
  have hF := congrFun hprod tx.2
  rw [hA',hq'] at hder
  unfold entropySignedScalarMultiplier averagedScalarField sampledMarginal
  simp only [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ ht]
  change ((timeAverage l r (scalarProductJet g.a g.density.jet 1) tx.2)+timeAverage l r F tx.2) /
      Real.sqrt (timeAverage l r F tx.2*q tx.2) =
    (deriv a tx.2+a tx.2+a tx.2*(g.qx (r,tx.2)/q tx.2))/Real.sqrt (a tx.2)
  change a tx.2*q tx.2=timeAverage l r F tx.2 at hF
  rw [← hder, ← hF, mul_assoc,Real.sqrt_mul hA.le,← sq,Real.sqrt_sq (hqr tx.2).le]
  field_simp [Real.sqrt_ne_zero'.mpr hA,(hqr tx.2).ne']
  ring

/-- The signed scalar multipliers are uniformly bounded and converge on
the actual price-time grid. -/
theorem entropySignedScalarMultiplier_bounds_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n, ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, |g.entropySignedScalarMultiplier n tx| ≤ B) ∧
      ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
        Tendsto (fun n => g.entropySignedScalarMultiplier n tx) atTop (𝓝 (g.entropyLimitSignedScalarMultiplier tx)) := by
  obtain ⟨B,hB,hps⟩ := g.price_source_field_uniform_bound
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx, tx.1 ∈ Ioc 0 g.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_,?_⟩
  · intro n
    filter_upwards [ht] with tx ht
    rw [← g.total_grid_time (n+1) (Nat.succ_pos n)] at ht
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    have hpos := (g.averagedCoeff (n+1) (Nat.succ_pos n) i).pa tx.2
    have hs : (g.entropySignedScalarMultiplier n tx)^2 = g.priceSourceField _ (Nat.succ_pos n) i tx.2 := by
      rw [g.entropySignedScalarMultiplier_on_cell n i tx hi]
      unfold priceSourceField
      rw [div_pow,Real.sq_sqrt hpos.le]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt hB,hs]
    exact hps _ (Nat.succ_pos n) i tx.2
  · let f := fun w => g.a w*g.q w
    have hF := g.averagedScalarField_ae_tendsto f (g.smooth_a.continuous.mul g.continuous_q)
    have hD := g.averagedScalarField_ae_tendsto (scalarProductJet g.a g.density.jet 1)
      (g.density.fluxJet_continuous 1)
    have hq := g.sampledMarginal_price_ae_tendsto
    filter_upwards [ht,hF,hD,hq] with tx ht hF hD hq
    have hk := (Real.continuous_sqrt.tendsto _).comp (hF.mul hq)
    have hpos : 0 < Real.sqrt (f tx*g.q tx) :=
      Real.sqrt_pos.2 (mul_pos (mul_pos (g.positive_a _ _) (g.positive_q _ ⟨ht.1.le,ht.2⟩ _))
        (g.positive_q _ ⟨ht.1.le,ht.2⟩ _))
    exact (hD.add hF).div hk hpos.ne'


/-- The multiplier retains its sign, including when the averaged
scalar flux derivative is negative. -/
theorem entropySignedScalarMultiplier_measurable (g : ClassicalPeriodicScalarCurve) (n : ℕ) :
    Measurable (g.entropySignedScalarMultiplier n) := by
  let F := fun w => g.a w*g.q w
  have hf := g.averagedScalarField_measurable n F (g.smooth_a.continuous.mul g.continuous_q)
  have hd := g.averagedScalarField_measurable n (scalarProductJet g.a g.density.jet 1)
    (g.density.fluxJet_continuous 1)
  have hq : Measurable (g.sampledMarginal (n+1)) := by
    unfold sampledMarginal
    exact (finiteCellStep_parameter_measurable (g.tau (n+1)) _
      (fun i => (g.continuous_q.comp (continuous_const.prodMk continuous_fst)).measurable)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))
  exact (hd.add hf).div (Real.continuous_sqrt.measurable.comp (hf.mul hq))

theorem entropyLimitSignedScalarMultiplier_measurable (g : ClassicalPeriodicScalarCurve) :
    Measurable g.entropyLimitSignedScalarMultiplier := by
  let F := fun w => g.a w*g.q w
  have hf : Continuous F := g.smooth_a.continuous.mul g.continuous_q
  have hd := (g.density.fluxJet_continuous 1).measurable
  exact (hd.add hf.measurable).div
    (Real.continuous_sqrt.measurable.comp (hf.measurable.mul g.continuous_q.measurable))

theorem entropyLimitSignedScalarMultiplier_book (g : ClassicalPeriodicScalarCurve)
    (tx : ℝ × ℝ) (ht : tx.1 ∈ Icc 0 g.T) :
    g.entropyLimitSignedScalarMultiplier tx =
      Real.sqrt (g.a tx)*(g.qx tx/g.q tx+partialY g.a tx/g.a tx+1) := by
  have ha : 0 < g.a tx := g.positive_a tx.1 tx.2
  have hq : 0 < g.q tx := g.positive_q tx.1 ht tx.2
  unfold entropyLimitSignedScalarMultiplier
  simp only [scalarProductJet,Nat.zero_add]
  change ((partialY g.a tx*g.q tx+g.a tx*g.qx tx)+g.a tx*g.q tx) /
    Real.sqrt ((g.a tx*g.q tx)*g.q tx) = _
  rw [mul_assoc,Real.sqrt_mul ha.le,← sq,Real.sqrt_sq hq.le]
  field_simp [Real.sqrt_ne_zero'.mpr ha,hq.ne',ha.ne']
  rw [Real.sq_sqrt ha.le]
  ring

end LSV.ClassicalPeriodicScalarCurve
