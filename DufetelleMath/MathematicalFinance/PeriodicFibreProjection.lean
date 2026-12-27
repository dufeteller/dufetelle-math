/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSmoothSobolev
import DufetelleMath.MathematicalFinance.PeriodicEnergyOperator
import Foundations.MeasureTheory.L2FibreIntegral

/-! The fibre projection on periodic Sobolev spaces and on the Bochner energy graph. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev E := PeriodicRectangleL2 1 1
private abbrev H := periodicSobolevH1 1 1
private abbrev Dual := H →L[ℝ] ℝ
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)

local instance unitCellFibreProjectionProbability : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private def averageFibre : E →L[ℝ] E := Analysis.l2FibreProjection
  (μ := cellMeasure 1) (ν := cellMeasure 1)

/-- On the unit cell, an almost-everywhere representative can be averaged
by the original fibre integral. -/
theorem periodicRectangleFibreProjection_coe_of_ae {f : E} {u : ℝ × ℝ → ℝ} (hu : f =ᵐ[ν] u) :
    Analysis.l2FibreProjection f =ᵐ[ν] fun z => marginal 1 u z.1 := by
  have e : ∀ᵐ x ∂cellMeasure 1, (∫ y, f (x,y) ∂cellMeasure 1) = marginal 1 u x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu] with x hx
    rw [marginal, ← show cellMeasure (1 : ℝ) = volume.restrict (Icc 0 1) by simp [cellMeasure]]
    exact integral_congr_ae hx
  have hf := (measurePreserving_fst (μ := cellMeasure 1) (ν := cellMeasure 1)).quasiMeasurePreserving.ae_eq_comp e
  exact (Analysis.l2FibreProjection_coe f).trans hf

/-- Lift the fibre average of a smooth periodic function to both coordinates. -/
def periodicSmoothFibreAverage (u : smoothPeriodicFunctions 1 1) : smoothPeriodicFunctions 1 1 :=
  ⟨liftX (marginal 1 u.val), (smooth_marginal 1 u.val u.prop.1).comp contDiff_fst,
    periodic_liftX _ _ _ (fun x => integral_congr_ae (ae_of_all _ fun y => u.prop.2.1 y x))⟩

/-- The factor average of the lifted marginal is the original marginal. -/
theorem periodicSmoothFibreAverage_marginal (u : smoothPeriodicFunctions 1 1) :
    marginal 1 (periodicSmoothFibreAverage u).val = marginal 1 u.val := by
  funext x
  change (∫ _y in Icc (0 : ℝ) 1, marginal 1 u.val x) = marginal 1 u.val x
  simp

private def averageAmbient : (E × E × E) →L[ℝ] (E × E × E) :=
  let first := ContinuousLinearMap.fst ℝ E (E × E)
  let second := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  (averageFibre.comp first).prod ((averageFibre.comp second).prod 0)

private theorem averageAmbient_smooth (u : smoothPeriodicFunctions 1 1) :
    averageAmbient (smoothPeriodicSobolevLinearJet 1 1 u).val =
      (smoothPeriodicSobolevLinearJet 1 1 (periodicSmoothFibreAverage u)).val := by
  let w := periodicSmoothFibreAverage u
  have hX (z : ℝ × ℝ) : partialX w.val z = marginal 1 (partialX u.val) z.1 :=
    (smooth_slice_derivative_x w.val w.prop.1 z.1 z.2).unique (marginal_derivative 1 u.val u.prop.1 z.1)
  have hY (z : ℝ × ℝ) : partialY w.val z = 0 :=
    (smooth_slice_derivative_y w.val w.prop.1 z.1 z.2).unique (hasDerivAt_const z.2 (marginal 1 u.val z.1))
  let m₁ := continuous_memLp_periodicRectangle 1 1 u.prop.1.continuous
  let m₂ := continuous_memLp_periodicRectangle 1 1 (smooth_partialX u.val u.prop.1).continuous
  let n₁ := continuous_memLp_periodicRectangle 1 1 w.prop.1.continuous
  let n₂ := continuous_memLp_periodicRectangle 1 1 (smooth_partialX w.val w.prop.1).continuous
  let n₃ := continuous_memLp_periodicRectangle 1 1 (smooth_partialY w.val w.prop.1).continuous
  change (averageFibre (m₁.toLp u.val), averageFibre (m₂.toLp (partialX u.val)), (0 : E)) =
    (n₁.toLp w.val, n₂.toLp (partialX w.val), n₃.toLp (partialY w.val))
  apply Prod.ext
  · apply Lp.ext
    exact (periodicRectangleFibreProjection_coe_of_ae m₁.coeFn_toLp).trans n₁.coeFn_toLp.symm
  · apply Prod.ext
    · apply Lp.ext
      have e : (fun z => marginal 1 (partialX u.val) z.1) =ᵐ[ν] partialX w.val :=
        ae_of_all _ fun z => (hX z).symm
      exact (periodicRectangleFibreProjection_coe_of_ae m₂.coeFn_toLp).trans
        (e.trans n₂.coeFn_toLp.symm)
    · apply Lp.ext
      have e : (fun _ => 0) =ᵐ[ν] partialY w.val := ae_of_all _ fun z => (hY z).symm
      exact (Lp.coeFn_zero _ _ _).trans (e.trans n₃.coeFn_toLp.symm)

/-- The marginal average, lifted as a function independent of the factor,
extends to the periodic Sobolev graph. -/
def periodicSobolevFibreProjection : H →L[ℝ] H :=
  (averageAmbient.comp (periodicSobolevH1 1 1).subtypeL).codRestrict _ (fun u => by
    have closed : IsClosed (periodicSobolevH1 1 1 : Set (E × E × E)) := Submodule.isClosed_topologicalClosure _
    refine (denseRange_smoothPeriodicSobolevLinearJet 1 1).induction_on u
      (closed.preimage (averageAmbient.comp (periodicSobolevH1 1 1).subtypeL).continuous) (fun s => ?_)
    change averageAmbient (smoothPeriodicSobolevLinearJet 1 1 s).val ∈ periodicSobolevH1 1 1
    rw [averageAmbient_smooth]
    exact (smoothPeriodicSobolevLinearJet 1 1 (periodicSmoothFibreAverage s)).prop)

/-- On smooth periodic functions, the bounded projection is the lift of the
actual fibre integral. -/
theorem periodicSobolevFibreProjection_on_smooth (u : smoothPeriodicFunctions 1 1) :
    periodicSobolevFibreProjection (smoothPeriodicSobolevLinearJet 1 1 u) =
      smoothPeriodicSobolevLinearJet 1 1 (periodicSmoothFibreAverage u) :=
  Subtype.ext (averageAmbient_smooth u)

/-- On the unit-periodic Sobolev graph, fibre averaging commutes with the
price derivative and annihilates the factor derivative. -/
theorem periodicSobolevFibreProjection_val (u : H) :
    (periodicSobolevFibreProjection u).val =
      (Analysis.l2FibreProjection u.val.1, Analysis.l2FibreProjection u.val.2.1, 0) := rfl

/-- Averaging along the factor is a projection in the periodic H¹ space. -/
theorem periodicSobolevFibreProjection_idempotent (u : H) :
    periodicSobolevFibreProjection (periodicSobolevFibreProjection u) = periodicSobolevFibreProjection u := by
  apply Subtype.ext
  change (averageFibre (averageFibre u.val.1), averageFibre (averageFibre u.val.2.1), (0 : E)) =
    (averageFibre u.val.1, averageFibre u.val.2.1, (0 : E))
  exact Prod.ext (Analysis.l2FibreProjection_idempotent u.val.1)
    (Prod.ext (Analysis.l2FibreProjection_idempotent u.val.2.1) rfl)

/-- Smooth periodic perturbations with identically zero marginal approximate
every element of the kernel of the Sobolev fibre projection in H¹. -/
theorem mem_closure_smoothPeriodicSobolev_zero_fibre (u : H)
    (hu : periodicSobolevFibreProjection u = 0) :
    u ∈ closure (smoothPeriodicSobolevLinearJet 1 1 ''
      {w : smoothPeriodicFunctions 1 1 | marginal 1 w.val = 0}) := by
  let j := smoothPeriodicSobolevLinearJet 1 1
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - periodicSobolevFibreProjection
  have hQ : Q u = u := by change u - periodicSobolevFibreProjection u = u; rw [hu, sub_zero]
  have hd := Q.continuous.range_subset_closure_image_dense
    (denseRange_smoothPeriodicSobolevLinearJet 1 1)
  have hImage : Q '' range j ⊆ j '' {w : smoothPeriodicFunctions 1 1 | marginal 1 w.val = 0} := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    let avg := periodicSmoothFibreAverage w
    refine ⟨w - avg, ?_, ?_⟩
    · funext x
      change (∫ y in Icc (0 : ℝ) 1, w.val (x,y) - avg.val (x,y)) = 0
      rw [integral_sub]
      · change marginal 1 w.val x - marginal 1 avg.val x = 0
        rw [periodicSmoothFibreAverage_marginal, sub_self]
      · exact (w.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      · exact (avg.prop.1.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    · rw [map_sub]
      change j w - j avg = j w - periodicSobolevFibreProjection (j w)
      rw [periodicSobolevFibreProjection_on_smooth]
  exact closure_mono hImage (hd ⟨u, hQ⟩)

/-- A quadratic estimate for the weighted form on smooth perturbations
with zero marginal extends to the whole kernel of the Sobolev projection.
Both gradient coordinates and the weighted dual pairing converge in the
Sobolev graph norm. -/
theorem periodicSobolev_zero_fibre_energy_of_smooth (A : H →L[ℝ] Dual) (S : H →L[ℝ] H)
    (γ K : ℝ)
    (hcore : ∀ w : smoothPeriodicFunctions 1 1, marginal 1 w.val = 0 →
      let u := smoothPeriodicSobolevLinearJet 1 1 w
      γ * (‖u.val.2.1‖ ^ 2 + ‖u.val.2.2‖ ^ 2) ≤ A u (S u) + K * ‖u.val.1‖ ^ 2)
    (u : H) (hu : periodicSobolevFibreProjection u = 0) :
    γ * (‖u.val.2.1‖ ^ 2 + ‖u.val.2.2‖ ^ 2) ≤ A u (S u) + K * ‖u.val.1‖ ^ 2 := by
  let value := fun x : H => x.val.1
  let dx := fun x : H => x.val.2.1
  let dy := fun x : H => x.val.2.2
  let grad (x : H) := γ * (‖dx x‖ ^ 2 + ‖dy x‖ ^ 2)
  let energy (x : H) := A x (S x) + K * ‖value x‖ ^ 2
  have cValue : Continuous value := continuous_subtype_val.fst
  have cDx : Continuous dx := continuous_subtype_val.snd.fst
  have cDy : Continuous dy := continuous_subtype_val.snd.snd
  have cGrad : Continuous grad := continuous_const.mul ((cDx.norm.pow 2).add (cDy.norm.pow 2))
  have cEnergy : Continuous energy := (A.continuous.clm_apply S.continuous).add
    (continuous_const.mul (cValue.norm.pow 2))
  have closed : IsClosed {x | grad x ≤ energy x} := isClosed_le cGrad cEnergy
  have smooth : smoothPeriodicSobolevLinearJet 1 1 ''
      {w : smoothPeriodicFunctions 1 1 | marginal 1 w.val = 0} ⊆ {x | grad x ≤ energy x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact hcore w hw
  exact closure_minimal smooth closed (mem_closure_smoothPeriodicSobolev_zero_fibre u hu)

/-- The periodic H¹ projection is contractive in the Sobolev graph norm. -/
theorem norm_periodicSobolevFibreProjection_le_one : ‖periodicSobolevFibreProjection‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have norm_avg (v : E) : ‖averageFibre v‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖averageFibre‖ * ‖v‖ := averageFibre.le_opNorm _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right Analysis.norm_l2FibreProjection_le_one (norm_nonneg _)
      _ = _ := one_mul _
  change ‖(periodicSobolevFibreProjection u).val‖ ≤ ‖u.val‖
  change max ‖averageFibre u.val.1‖ (max ‖averageFibre u.val.2.1‖ ‖(0 : E)‖) ≤
    max ‖u.val.1‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
  exact max_le_max (norm_avg _) (max_le_max (norm_avg _) (by rw [norm_zero]; exact norm_nonneg _))

/-- On the Sobolev dual, project by precomposing a functional with the
spatial fibre average. -/
def periodicSobolevFibreDualProjection : periodicSobolevHminusOne 1 1 →L[ℝ] periodicSobolevHminusOne 1 1 :=
  (ContinuousLinearMap.compL ℝ H H ℝ).flip periodicSobolevFibreProjection

@[simp]
theorem periodicSobolevFibreDualProjection_apply (f : periodicSobolevHminusOne 1 1) (u : H) :
    periodicSobolevFibreDualProjection f u = f (periodicSobolevFibreProjection u) := rfl

/-- The dual projection is idempotent because the primal projection is. -/
theorem periodicSobolevFibreDualProjection_idempotent (f : periodicSobolevHminusOne 1 1) :
    periodicSobolevFibreDualProjection (periodicSobolevFibreDualProjection f) = periodicSobolevFibreDualProjection f := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [periodicSobolevFibreDualProjection_apply, periodicSobolevFibreProjection_idempotent]

/-- The dual projection is contractive in the H⁻¹ norm. -/
theorem norm_periodicSobolevFibreDualProjection_apply_le (f : Dual) :
    ‖periodicSobolevFibreDualProjection f‖ ≤ ‖f‖ := by
  change ‖f.comp periodicSobolevFibreProjection‖ ≤ ‖f‖
  calc
    _ ≤ ‖f‖ * ‖periodicSobolevFibreProjection‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left norm_periodicSobolevFibreProjection_le_one (norm_nonneg f)
    _ = _ := mul_one _

/-- The physical H¹-to-H⁻¹ mass pairing intertwines the primal and dual
fibre projections. -/
theorem periodicSobolevMass_comp_periodicSobolevFibreProjection :
    (periodicSobolevMass 1 1).comp periodicSobolevFibreProjection =
      periodicSobolevFibreDualProjection.comp (periodicSobolevMass 1 1) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change periodicSobolevMass 1 1 (periodicSobolevFibreProjection u) v =
    periodicSobolevMass 1 1 u (periodicSobolevFibreProjection v)
  simp only [periodicSobolevMass_apply, periodicSobolevFibreProjection_val]
  exact Analysis.inner_l2FibreProjection_eq_inner u.val.1 v.val.1

/-- The projections on the two Bochner coordinates preserve the initial
trace and therefore act on the periodic energy graph itself. -/
def periodicEnergyFibreProjection (T : ℝ) :
    periodicEnergyGraph 1 1 T →L[ℝ] periodicEnergyGraph 1 1 T := by
  let μ := volume.restrict (Ioc 0 T)
  let _ : CompleteSpace Dual := inferInstanceAs (CompleteSpace (H →L[ℝ] ℝ))
  let B := Analysis.zeroTraceTimeGraphMap (H := H) (K := H) (E := Dual) (F := Dual) (μ := μ)
    (periodicSobolevMass 1 1) (periodicSobolevMass 1 1) 0 periodicSobolevFibreProjection
    periodicSobolevFibreDualProjection periodicSobolevMass_comp_periodicSobolevFibreProjection
  exact B

/-- The factor-marginal projection acting on the Bochner space of sources. -/
def periodicLpFibreDualProjection (T : ℝ) :
    let μ := volume.restrict (Ioc 0 T)
    Lp Dual 2 μ →L[ℝ] Lp Dual 2 μ := by
  let Q : Dual →L[ℝ] Dual := periodicSobolevFibreDualProjection
  exact Q.compLpL 2 (volume.restrict (Ioc 0 T))

set_option backward.isDefEq.respectTransparency false in
/-- The projected Bochner source is the pointwise dual projection almost
everywhere. -/
theorem periodicLpFibreDualProjection_coe (T : ℝ)
    (f : Lp Dual 2 (volume.restrict (Ioc 0 T))) :
    periodicLpFibreDualProjection T f =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => periodicSobolevFibreDualProjection (f t) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let Q : Dual →L[ℝ] Dual := periodicSobolevFibreDualProjection
  have aeQ := @ContinuousLinearMap.coeFn_compLpL ℝ Dual Dual _ 2 μ
    (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedAddCommGroup Dual))
    ℝ ℝ _ _ (inferInstanceAs (NormedSpace ℝ Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
    (RingHom.id ℝ) inferInstance inferInstance Q f
  exact aeQ

/-- The time-dependent value and derivative fields are projected separately. -/
theorem periodicEnergyFibreProjection_val (T : ℝ) (u : periodicEnergyGraph 1 1 T) :
    let μ := volume.restrict (Ioc 0 T)
    (periodicEnergyFibreProjection T u).val =
      (periodicSobolevFibreProjection.compLpL 2 μ u.val.1,
        periodicLpFibreDualProjection T u.val.2) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value coordinate of a projected energy field is the pointwise
Sobolev marginal almost everywhere. -/
theorem periodicEnergyFibreProjection_value_coe (T : ℝ) (u : periodicEnergyGraph 1 1 T) :
    (periodicEnergyFibreProjection T u).val.1 =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => periodicSobolevFibreProjection (u.val.1 t) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have aeP := @ContinuousLinearMap.coeFn_compLpL ℝ H H _ 2 μ
    (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedAddCommGroup H))
    ℝ ℝ _ _ (inferInstanceAs (NormedSpace ℝ H)) (inferInstanceAs (NormedSpace ℝ H))
    (RingHom.id ℝ) inferInstance inferInstance periodicSobolevFibreProjection u.val.1
  exact aeP

set_option backward.isDefEq.respectTransparency false in
/-- The derivative coordinate of a projected energy field is the pointwise
dual projection almost everywhere. -/
theorem periodicEnergyFibreProjection_derivative_coe (T : ℝ) (u : periodicEnergyGraph 1 1 T) :
    (periodicEnergyFibreProjection T u).val.2 =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => periodicSobolevFibreDualProjection (u.val.2 t) :=
  periodicLpFibreDualProjection_coe T u.val.2

private theorem energyGraph_eq_zero_of_value_eq_zero {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} (hT : 0 ≤ T) (J : G →L[ℝ] F)
    (u : Analysis.zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) (hu : u.val.1 = 0) : u = 0 := by
  let μ := volume.restrict (Ioc 0 T)
  have h := u.prop
  change J.compLpL 2 μ u.val.1 - Analysis.timePrimitiveLp 0 u.val.2 = 0 at h
  have hJu : J.compLpL 2 μ u.val.1 = 0 := (congrArg (J.compLpL 2 μ) hu).trans (map_zero _)
  have hw : Analysis.timePrimitiveLp 0 u.val.2 = 0 := (sub_eq_zero.mp h).symm.trans hJu
  exact Subtype.ext (Prod.ext hu (Analysis.timePrimitiveLp_eq_zero_imp_eq_zero hT u.val.2 hw))

/-- The kernel of the graph projection is characterized by the projected
spatial value alone. -/
theorem periodicEnergyFibreProjection_eq_zero_iff_value {T : ℝ} (hT : 0 ≤ T)
    (u : periodicEnergyGraph 1 1 T) :
    let μ := volume.restrict (Ioc 0 T)
    periodicEnergyFibreProjection T u = 0 ↔ periodicSobolevFibreProjection.compLpL 2 μ u.val.1 = 0 := by
  constructor
  · intro h
    exact congrArg (fun w : periodicEnergyGraph 1 1 T => w.val.1) h
  · intro h
    let _ : CompleteSpace Dual := inferInstanceAs (CompleteSpace (H →L[ℝ] ℝ))
    let J : H →L[ℝ] Dual := periodicSobolevMass 1 1
    let v := periodicEnergyFibreProjection T u
    have e := @energyGraph_eq_zero_of_value_eq_zero H Dual
      (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
      (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
      inferInstance T hT J v h
    exact e

set_option backward.isDefEq.respectTransparency false in
/-- The dual projection of a time-dependent source is contractive. -/
theorem norm_periodicLpFibreDualProjection_apply_le (T : ℝ) (F : Lp Dual 2 (volume.restrict (Ioc 0 T))) :
    ‖periodicLpFibreDualProjection T F‖ ≤ ‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [periodicLpFibreDualProjection_coe T F] with t ht
  exact (congrArg (fun f : Dual => ‖f‖) ht).le.trans (norm_periodicSobolevFibreDualProjection_apply_le (F t))

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the energy projection is the space of fields whose
factor marginal vanishes at almost every time. -/
theorem periodicEnergyFibreProjection_eq_zero_iff_ae {T : ℝ} (hT : 0 ≤ T)
    (u : periodicEnergyGraph 1 1 T) :
    periodicEnergyFibreProjection T u = 0 ↔
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), periodicSobolevFibreProjection (u.val.1 t) = 0 := by
  let U := periodicEnergyFibreProjection T u
  have aeP := periodicEnergyFibreProjection_value_coe T u
  have aeZ : (0 : Lp H 2 (volume.restrict (Ioc 0 T))) =ᵐ[volume.restrict (Ioc 0 T)] (0 : ℝ → H) := Lp.coeFn_zero H 2 (volume.restrict (Ioc 0 T))
  constructor
  · intro h
    have e : U.val.1 = 0 := congrArg (fun v : periodicEnergyGraph 1 1 T => v.val.1) h
    have vz : U.val.1 =ᵐ[volume.restrict (Ioc 0 T)] (0 : ℝ → H) := by simpa only [e] using aeZ
    exact aeP.symm.trans vz
  · intro h
    have h' : (fun t => periodicSobolevFibreProjection (u.val.1 t)) =ᵐ[volume.restrict (Ioc 0 T)] (0 : ℝ → H) := h
    have eq : U.val.1 = 0 := Lp.ext (aeP.trans (h'.trans aeZ.symm))
    exact (periodicEnergyFibreProjection_eq_zero_iff_value hT u).mpr eq

set_option backward.isDefEq.respectTransparency false in
/-- The lifted marginal projection is idempotent on the energy graph. -/
theorem periodicEnergyFibreProjection_idempotent (T : ℝ) (u : periodicEnergyGraph 1 1 T) :
    periodicEnergyFibreProjection T (periodicEnergyFibreProjection T u) = periodicEnergyFibreProjection T u := by
  let v := periodicEnergyFibreProjection T u
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [periodicEnergyFibreProjection_value_coe T v, periodicEnergyFibreProjection_value_coe T u]
      with t h₁ h₂
    exact h₁.trans ((congrArg (fun x : H => periodicSobolevFibreProjection x) h₂).trans
      ((periodicSobolevFibreProjection_idempotent (u.val.1 t)).trans h₂.symm))
  · apply Lp.ext
    filter_upwards [periodicEnergyFibreProjection_derivative_coe T v,
      periodicEnergyFibreProjection_derivative_coe T u] with t h₁ h₂
    exact h₁.trans ((congrArg (fun f : Dual => periodicSobolevFibreDualProjection f) h₂).trans
      ((periodicSobolevFibreDualProjection_idempotent (u.val.2 t)).trans h₂.symm))

end
end DufetelleMath.MathematicalFinance
