/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates.QuotientStability
import LSV.Calibration.FluxEstimates.RegularisationResults

open MeasureTheory Filter
open scoped ENNReal

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The factor integral of the original density. -/
def fluxMarginal (ν : Measure Y) (p : X × Y → ℝ) (x : X) : ℝ :=
  ∫ y, p (x,y) ∂ν

/-- Literal weighted-marginal quotient with a positive completion. -/
def fluxConditionalMoment (ν : Measure Y) (p v : X × Y → ℝ) (x : X) : ℝ :=
  let q := fluxMarginal ν p x
  let A := ∫ y, v (x,y) * p (x,y) ∂ν
  if 0 < q ∧ 0 < A then A / q else 1

/-- The same expression covers exact calibration at ε=0 and
denominator regularisation at ε>0. -/
def denominatorFlux (ν : Measure Y) (p v : X × Y → ℝ) (ε : ℝ) (u : X × Y) : ℝ :=
  v u * p u / (fluxConditionalMoment ν p v u.1 + ε)

private theorem denominatorFlux_data (P : DensityData μ ν)
    (ε : ℝ) (u : X × Y) :
    denominatorFlux ν P.p P.v ε u = P.f u / (P.M u.1 + ε) := rfl

private theorem fluxMarginal_data (P : DensityData μ ν) (x : X) :
    fluxMarginal ν P.p x = P.q x := rfl

theorem fluxMarginal_congr {p q : X × Y → ℝ} (h : p =ᵐ[μ.prod ν] q) :
    fluxMarginal ν p =ᵐ[μ] fluxMarginal ν q :=
  (Measure.ae_ae_of_ae_prod h).mono (fun _ hx => integral_congr_ae hx)

theorem fluxConditionalMoment_congr {p q v w : X × Y → ℝ}
    (hp : p =ᵐ[μ.prod ν] q) (hv : v =ᵐ[μ.prod ν] w) :
    fluxConditionalMoment ν p v =ᵐ[μ] fluxConditionalMoment ν q w := by
  filter_upwards [fluxMarginal_congr hp, Measure.ae_ae_of_ae_prod (hv.mul hp)] with x hx hA
  have he : (∫ y, v (x,y) * p (x,y) ∂ν) = ∫ y, w (x,y) * q (x,y) ∂ν :=
    integral_congr_ae hA
  simp only [fluxConditionalMoment, hx, he]

theorem denominatorFlux_congr {p q v w : X × Y → ℝ}
    (hp : p =ᵐ[μ.prod ν] q) (hv : v =ᵐ[μ.prod ν] w) (ε : ℝ) :
    denominatorFlux ν p v ε =ᵐ[μ.prod ν] denominatorFlux ν q w ε := by
  have hm := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (fluxConditionalMoment_congr hp hv)
  filter_upwards [hp, hv, hm] with u hu hv' hM
  simp only [denominatorFlux, hu, hv', hM]

/-- Select admissible Borel representatives from the primitive hypotheses.
The finiteness of the weighted numerator is only required on the factor
fibres where the marginal is positive. -/
theorem densityData_of_ae (p v : X × Y → ℝ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ u ∂μ.prod ν, 0 ≤ p u)
    (hvm : AEMeasurable v (μ.prod ν)) (hv : ∀ᵐ u ∂μ.prod ν, 0 < v u)
    (hfin : ∀ᵐ x ∂μ, 0 < fluxMarginal ν p x →
      Integrable (fun y => v (x,y) * p (x,y)) ν) :
    ∃ P : DensityData μ ν, p =ᵐ[μ.prod ν] P.p ∧ v =ᵐ[μ.prod ν] P.v := by
  let hpm := hp.aestronglyMeasurable.aemeasurable
  let P := fun u => max 0 (hpm.mk p u)
  let V := fun u => if 0 < hvm.mk v u then hvm.mk v u else 1
  have hpP : p =ᵐ[μ.prod ν] P := by
    filter_upwards [hpm.ae_eq_mk, hp0] with u hu hu0
    simp only [P, ← hu, max_eq_right hu0]
  have hvV : v =ᵐ[μ.prod ν] V := by
    filter_upwards [hvm.ae_eq_mk, hv] with u hu hu0
    simp only [V, ← hu, ite_eq_left hu0]
  have hVm : Measurable V := Measurable.ite
    (measurableSet_lt measurable_const hvm.measurable_mk) hvm.measurable_mk measurable_const
  have hV0 (u : X × Y) : 0 < V u := by
    dsimp only [V]
    split <;> first | assumption | norm_num
  have hfin' : ∀ᵐ x ∂μ, 0 < fluxMarginal ν P x →
      Integrable (fun y => V (x,y) * P (x,y)) ν := by
    filter_upwards [hfin, fluxMarginal_congr hpP, Measure.ae_ae_of_ae_prod (hvV.mul hpP)]
      with x hx hq hA
    intro hq'
    exact (hx (hq.symm ▸ hq')).congr hA
  exact ⟨{
    p := P
    v := V
    mp := measurable_const.max hpm.measurable_mk
    mv := hVm
    ip := hp.congr hpP
    p0 := fun _ => le_max_left _ _
    vpos := hV0
    section_integrable := hfin'
  },hpP,hvV⟩

private theorem inverseBudget_congr {p q v w : X × Y → ℝ} (β : ℝ)
    (hp : p =ᵐ[μ.prod ν] q) (hv : v =ᵐ[μ.prod ν] w) :
    (fun z => v z ^ (-β) * p z) =ᵐ[μ.prod ν] fun z => w z ^ (-β) * q z := by
  filter_upwards [hp,hv] with z hz hz'
  rw [hz,hz']

/-- Theorem 16.1 for the given representatives, with local weighted fibre
integrability and only a globally integrable difference of the numerators. -/
theorem calibrated_flux_quotient_stability_ae
    (p q v w : X × Y → ℝ) (β : ℝ) (hβ : 0 < β)
    (hp : Integrable p (μ.prod ν)) (hq : Integrable q (μ.prod ν))
    (hp0 : ∀ᵐ u ∂μ.prod ν, 0 ≤ p u) (hq0 : ∀ᵐ u ∂μ.prod ν, 0 ≤ q u)
    (hvm : AEMeasurable v (μ.prod ν)) (hwm : AEMeasurable w (μ.prod ν))
    (hv0 : ∀ᵐ u ∂μ.prod ν, 0 < v u) (hw0 : ∀ᵐ u ∂μ.prod ν, 0 < w u)
    (hf : ∀ᵐ x ∂μ, 0 < fluxMarginal ν p x → Integrable (fun y => v (x,y) * p (x,y)) ν)
    (hg : ∀ᵐ x ∂μ, 0 < fluxMarginal ν q x → Integrable (fun y => w (x,y) * q (x,y)) ν)
    (hB : Integrable (fun u => v u ^ (-β) * p u) (μ.prod ν))
    (hd : Integrable (fun u => v u * p u - w u * q u) (μ.prod ν)) :
    (∫ u, |denominatorFlux ν p v 0 u - denominatorFlux ν q w 0 u| ∂μ.prod ν) ≤
      (∫ x, |fluxMarginal ν p x - fluxMarginal ν q x| ∂μ) +
        2 * (∫ u, v u ^ (-β) * p u ∂μ.prod ν) ^ (1 / (1 + β)) *
          (∫ u, |v u * p u - w u * q u| ∂μ.prod ν) ^ (β / (1 + β)) := by
  obtain ⟨P,hpP,hvP⟩ := densityData_of_ae p v hp hp0 hvm hv0 hf
  obtain ⟨Q,hqQ,hwQ⟩ := densityData_of_ae q w hq hq0 hwm hw0 hg
  have hB' := inverseBudget_congr β hpP hvP
  have hd' := (hvP.mul hpP).sub (hwQ.mul hqQ)
  have he := (denominatorFlux_congr hpP hvP 0).sub (denominatorFlux_congr hqQ hwQ 0)
  have hbase := (fluxMarginal_congr hpP).sub (fluxMarginal_congr hqQ)
  have he' : (fun u => |denominatorFlux ν p v 0 u - denominatorFlux ν q w 0 u|) =ᵐ[μ.prod ν]
      fun u => |denominatorFlux ν P.p P.v 0 u - denominatorFlux ν Q.p Q.v 0 u| :=
    he.fun_comp abs
  have hb' : (fun x => |fluxMarginal ν p x - fluxMarginal ν q x|) =ᵐ[μ]
      fun x => |fluxMarginal ν P.p x - fluxMarginal ν Q.p x| := hbase.fun_comp abs
  have hdiff : (fun u => |v u * p u - w u * q u|) =ᵐ[μ.prod ν]
      fun u => |P.v u * P.p u - Q.v u * Q.p u| := hd'.fun_comp abs
  rw [integral_congr_ae he', integral_congr_ae hb', integral_congr_ae hB', integral_congr_ae hdiff]
  simp only [denominatorFlux_data, fluxMarginal_data, add_zero]
  exact calibrated_flux_quotient_stability P Q β hβ (hB.congr hB') (hd.congr hd')

/-- The exact identity and extended-valued bound of Theorem 16.3 on
arbitrary almost-everywhere representatives. -/
theorem calibrated_regularisation_defect_ae
    (p v : X × Y → ℝ) (hp : Integrable p (μ.prod ν))
    (hp0 : ∀ᵐ u ∂μ.prod ν, 0 ≤ p u) (hvm : AEMeasurable v (μ.prod ν))
    (hv0 : ∀ᵐ u ∂μ.prod ν, 0 < v u)
    (hf : ∀ᵐ x ∂μ, 0 < fluxMarginal ν p x → Integrable (fun y => v (x,y) * p (x,y)) ν)
    (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (hs1 : s ≤ 1) :
    let defect := ∫ u, |denominatorFlux ν p v 0 u - denominatorFlux ν p v ε u| ∂μ.prod ν
    defect = (∫ x, fluxMarginal ν p x * (ε / (fluxConditionalMoment ν p v x + ε)) ∂μ) ∧
    ENNReal.ofReal defect ≤
      ENNReal.ofReal (ε ^ s) * ∫⁻ u, ENNReal.ofReal (v u ^ (-s) * p u) ∂μ.prod ν := by
  obtain ⟨P,hpP,hvP⟩ := densityData_of_ae p v hp hp0 hvm hv0 hf
  have he := (denominatorFlux_congr hpP hvP 0).sub (denominatorFlux_congr hpP hvP ε)
  have he' : (fun u => |denominatorFlux ν p v 0 u - denominatorFlux ν p v ε u|) =ᵐ[μ.prod ν]
      fun u => |denominatorFlux ν P.p P.v 0 u - denominatorFlux ν P.p P.v ε u| :=
    he.fun_comp abs
  have hq := fluxMarginal_congr hpP
  have hm := fluxConditionalMoment_congr hpP hvP
  have hmass :
      (fun x => fluxMarginal ν p x * (ε / (fluxConditionalMoment ν p v x + ε))) =ᵐ[μ]
      fun x => P.q x * (ε / (P.M x + ε)) := by
    filter_upwards [hq,hm] with x hx hx'
    rw [hx,hx']
    rfl
  dsimp only
  constructor
  · rw [integral_congr_ae he', integral_congr_ae hmass]
    simp only [denominatorFlux_data, add_zero]
    exact calibrated_regularisation_exact_defect P ε hε
  · have hb : (fun u => ENNReal.ofReal (v u ^ (-s) * p u)) =ᵐ[μ.prod ν]
        fun u => ENNReal.ofReal (P.inverseBudget s u) :=
      (inverseBudget_congr s hpP hvP).fun_comp ENNReal.ofReal
    rw [integral_congr_ae he', lintegral_congr_ae hb]
    simp only [denominatorFlux_data, add_zero]
    exact calibrated_regularisation_extended_defect P ε s hε hs hs1

end

end LSV.FluxEstimates
