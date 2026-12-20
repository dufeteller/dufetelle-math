import DufetelleMath.MathematicalFinance.CIRLocalClassInverse
import Foundations.Analysis.CompactTimePathRestriction

/-! A frozen physical CIR form is unchanged on every initial subinterval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalInitialIntervalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalInitialIntervalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Θ" n => Icc (0 : ℝ) n
local notation "τ" n => volume.restrict (Ioc (0 : ℝ) n)

/-- The actual local Bochner form class restricts to the class assembled
from the same six physical paths on the shorter interval. -/
theorem cirLocalBochnerForm_ae_initialIntervalRestriction (ht : 0 ≤ t) (htT : t ≤ T)
    (a b c L σ q : C(Θ T,B)) :
    let inl : C(Θ t,Θ T) := ⟨fun s => ⟨s,s.prop.1,s.prop.2.trans htT⟩,continuous_subtype_val.subtype_mk _⟩
    let full := boundedBochnerTimePath (ht.trans htT)
    let short (f : C(Θ T,B)) := boundedBochnerTimePath ht (f.comp inl)
    cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (full a) (full b) (full c) (full L) (full σ) (full q) 0
      =ᵐ[τ t] cirBochnerTranslatedSpatialForm hν hr ξ j heavy false
        (short a) (short b) (short c) (short L) (short σ) (short q) 0 := by
  intro inl full short
  have hm : (τ t) ≤ (τ T) := Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl
  have hfull := ae_mono hm (cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy false
    (full a) (full b) (full c) (full L) (full σ) (full q) 0)
  have hshort := cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy false
    (short a) (short b) (short c) (short L) (short σ) (short q) 0
  have h (f : C(Θ T,B)) : full f =ᵐ[τ t] short f := boundedBochnerTimePath_ae_initialIntervalRestriction ht htT f
  filter_upwards [hfull,hshort,h a,h b,h c,h L,h σ,h q] with s hF hS ha hb hc hL hσ hq
  have eqForm : cirLocalSpatialForm hν hr ξ j heavy (full a s) (full b s) (full c s) (full L s) (full σ s) (full q s) =
      cirLocalSpatialForm hν hr ξ j heavy (short a s) (short b s) (short c s) (short L s) (short σ s) (short q s) := by
    rw [ha,hb,hc,hL,hσ,hq]
  have heF : cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (full a) (full b) (full c) (full L) (full σ) (full q) 0 s =
      cirLocalSpatialForm hν hr ξ j heavy (full a s) (full b s) (full c s) (full L s) (full σ s) (full q s) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using hF
  have heS : cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (short a) (short b) (short c) (short L) (short σ) (short q) 0 s =
      cirLocalSpatialForm hν hr ξ j heavy (short a s) (short b s) (short c s) (short L s) (short σ s) (short q s) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using hS
  exact heF.trans (eqForm.trans heS.symm)

end DufetelleMath.MathematicalFinance
