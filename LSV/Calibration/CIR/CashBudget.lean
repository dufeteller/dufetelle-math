/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Realizes
import LSV.Calibration.CIR.CashUnique

/-!
# Lifting small deterministic band errors to any coupling of the selected law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


def gap (h : F.Limit) (c : Convention D) (t : ℝ) (x z : ℝ × ℝ) :=
  ((h.cashRow c).diffusion₁ (t,x) - (h.cashRow c).diffusion₁ (t,z))^2 +
  ((h.cashRow c).diffusion₂ (t,x) - (h.cashRow c).diffusion₂ (t,z))^2

def CashBudget (h : F.Limit) (c : Convention D) : Prop :=
  ∀ δ > 0, δ < D.T → ∀ K > 0, ∀ η > 0,
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ f : Point → ℝ, Measurable f ∧
      Integrable f ((D.model P).occupation h.p) ∧
      (∫ w, f w ∂(D.model P).occupation h.p) ≤ η*ε ∧
      ∃ S : Point → Prop, (∀ᵐ w ∂(D.model P).occupation h.p, S w ∧ 0 ≤ f w) ∧
      ∀ t ∈ Icc δ D.T, ∀ x z : ℝ × ℝ, S (t,x) → S (t,z) → x.2 = z.2 →
        ‖x‖ ≤ K → ‖z‖ ≤ K → |exp x.1-exp z.1| ≤ ε →
          h.gap c t x z ≤ f (t,x) + f (t,z)

theorem WeakSolution.band (hs : h.WeakSolution L) (hb : h.CashBudget c)
    (hx : Measurable X) (hy : Measurable Y)
    (hX : HasLaw X (L : Measure (Paths D.T)) ν) (hY : HasLaw Y (L : Measure (Paths D.T)) ν)
    (hfactor : ∀ᵐ o ∂ν, ∀ t, (X o t).2 = (Y o t).2)
    (s t : Icc (0:ℝ) D.T) (hδ : 0 < s.val) {K : ℝ} (hK : 0 < K)
    (τ : Ω → Icc (0:ℝ) D.T)
    (hτX : ∀ o, τ o ≤ planarPathExit D.T D.pos.le K (X o))
    (hτY : ∀ o, τ o ≤ planarPathExit D.T D.pos.le K (Y o))
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ g : Ω × ℝ → ℝ,
      let m := ν.prod (volume.restrict (Ioc s.val t.val))
      Integrable g m ∧ (∫ w, g w ∂m) ≤ η*ε ∧ ∀ᵐ w ∂m, 0 ≤ g w ∧
        (w.2 ≤ (τ w.1).val →
          let u := scalarTimeClamp D.T D.pos.le w.2
          |exp (X w.1 u).1 - exp (Y w.1 u).1| ≤ ε →
            h.gap c u.val (X w.1 u) (Y w.1 u) ≤ g w) := by
  obtain ⟨ε,he,he',f,hf,hi,hu,S,hS,hgood⟩ :=
    hb (s.val/2) (by positivity) (by linarith [s.2.2]) K hK (η/2) (by positivity)
  let m := ν.prod (volume.restrict (Ioc s.val t.val))
  let M := ν.prod (D.model P).clock
  have hm : m ≤ M := Measure.prod_mono le_rfl (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2.1 t.2.2)) le_rfl)
  let Z (V : Ω → Paths D.T) (w : Ω × ℝ) := (w.2,observe D w.2 (V w.1))
  have pull {V : Ω → Paths D.T} (hv : Measurable V) (hl : HasLaw V (L : Measure _) ν) :
      Integrable (f ∘ Z V) m ∧ (∫ w, f (Z V w) ∂m) ≤ η/2*ε ∧
      ∀ᵐ w ∂m, S (Z V w) ∧ 0 ≤ f (Z V w) := by
    have hp : MeasurePreserving (Z V) M ((D.model P).occupation h.p) :=
      (hs.path_map hv hl).comp Measure.measurePreserving_swap
    have hj := hp.integrable_comp_of_integrable hi
    have hk : ∀ᵐ w ∂M, S (Z V w) ∧ 0 ≤ f (Z V w) := hp.quasiMeasurePreserving.ae hS
    refine ⟨hj.mono_measure hm,?_,ae_mono hm hk⟩
    refine (integral_mono_measure hm (hk.mono fun _ hw => hw.2) hj).trans ?_
    have heq := integral_map (μ := M) hp.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hp.map_eq] at heq
    exact heq.symm.trans_le hu
  obtain ⟨hiX,huX,hSX⟩ := pull hx hX
  obtain ⟨hiY,huY,hSY⟩ := pull hy hY
  refine ⟨ε,he,he'.trans (by linarith),fun w => f (Z X w) + f (Z Y w),hiX.fun_add hiY,?_,?_⟩
  · refine (integral_add hiX hiY).trans_le ?_
    exact (add_le_add huX huY).trans_eq (by ring)
  filter_upwards [hSX,hSY,Measure.quasiMeasurePreserving_fst.ae hfactor,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with w h1 h2 h3 hw
  refine ⟨add_nonneg h1.2 h2.2,fun hw' => ?_⟩
  have ht : w.2 ∈ Icc 0 D.T := ⟨hδ.le.trans hw.1.le,hw.2.trans t.2.2⟩
  let u := scalarTimeClamp D.T D.pos.le w.2
  have hv : u.val = w.2 := scalarTimeClamp_value _ _ _ ht
  change |exp (X w.1 u).1-exp (Y w.1 u).1| ≤ ε → h.gap c u.val _ _ ≤ _
  rw [hv]
  exact hgood w.2 ⟨by linarith [hw.1],ht.2⟩ _ _ h1.1 h2.1 (h3 u)
    (norm_le_of_positive_time_before_planar_exit D.pos.le ht (hδ.trans hw.1) _
      (hw'.trans (hτX _)))
    (norm_le_of_positive_time_before_planar_exit D.pos.le ht (hδ.trans hw.1) _
      (hw'.trans (hτY _)))

end Limit

end Sequence

end
end LSV.Calibration.CIR
