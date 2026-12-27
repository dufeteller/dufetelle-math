/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationRow

/-!
# Integrating the common row bound on a price window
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

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}

variable {R : ℝ}


theorem shifted_segment (hR : R+1 ≤ S.K) (hd : d ∈ Icc 0 1) :
    Ioc (-R+d) (R+d) ⊆ Icc (-S.K) S.K :=
  fun _ hx => ⟨le_trans (by linarith [hd.1]) hx.1.le,le_trans hx.2 (by linarith [hd.2])⟩

theorem shifted_ae {p : ℝ → Prop} (hR : R+1 ≤ S.K) (hd : d ∈ Icc 0 1)
    (h : ∀ᵐ x ∂S.space, p x) : ∀ᵐ x ∂volume.restrict (Ioc (-R) R), p (x+d) := by
  have ha := (ae_restrict_iff' measurableSet_Icc).mp h
  have hb := (measurePreserving_add_right (volume : Measure ℝ) d).quasiMeasurePreserving.ae ha
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hb] with x hx he
  exact he (shifted_segment hR hd ⟨by linarith [hx.1],by linarith [hx.2]⟩)

theorem weight_shift (hR : R+1 ≤ S.K) (hp : 0 < R) (hd : d ∈ Icc 0 1)
    (ht : t ∈ Icc S.δ D.T) (hs : 0 < s)
    (hi : Integrable (fun x => U.translationWeight r s (t,x)) S.space) :
    Budget (volume.restrict (Ioc (-R) R)) (fun x => U.translationWeight r s (t,x+d))
      (U.lineWeight S r s t) := by
  have hn (x : ℝ) : 0 ≤ U.translationWeight r s (t,x) :=
    U.translationWeight_pos r hs ⟨S.start.trans_le ht.1,ht.2⟩
  have hu : IntegrableOn (fun x => U.translationWeight r s (t,x))
      (Icc (-S.K) S.K) := hi
  refine ⟨Window.shift_integrable (neg_le_self hp.le)
    (hu.mono_set (shifted_segment hR hd)),?_⟩
  rw [Window.shift (f := fun x => U.translationWeight r s (t,x)) (neg_le_self hp.le)]
  exact setIntegral_mono_set hu (ae_of_all _ hn) (ae_of_all _ (shifted_segment hR hd))

theorem row_budget (hR : R+1 ≤ S.K) (hp : 0 < R) (hB : 0 < B) (hd : Admissible r s v)
    (ht : t ∈ Icc S.δ D.T) (hs : 0 < s)
    (hi : Integrable (fun x => U.translationWeight r s (t,x)) S.space) :
    Budget (volume.restrict (Ioc (-R) R)) (U.rowBound S B r s v t)
      (3*B*(2+2*R)*U.lineWeight S r s t) := by
  have h₀ := U.weight_shift hR hp (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) ht hs hi
  simp only [add_zero] at h₀
  have h₁ := U.weight_shift hR hp hd.step ht hs hi
  have h₂ : Budget (volume.restrict (Ioc (-R) R)) (fun _ => U.lineWeight S r s t)
      (2*R*U.lineWeight S r s t) := by
    refine ⟨integrable_const _,?_⟩
    rw [setIntegral_const,volume_real_Ioc_of_le (neg_le_self hp.le),smul_eq_mul]
    exact le_of_eq (by ring)
  have he := ((h₀.add h₁).add h₂).scale (by positivity : 0 ≤ 3*B)
  exact ⟨he.integrable,he.upper.trans_eq (by ring)⟩

theorem rows (hR : R+1 ≤ S.K) (hr : 0 < r) (hs : 0 < s) (hB : 0 < B)
    (hb : ∀ z ∈ S.box, U.F.q.q z ≤ B)
    (hi : Integrable (U.translationWeight r s) S.area)
    (hc : Integrable U.variationCost S.area) (hd : Admissible r s v) :
    ∀ᵐ t ∂S.time, ∀ᵐ x ∂volume.restrict (Ioc (-R) R),
      U.rowDistance v t x ≤ U.rowBound S B r s v t x := by
  have he : v.2 ∈ Icc 0 (r*s) := by
    rcases hd with h|h
    · rw [h.1]; exact ⟨le_rfl,by positivity⟩
    exact h.2
  have hv := ae_mono (S.le_base P) (U.vertical_row hr hs he)
  filter_upwards [U.on_lines hc,hi.prod_right_ae,Measure.ae_ae_of_ae_prod hv] with t hl hj ha
  have hu : Ioc (-R) R ⊆ Icc (-S.K) S.K :=
    fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset hu ha,
    ae_restrict_of_ae_restrict_of_subset hu hl.good,shifted_ae hR hd.step hl.good] with x hx hy ax au
  exact U.row_bound hl hr hs hB (fun y hy => hb (t,y) ⟨hl.time,hy⟩) hj hd (hu hx)
    (shifted_segment hR hd.step ⟨by linarith [hx.1],by linarith [hx.2]⟩) ax au hy
end Quadratic.Construction
end
end LSV.Calibration.CIR
