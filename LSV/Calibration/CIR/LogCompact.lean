/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogAverage

/-!
# Local boundedness at every point of the positive-time strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

namespace Model
variable (A : Model I Q E)


theorem volume_ball (hr : 0 < r) (x : ℝ) : volume.real (ball r x) = 2*r := by
  rw [ball,volume_real_Icc,show x+r-(x-r)=2*r by ring,max_eq_left (by positivity)]

theorem bounds_mass (hr : 0 < r) (hq : Continuous q)
    (h : ∀ y ∈ ball r x, q y ∈ Icc a b) :
    localMass q r x ∈ Icc (2*r*a) (2*r*b) := by
  have hi : IntegrableOn q (ball r x) := hq.continuousOn.integrableOn_compact isCompact_Icc
  have hj (k : ℝ) : IntegrableOn (fun _ => k) (ball r x) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hu := setIntegral_mono_on (hj a) hi measurableSet_Icc (fun y hy => (h y hy).1)
  have hv := setIntegral_mono_on hi (hj b) measurableSet_Icc (fun y hy => (h y hy).2)
  rw [setIntegral_const,smul_eq_mul,volume_ball hr] at hu hv
  exact ⟨hu,hv⟩

include A

theorem local_bounds (hz : z ∈ slab I) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ w in 𝓝 z, w ∈ slab I ∧
      ∀ y ∈ ball 1 w.2, a ≤ Q (w.1,y) ∧ E (w.1,y) ≤ b := by
  obtain ⟨c,d,h1,h2,h3⟩ := exists_Icc_mem_subset_of_mem_nhds
    (A.interior.mem_nhds (show z.1 ∈ I from hz))
  let J := Icc c d ×ˢ ball 2 z.2
  have hc : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hm : J ⊆ slab I := fun _ h => h3 h.1
  have hn : J.Nonempty := ⟨z,h1,by simp [mem_ball]⟩
  obtain ⟨u,hu,hl⟩ := hc.exists_isMinOn hn (A.qc.mono hm)
  obtain ⟨v,hv,hh⟩ := hc.exists_isMaxOn hn (A.ec.mono hm)
  refine ⟨Q u,A.pos _ (hm hu),E v,A.cost_pos (hm hv),?_⟩
  have hs : ball 1 z.2 ∈ 𝓝 z.2 := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [continuous_fst.continuousAt h2,continuous_snd.continuousAt hs] with w hw hw'
  refine ⟨h3 hw,fun y hy => ?_⟩
  have hy' : (w.1,y) ∈ J := by
    refine ⟨hw,?_⟩
    change w.2 ∈ ball 1 z.2 at hw'
    exact ⟨by linarith [hw'.1,hy.1],by linarith [hw'.2,hy.2]⟩
  exact ⟨hl hy',hh hy'⟩

theorem bounded (hz : z ∈ slab I) :
    ∃ M, ∀ᶠ w in 𝓝 z, w ∈ slab I ∧ ∀ r ∈ Ioc (0:ℝ) 1, bill r Q E w ≤ M := by
  obtain ⟨a,ha,b,hb,hh⟩ := A.local_bounds hz
  refine ⟨b/a+2*b/a,?_⟩
  filter_upwards [hh] with w hw
  obtain ⟨hw,hs⟩ := hw
  refine ⟨hw,fun r h => ?_⟩
  have hc := A.continuous (t := w.1) hw
  have hu {s : ℝ} (h : s ≤ 1) (y : ℝ) (hy : y ∈ ball s w.2) :=
    hs _ (mem_ball.mpr ((mem_ball.mp hy).trans h))
  have hg (y : ℝ) := A.dom (w.1,y) hw
  have hj := (bounds_mass (x := w.2) h.1 hc.2 (a := a) (b := b) fun y hy =>
    ⟨(hu h.2 y hy).1.trans (hg y),(hu h.2 y hy).2⟩).2
  have hh' : r/2 ≤ 1 := by linarith [h.2]
  have hk := (bounds_mass (x := w.2) (half_pos h.1) hc.1 (a := a) (b := b) fun y hy =>
    ⟨(hu hh' y hy).1,(hg y).trans (hu hh' y hy).2⟩).1
  have hf := hs w.2 (by simp [mem_ball])
  apply add_le_add (div_le_div₀ hb.le hf.2 ha hf.1)
  have hr := h.1
  exact (div_le_div₀ (by positivity) hj (by positivity) hk).trans_eq (by field_simp)

end Model

end LogApprox
end
end LSV.Calibration.CIR
