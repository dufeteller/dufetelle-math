/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationBalance

/-!
# Uniformly bounded columns after multiplying by smooth cutoffs
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

open Tensor (Regular)
variable {η ψ u : ℝ → ℝ} {a b : ℝ}


theorem restrict_box : box T R = (Fisher.plane T).restrict (univ ×ˢ Icc (-R) R) := by
  simpa only [Measure.restrict_univ] using!
    (Measure.prod_restrict (μ := times T) (ν := (volume : Measure ℝ)) univ (Icc (-R) R))

theorem box_le : box T R ≤ Fisher.plane T := restrict_box ▸ Measure.restrict_le_self

structure Packet (T R : ℝ) where
  val : ℕ → Site → ℝ
  meas : ∀ n, Measurable (val n)
  bound : ∃ A : ℝ, ∀ n, ∀ᵐ z ∂box T R, ‖val n z‖ ≤ A

def Packet.atIndex (G : Packet T R) (n : ℕ) : Field T R :=
  ⟨G.val n,G.meas n,by obtain ⟨A,hA⟩ := G.bound; exact ⟨A,hA n⟩⟩

def Packet.plus (G D : Packet T R) : Packet T R where
  val n z := G.val n z + D.val n z
  meas n := (G.meas n).add (D.meas n)
  bound := by
    obtain ⟨A,hA⟩ := G.bound
    obtain ⟨B,hB⟩ := D.bound
    exact ⟨A+B,fun n => ((hA n).and (hB n)).mono fun _ hz =>
      (norm_add_le ..).trans (add_le_add hz.1 hz.2)⟩

structure Window (T R a : ℝ) where
  time : ℝ → ℝ
  space : ℝ → ℝ
  pos : 0 < a
  horizon : 0 < T
  ht : Regular time
  hx : Regular space
  st : tsupport time ⊆ Ioo a T
  sx : tsupport space ⊆ Icc (-R) R

def OnStrip (T a : ℝ) (g : ℕ → Site → ℝ) :=
  ∃ K : ℝ, ∀ n, ∀ᵐ z ∂Fisher.plane T, a ≤ z.1 → ‖g n z‖ ≤ K

def cut {g : ℕ → Site → ℝ} (mg : ∀ n, Measurable (g n)) (hg : OnStrip T a g)
    (ht : Regular η) (hs : tsupport η ⊆ Ioo a T) (hx : Regular ψ) : Packet T R where
  val n z := η z.1*ψ z.2*g n z
  meas n := ((ht.1.continuous.measurable.comp measurable_fst).mul
    (hx.1.continuous.measurable.comp measurable_snd)).mul (mg n)
  bound := by
    obtain ⟨K,hK⟩ := hg
    obtain ⟨A,hA⟩ := ht.bound
    obtain ⟨B,hB⟩ := hx.bound
    refine ⟨A*B*|K|,fun n => ?_⟩
    have ha := (norm_nonneg _).trans (hA 0)
    have hb := (norm_nonneg _).trans (hB 0)
    filter_upwards [ae_mono box_le (hK n)] with z hz
    by_cases h : z.1 ∈ tsupport η
    · simp only [norm_mul]
      exact mul_le_mul (mul_le_mul (hA _) (hB _) (norm_nonneg _) ha)
        ((hz (hs h).1.le).trans (le_abs_self K)) (norm_nonneg _) (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul,norm_zero]
      positivity

structure Controlled (a : ℝ) (E : ℕ → Equation T) : Prop where
  hU : OnStrip T a (fun n => (E n).U)
  hV : OnStrip T a (fun n => (E n).V)
  hF : OnStrip T a (fun n => (E n).F)
  hH : OnStrip T a (fun n => (E n).H)

namespace Window
variable (W : Window T R a) {E : ℕ → Equation T} (h : Controlled a E)

def mass : Packet T R := cut (fun n => (E n).mU) h.hU W.ht W.st W.hx

def diffusive : Packet T R := cut (fun n => (E n).mV) h.hV W.ht W.st W.hx

def flux : Packet T R :=
  let v : Packet T R := cut (fun n => (E n).mV) h.hV W.ht W.st W.hx.slope
  (cut (fun n => (E n).mH) h.hH W.ht W.st W.hx).plus (v.plus v)

def source : Packet T R :=
  ((cut (fun n => (E n).mF) h.hF W.ht W.st W.hx).plus
    (cut (fun n => (E n).mH) h.hH W.ht W.st W.hx.slope)).plus
    ((cut (fun n => (E n).mV) h.hV W.ht W.st W.hx.slope.slope).plus
    (cut (fun n => (E n).mU) h.hU W.ht.slope (tsupport_deriv_subset.trans W.st) W.hx))

def columns (n : ℕ) : Columns T R :=
  ⟨(W.source h).atIndex n,(W.flux h).atIndex n,(W.diffusive h).atIndex n⟩

end Window


end Compensation

end
end LSV.Calibration.CIR
