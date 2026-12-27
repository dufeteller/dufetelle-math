/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTransfer
import LSV.Calibration.CIR.DynamicAbsorb
import LSV.Calibration.CIR.DynamicDispersion

/-!
# Uniform energy from localized flux estimates and the weak transfer identity
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}

namespace Tuning
variable (S : Tuning p w ξ)


/-- The inputs to summation for a single approximating law. The common
field v is the scaled inverse power of the conditional truncated moment. -/
structure LayerData (μ : Measure Ω) (K N A : ℝ) (v : Ω → ℝ) where
  I : ℕ → Finset ℕ
  term : ℕ → ℕ → ℝ
  telescope : Tendsto (fun n => ∑ j ∈ Finset.range n, ∑ i ∈ I j, term j i) atTop (𝓝 A)
  fields : ∀ j, ∀ i ∈ I j,
    ∃ D F R f u : Ω → ℝ, S.Estimates μ K (1+|log (radius j)|) N
      (radius j) (radius i)⁻¹ D F R f u v ∧
    ∀ l ∈ Ioc (0:ℝ) 1, ∃ T X e : Ω → ℝ, S.Split μ K l T X e ∧
      Transfer μ K (1+|log (radius j)|) (term j i) l D F R T X e ∧
      AEStronglyMeasurable (fun z => T z*D z) μ ∧
      AEStronglyMeasurable (fun z => X z*F z) μ ∧
      AEStronglyMeasurable (fun z => e z*R z) μ

theorem blocks_of_data (hk : 0 < K) (hn : 1 ≤ N) (d : S.LayerData μ K N A v) :
    S.Blocks (factor K) N A := by
  refine ⟨d.I,d.term,d.telescope,fun j i hi l hl => ?_⟩
  obtain ⟨D,F,R,f,u,h,h'⟩ := d.fields j i hi
  obtain ⟨T,X,e,ht,he,hm,hm',hm''⟩ := h' l hl
  exact S.transfer_bound hk (by positivity) (one_pos.trans_le hn) (radius_pos j)
    (inv_pos.mpr (radius_pos i)) hl.1 h ht he hm hm' hm''

/-- R is the regular logarithmic pairing after price integration by
parts. W bounds the squared score times the regular quotient. -/
structure Regular (p : ℝ) (μ : Measure Ω) (K N R : ℝ) : Prop where
  fields : ∃ X W G : Ω → ℝ, Budget μ X N ∧ Budget μ W (K*N^(1/p)) ∧
    AEStronglyMeasurable G μ ∧
    (∀ᵐ z ∂μ, 0 ≤ X z ∧ 0 ≤ W z ∧ G z ^ 2 ≤ X z * W z) ∧ R ≤ ∫ z, G z ∂μ

/-- Summation in §10.4. This statement isolates the analytic inputs
required from the joint evolution. It does not assume a bound on N. -/
theorem uniform_of_estimates (hp : 1 < p) (hk : 0 < K) (hl : 0 < L)
    {N A R : ℕ → ℝ} {μ : ℕ → Measure Ω} {v : ℕ → Ω → ℝ}
    (hn : ∀ k, 1 ≤ N k) (hi : ∀ k, N k ≤ L+L*(R k-A k))
    (hr : ∀ k, Regular p (μ k) K (N k) (R k))
    (hd : ∀ k, Nonempty (S.LayerData (μ k) K (N k) (A k) (v k))) :
    ∃ B, ∀ k, N k ≤ B := by
  apply S.uniform (factor_pos hk) hl hn hi _ (fun k => S.blocks_of_data hk (hn k) (hd k).some)
  intro ε he
  obtain ⟨C,hC⟩ := regular_small (Ω := Ω) hp hk he
  refine ⟨C,fun k => ?_⟩
  obtain ⟨X,W,G,hx,hw,hg,hu,h⟩ := (hr k).fields
  exact h.trans ((le_abs_self _).trans (hC (hn k) hx hw hg hu).2)

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
