/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxTelescope

/-!
# The section estimate behind Lemma 4, with explicit scale-independent constants
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
namespace Flux
variable {p s ε H : ℝ} {μ : Measure ℝ} {J U V : ℝ → ℝ} {n j : ℕ}

variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ) (B : Barrier A.P A.U)


def bill (p s : ℝ) (μ : Measure ℝ) (J : ℝ → ℝ) (U V : ℕ → ℝ → ℝ) :=
  fee p s 0 * moment p μ J + 2*∑' n, fee p s n * amount p s n μ J (U n) (V n)

theorem bill_nonneg (p s : ℝ) (μ : Measure ℝ) (J : ℝ → ℝ) (U V : ℕ → ℝ → ℝ) :
    0 ≤ bill p s μ J U V :=
  add_nonneg (mul_nonneg (fee_pos _ _ _).le moment_nonneg) (mul_nonneg zero_le_two
    (tsum_nonneg fun _ => mul_nonneg (fee_pos _ _ _).le amount_nonneg))

structure Section (p s : ℝ) (μ : Measure ℝ) (J : ℝ → ℝ) (U V : ℕ → ℝ → ℝ) : Prop where
  integrable : Integrable J μ
  moment : Integrable (fun x => |J x|^p) μ
  blocks : ∀ n, Block p s n μ J (U n) (V n)
  series : Summable (fun n => fee p s n * amount p s n μ J (U n) (V n))

theorem total_nonneg : 0 ≤ total A t v B μ :=
  integral_nonneg fun _ => (A.expense_bounds _ B).1.le

def factor (p s ν : ℝ) := width p s * (2*Truncation.cap ν+5)

theorem factor_pos (p s : ℝ) {ν : ℝ} (hn : 0 < ν) : 0 < factor p s ν :=
  mul_pos (width_pos _ _) (by have := Truncation.cap_pos hn; positivity)

theorem Section.pairing {U V : ℕ → ℝ → ℝ} (h : Section p s μ J U V)
    (hp : 2 < p) (hs : 1/2+1/p < s) (hε : 0 < ε)
    (hw : A.U.mode = .plain) (hb : B.Polynomial)
    (he : Integrable (fun x => A.expense (t,v,x) B) μ) :
    |∫ x, J x * (A.horizontal t v).logM x ∂μ| ≤
      ε*factor p s A.P.ν * total A t v B μ + price p ε * bill p s μ J U V := by
  let a := ε*(2*Truncation.cap A.P.ν+5)*total A t v B μ
  have ha : 0 ≤ a := by
    have := Truncation.cap_pos A.P.positive
    have hh := total_nonneg (μ := μ) A t v B
    unfold a
    positivity
  have hh := (Block.zero s h.moment).bound A t v B hp hε hw hb h.integrable he (Or.inl rfl)
  rw [zero_amount,show reference A t v μ 0 = 0 by simp [reference],add_zero] at hh
  have hi := telescope (f := sample A t v μ J) (g := fun n => reference A t v μ (V n))
    hs ha (price_nonneg p ε) (fun _ => amount_nonneg) h.series hh
    (fun n _ hj => (h.blocks n).bound A t v B hp hε hw hb h.integrable he hj)
    (A.motion_pair_limit radius_pos radius_limit hw t v h.integrable)
  exact hi.trans_eq (by unfold a factor bill; ring)

end Flux

end
end LSV.Calibration.CIR
