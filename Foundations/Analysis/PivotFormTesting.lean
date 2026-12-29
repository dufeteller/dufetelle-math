/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotFormFlow
import Foundations.Analysis.PivotActionBalance

/-! Balance on a translated interval tested against spatial representatives of the orbit. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

open TopologicalSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : V →L[ℝ] H)
local notation "τ[" t "]" => volume.restrict (Ioc (0:ℝ) t)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "B[" t "]" => ((Lp V 2 τ[t] : Type _) →L[ℝ] (Lp Y 2 τ[t] : Type _))
local notation "Op" => (H →L[ℝ] H)

variable (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)

open InnerProductSpace
open scoped RealInnerProductSpace
/-- Moving spatial probes on a translated interval. The test only has
to identify the derivative on the spatial representative of the orbit. -/
theorem IsPivotFormFlow.balance {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F)
    {s t : ℝ} (hst : s ≤ t) (v : H) (p : ℝ → V) (b : ℝ → ℝ)
    (hp : ContinuousOn p (Icc 0 (t-s)))
    {K : ℝ} (hK : ∀ i ∈ Icc 0 (t-s), ∀ j ∈ Icc 0 (t-s),
      ‖S (p i)-S (p j)‖ ≤ K*‖i-j‖)
    (hd : ∀ r ∈ Ioo 0 (t-s), ∀ u : V, F s (s+r) v = S u →
      HasDerivAt (fun l => ⟪S u,S (p l)⟫_ℝ) (b r + a (s+r) u (p r)) r) :
    IntegrableOn b (Ioc 0 (t-s)) ∧
      ⟪F s t v,S (p (t-s))⟫_ℝ - ⟪v,S (p 0)⟫_ℝ = ∫ r in Ioc 0 (t-s), b r := by
  obtain ⟨hl,L,hL,hZ⟩ := h s t hst
  obtain ⟨R,X,hR,hF⟩ := hZ
  have he (r : ℝ) (hr : r ∈ Icc 0 (t-s)) :
      F s (s+r) v = R v (clampTimeInterval hl r) := by
    obtain ⟨_,_,hL',hZ'⟩ := h s (s+r) (le_add_of_nonneg_right hr.1)
    have hD : s+r-s ≤ t-s := by rw [add_sub_cancel_left]; exact hr.2
    have H := hR.initial_terminal hZ' hL hL' hD (ae_of_all _ fun _ => rfl) v
    rw [clampTimeInterval_apply_of_mem hl hr]
    exact H.trans (congrArg (R v) (Subtype.ext (add_sub_cancel_left s r)))
  have hx := (mem_timeContinuousImageGraph_iff hl S (R v) (X v)).mp (hR.2.1 v)
  have ho : ∀ᵐ r ∂τ[t-s], r ∈ Ioo 0 (t-s) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hb : ∀ᵐ r ∂τ[t-s], HasDerivAt (fun l => ⟪S (X v r),S (p l)⟫_ℝ)
      (b r - (-(L (X v))) r (p r)) r := by
    filter_upwards [ho,hx,hL (X v),Lp.coeFn_neg (L (X v))] with r hr hs ha hn
    rw [hn,Pi.neg_apply,ha]
    rw [show (-(a (s+r) (X v r))) (p r) = -(a (s+r) (X v r) (p r)) from rfl,sub_neg_eq_add]
    exact hd r hr _ ((he r (Ioo_subset_Icc_self hr)).trans hs)
  have hbal := hR.balance v p b hp hK hb
  rw [hF]
  exact ⟨hbal.1,hbal.2 ⟨_,hl,le_rfl⟩⟩

end DufetelleMath.Analysis
