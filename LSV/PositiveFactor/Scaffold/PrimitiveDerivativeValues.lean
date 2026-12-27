/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.MeasurableDirectionalRep

/-! construct the weighted derivative representatives and their
exact regularized formulas. The bounds hold everywhere after clipping;
weak identities still require the local-AC/Fubini step. -/
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

/-- The uniform envelope of the three weighted physical derivatives. -/
def PositiveParameters.derivativeEnvelope (P : PositiveParameters) (z : ℝ) : ℝ :=
  P.L*(1+Real.exp (P.d*z))

theorem PositiveParameters.derivativeEnvelope_nonneg (P : PositiveParameters) (z : ℝ) :
    0 ≤ P.derivativeEnvelope z := mul_nonneg P.L_nonneg (by positivity)

/-- Construct the Borel representative directly in log coordinates from
physical difference quotients. The clipping is inactive at points
satisfying the book's derivative inequality. -/
theorem positive_weighted_section_rep {U : Type*} [MeasurableSpace U]
    (P : PositiveParameters) (f : U × ℝ → ℝ) (hf : Measurable f) :
    ∃ G : U × ℝ → ℝ, Measurable G ∧
      (∀ u, |G u| ≤ P.derivativeEnvelope u.2) ∧
      ∀ u d, HasDerivAt (fun y => f (u.1,y)) d (Real.exp u.2) →
        |Real.exp u.2*d| ≤ P.derivativeEnvelope u.2 → G u = Real.exp u.2*d := by
  obtain ⟨D,hDm,hD⟩ := positive_borel_section_derivative f hf
  let W := fun u : U × ℝ => P.derivativeEnvelope u.2
  let g := fun u : U × ℝ => Real.exp u.2*D (u.1,Real.exp u.2)
  let G := fun u => positiveClipDerivative (W u) (g u)
  have hW : Measurable W := by unfold W PositiveParameters.derivativeEnvelope; fun_prop
  have hg : Measurable g := measurable_snd.exp.mul (hDm.comp (measurable_fst.prodMk measurable_snd.exp))
  refine ⟨G, (hW.neg).max (hW.min hg), fun u => positive_clip_derivative_bound _ _ (P.derivativeEnvelope_nonneg _), ?_⟩
  intro u d hd hb
  have he := hD (u.1,Real.exp u.2) d hd
  change positiveClipDerivative (W u) (Real.exp u.2*D (u.1,Real.exp u.2)) = _
  rw [he]
  exact positive_clip_derivative_eq _ _ hb

variable {a : LocalVariance} {P : PositiveParameters}

/-- Only fields and their pointwise agreements, not weak derivative premises. -/
structure PositiveDirectionalValues (F : PositiveInput a P) where
  Sy : ℝ×ℝ → ℝ
  Ly : ℝ×ℝ → ℝ
  Ry : CoefficientSpace → ℝ
  Sy_measurable : Measurable Sy
  Ly_measurable : Measurable Ly
  Ry_measurable : Measurable Ry
  Sy_bound : ∀ u, |Sy u| ≤ P.derivativeEnvelope u.2
  Ly_bound : ∀ u, |Ly u| ≤ P.derivativeEnvelope u.2
  Ry_bound : ∀ w, |Ry w| ≤ P.derivativeEnvelope w.2.2
  Sy_agree : ∀ t z d, HasDerivAt (fun y => F.s (t,y)) d (Real.exp z) →
    |Real.exp z*d| ≤ P.derivativeEnvelope z → Sy (t,z) = Real.exp z*d
  Ly_agree : ∀ t z d, HasDerivAt (fun y => Real.log (F.v (t,y))) d (Real.exp z) →
    |Real.exp z*d| ≤ P.derivativeEnvelope z → Ly (t,z) = Real.exp z*d
  Ry_agree : ∀ t x z d, HasDerivAt (fun y => F.rho (t,(x,y))) d (Real.exp z) →
    |Real.exp z*d| ≤ P.derivativeEnvelope z → Ry (t,(x,z)) = Real.exp z*d

theorem PositiveInput.directional_values_exists (F : PositiveInput a P) :
    Nonempty (PositiveDirectionalValues F) := by
  obtain ⟨S,hSm,hSb,hSa⟩ := positive_weighted_section_rep P F.s F.s_measurable
  obtain ⟨L,hLm,hLb,hLa⟩ := positive_weighted_section_rep P (fun u => Real.log (F.v u)) F.v_measurable.log
  let f : (ℝ×ℝ)×ℝ → ℝ := fun w => F.rho (w.1.1,(w.1.2,w.2))
  have hf : Measurable f := F.rho_measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨R,hRm,hRb,hRa⟩ := positive_weighted_section_rep P f hf
  refine ⟨⟨S,L,(fun w => R ((w.1,w.2.1),w.2.2)),hSm,hLm,?_,hSb,hLb,?_,?_,?_,?_⟩⟩
  · exact hRm.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  · exact fun w => hRb ((w.1,w.2.1),w.2.2)
  · exact fun t z d hd hb => hSa (t,z) d hd hb
  · exact fun t z d hd hb => hLa (t,z) d hd hb
  · exact fun t x z d hd hb => hRa ((t,x),z) d hd hb

def PositiveInput.directionalValues (F : PositiveInput a P) : PositiveDirectionalValues F :=
  Classical.choice F.directional_values_exists

variable {F : PositiveInput a P}

def PositiveDirectionalValues.etaY (V : PositiveDirectionalValues F) (n : ℕ) (u : ℝ×ℝ) : ℝ :=
  V.Sy u/Real.sqrt (Real.exp u.2+epsilon n)-F.s (u.1,Real.exp u.2)*Real.exp u.2/
    (2*Real.sqrt (Real.exp u.2+epsilon n)^3)

def PositiveDirectionalValues.ellY (V : PositiveDirectionalValues F) (w : CoefficientSpace) : ℝ :=
  V.Ly (w.1,w.2.2)

theorem PositiveDirectionalValues.etaY_measurable (V : PositiveDirectionalValues F) (n : ℕ) :
    Measurable (V.etaY n) := by
  have hS := V.Sy_measurable
  have hs := F.s_measurable
  unfold PositiveDirectionalValues.etaY
  fun_prop

theorem PositiveDirectionalValues.ellY_measurable (V : PositiveDirectionalValues F) :
    Measurable V.ellY := V.Ly_measurable.comp (measurable_fst.prodMk measurable_snd.snd)

/-- Exact eta derivative at good physical points. -/
theorem PositiveDirectionalValues.etaY_agree (V : PositiveDirectionalValues F) (n : ℕ)
    (t z d : ℝ) (hd : HasDerivAt (fun y => F.s (t,y)) d (Real.exp z))
    (hb : |Real.exp z*d| ≤ P.derivativeEnvelope z) :
    HasDerivAt (fun u => F.logEta n (t,u)) (V.etaY n (t,z)) z := by
  unfold PositiveDirectionalValues.etaY
  rw [V.Sy_agree t z d hd hb]
  exact positive_eta_chain (fun y => F.s (t,y)) d (epsilon n) z (epsilon_pos n) hd

/-- The normalization in P3 never requires a time derivative. -/
theorem PositiveInput.logV_eq_log_sub (F : PositiveInput a P) (t : ℝ) (ht : t ∈ Icc 0 a.T) (x z : ℝ) :
    F.logV (t,(x,z)) = Real.log (F.v (t,Real.exp z))-F.c0 t := by
  unfold PositiveInput.logV PositiveInput.normalizedV
  rw [Real.log_mul (Real.exp_ne_zero _) (F.v_pos t ht _ (Real.exp_pos _)).ne',Real.log_exp]
  ring

theorem PositiveDirectionalValues.ellY_agree (V : PositiveDirectionalValues F)
    (t : ℝ) (ht : t ∈ Icc 0 a.T) (x z d : ℝ)
    (hd : HasDerivAt (fun y => Real.log (F.v (t,y))) d (Real.exp z))
    (hb : |Real.exp z*d| ≤ P.derivativeEnvelope z) :
    HasDerivAt (fun u => F.logV (t,(x,u))) (V.ellY (t,(x,z))) z := by
  unfold PositiveDirectionalValues.ellY
  rw [V.Ly_agree t z d hd hb]
  simp_rw [F.logV_eq_log_sub t ht x]
  exact (positive_log_chain _ _ _ hd).sub_const _

theorem PositiveDirectionalValues.rhoY_agree (V : PositiveDirectionalValues F)
    (t x z d : ℝ) (hd : HasDerivAt (fun y => F.rho (t,(x,y))) d (Real.exp z))
    (hb : |Real.exp z*d| ≤ P.derivativeEnvelope z) :
    HasDerivAt (fun u => F.logRho (t,(x,u))) (V.Ry (t,(x,z))) z := by
  rw [V.Ry_agree t x z d hd hb]
  exact positive_log_chain _ _ _ hd

end
end LSV.PositiveFactor.Scaffold
