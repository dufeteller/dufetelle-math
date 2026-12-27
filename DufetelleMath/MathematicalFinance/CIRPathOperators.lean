/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRContinuousPhysicalLaw

/-! Continuous laws selected by the positive pricing operators. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "I₀" => Icc (0 : ℝ) T₀
local notation "cl" => clampTimeInterval hT

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "start" => (⟨0,le_rfl,hT⟩ : Θ)
local notation "law[" Q "," t "]" => cirPriceGammaLaw ν rate (Q (t : Θ).val)

/-- The pricing propagators are realized by a continuous law. The increments,
reference products and time selection are those used in the interval steps. -/
def HasCIRPathOperators (a : ℝ) (Q : Path) (q c r : I₀ → ℝ → ℝ) (ι : Θ → I₀)
    (w p : Θ → ℝ → ℝ) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ Z : ℝ → ℝ → Op,
    (∀ s t, s ≤ t → IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
      (fun t => w (cl t)) (fun t => deriv (w (cl t))) (fun t => p (cl t)) s t (Z s t)) ∧
    IsCIRPricingEvolution T ξ Q (fun t x => a*(1+w (cl t) x))
      (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) Z ∧
    ∃ (K : Θ → Θ → Kernel State State) (R : Measure Traj),
      let P := R.map (fun f : Traj => (f : Θ → State))
      IsL2KernelFlow (fun t : Θ => law[Q,t]) (fun s t => Z s.val t.val) K ∧
      IsProbabilityMeasure R ∧
      HasTransitionLaw (fun t => K start t ∘ₘ law[Q,start]) K P ∧
      P.map (fun ω => ω start) = cirPriceGammaLaw ν rate (Q 0) ∧
      (∀ t : Θ, P.map (fun ω => ω t) ≪ law[Q,t]) ∧ HasCIRHistoryEvolution Q Z P ∧
      HasCIRHistoryGenerator ν rate ξ hT (fun t x => a*(1+w (cl t) x))
        (fun t x => c (ι (cl t)) x*(1+p (cl t) x)) P

private theorem abs_one_mul_le {x y U V : ℝ} (hx : |x| ≤ U) (hy : |y| ≤ V) :
    |x*(1+y)| ≤ U * (1+V) := by
  rw [abs_mul]
  have hu := (abs_nonneg _).trans hx
  refine mul_le_mul hx ?_ (abs_nonneg _) hu
  exact (abs_add_le ..).trans (by simpa only [abs_one] using add_le_add_right hy 1)

theorem HasCIRPricingOperators.paths {a : ℝ} {Q : Path} {q c r : I₀ → ℝ → ℝ}
    {ι : Θ → I₀} {w p : Θ → ℝ → ℝ}
    (ht : 0 < T) (hq : IsCIRRegularReference ν rate T Q)
    (hc : ∀ s, Continuous (c (ι s))) (bc : ∃ V : ℝ, ∀ s x, |c (ι s) x| ≤ V)
    (hw : ∀ s, Continuous (w s)) (bw : ∃ V : ℝ, ∀ s x, |w s x| ≤ V)
    (hp : ∀ s, Continuous (p s)) (bp : ∃ V : ℝ, ∀ s x, |p s x| ≤ V)
    (h : HasCIRPricingOperators hν hr hT ξ a Q q c r ι w p) :
    HasCIRPathOperators hν hr hT ξ a Q q c r ι w p := by
  obtain ⟨U,hu⟩ := bw
  obtain ⟨V,hv⟩ := bp
  obtain ⟨W,hw'⟩ := bc
  obtain ⟨Z,hZ,he⟩ := h
  refine ⟨Z,hZ,he,?_⟩
  refine he.continuousPathLaw hν hr ht hq (N := max (|a| * (1+U)) (W*(1+V))) ?_
  intro t _
  exact ⟨continuous_const.mul (continuous_const.add (hw _)), (hc _).mul (continuous_const.add (hp _)),
    fun x => (abs_one_mul_le le_rfl (hu _ x)).trans (le_max_left _ _),
    fun x => (abs_one_mul_le (hw' _ x) (hv _ x)).trans (le_max_right _ _)⟩

end DufetelleMath.MathematicalFinance
