import Foundations.Analysis.InitialIntervalClassEvolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Initial interval restriction also preserves finite evolution derivatives. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Y" => X →L[ℝ] ℝ
local notation "μ[" T "]" => volume.restrict (Ioc 0 T)
local notation "S[" T "]" => (Lp (X →L[ℝ] Y) ⊤ μ[T] : Type _)
local notation "B[" T "]" => (Lp Y 2 μ[T] : Type _)
local notation "G[" T "," J "]" => (zeroTraceTimeGraph (μ := μ[T]) J 0 : Type _)

/-- Matching spatial forms on the shorter interval make all finite
parameter jets of the short solution the restrictions of the long jets. -/
theorem zeroTraceEvolutionOfClass_priceJet_initialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T)
    (J : X →L[ℝ] Y) (a : ℝ → S[T]) (b : ℝ → S[τ]) (f : ℝ → B[T])
    (hab : ∀ d, (a d : ℝ → X →L[ℝ] Y) =ᵐ[μ[τ]] b d)
    (hT : ∀ d, (zeroTraceEvolutionOfClass J (a d)).IsInvertible)
    (hτ : ∀ d, (zeroTraceEvolutionOfClass J (b d)).IsInvertible)
    (n : ℕ) {d : ℝ}
    (hu : ContDiffAt ℝ n (fun x => (zeroTraceEvolutionOfClass J (a x)).inverse (f x)) d) :
    let u (x : ℝ) : G[T,J] := (zeroTraceEvolutionOfClass J (a x)).inverse (f x)
    let v (x : ℝ) : G[τ,J] := (zeroTraceEvolutionOfClass J (b x)).inverse (initialIntervalLpRestriction Y hτT (f x))
    iteratedDeriv n v d = zeroTraceInitialIntervalRestriction hτT J (iteratedDeriv n u d) ∧
      ‖iteratedDeriv n v d‖ ≤ ‖iteratedDeriv n u d‖ := by
  intro u v
  let R := zeroTraceInitialIntervalRestriction hτT J
  have he : v = R ∘ u := by
    funext x
    exact (DFunLike.congr_fun
      (zeroTraceEvolutionOfClass_inverse_initialIntervalRestriction hτT J (a x) (b x) (hab x) (hT x) (hτ x))
      (f x)).symm
  have hf : iteratedDeriv n v d = R (iteratedDeriv n u d) := by
    rw [he]
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [R.iteratedFDeriv_comp_left hu (show (n : ℕ∞ω) ≤ n from le_rfl)]
    rfl
  refine ⟨hf,?_⟩
  rw [hf]
  exact norm_zeroTraceInitialIntervalRestriction_apply_le hτT J (iteratedDeriv n u d)

end DufetelleMath.Analysis
