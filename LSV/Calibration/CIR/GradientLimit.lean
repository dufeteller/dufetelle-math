/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootLimit

/-!
# Weak limits of both spatial derivatives with the full time and boundary weights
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


theorem gradient_limit_of_spend (i : Axis) {K : ℝ} (hk : 0 < K)
    (hs : ∀ n, (∫ t in Ioc 0 D.T, F.spend (L.σ n) t) ≤ K) :
    let a := i.weight P F.q.q F.m F.U.mode
    ∃ G : Cylinder → ℝ, Measurable G ∧
      Integrable (fun z => a z*G z^2) (D.model P).cylinder ∧
      (∫ z, a z*G z^2 ∂(D.model P).cylinder) ≤ K ∧
      ∀ f : Cylinder → ℝ, Interior D f →
        (∀ n, Integrable (fun z => F.gradient (L.σ n) i z * f z) (D.model P).cylinder) ∧
        Integrable (fun z => G z*f z) (D.model P).cylinder ∧
        Tendsto (fun n => ∫ z, F.gradient (L.σ n) i z*f z ∂(D.model P).cylinder)
          (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (∫ z, G z*f z ∂(D.model P).cylinder)) := by
  intro a
  obtain ⟨H,hm,hi,hb,hl⟩ := square_limit (g := fun n => F.scaled (L.σ n) i)
    hk (fun n => ⟨(F.gradient_budget _ _).1,(F.gradient_spending _ _).2.trans (hs n)⟩)
  let G (z) := H z/√(a z)
  have hp : ∀ᵐ z ∂(D.model P).cylinder, 0 < a z :=
    (ae_interior D P).mono fun _ hz => F.weight_pos i ⟨_,hz.1⟩ _ hz.2
  have he : (fun z => a z*G z^2) =ᵐ[(D.model P).cylinder] fun z => H z^2 := by
    filter_upwards [hp] with z hz
    unfold G
    rw [div_pow,sq_sqrt hz.le,mul_div_cancel₀ _ hz.ne']
  refine ⟨G,hm.div (i.weight_measurable P F.q.measurable F.m F.U.mode).sqrt,
    hi.integrable_sq.congr he.symm,(integral_congr_ae he).trans_le hb,fun f hf => ?_⟩
  let g (z) := f z/√(a z)
  have hg : MemLp g 2 (D.model P).cylinder := F.weight_square i hf
  have he₁ (n) : (fun z => F.scaled n i z*g z) =ᵐ[(D.model P).cylinder]
      fun z => F.gradient n i z*f z := by
    filter_upwards [hp] with z hz
    change √(a z)*F.gradient n i z*(f z/√(a z)) = _
    have := sqrt_pos_of_pos hz
    field_simp
  have he₂ : (fun z => H z*g z) =ᵐ[(D.model P).cylinder] fun z => G z*f z :=
    ae_of_all _ fun z => by unfold G g; ring
  refine ⟨fun n => (square_product (F.gradient_budget _ _).1 hg).congr (he₁ _),
    (square_product hi hg).congr he₂,?_⟩
  rw [← integral_congr_ae he₂]
  exact (hl g hg).congr' (Eventually.of_forall fun _ => integral_congr_ae (he₁ _))

theorem gradient_limit (i : Axis) :
    let a := i.weight P F.q.q F.m F.U.mode
    ∃ G : Cylinder → ℝ, Measurable G ∧
      Integrable (fun z => a z*G z^2) (D.model P).cylinder ∧
      (∫ z, a z*G z^2 ∂(D.model P).cylinder) ≤ F.K ∧
      ∀ f : Cylinder → ℝ, Interior D f →
        (∀ n, Integrable (fun z => F.gradient (L.σ n) i z * f z) (D.model P).cylinder) ∧
        Integrable (fun z => G z*f z) (D.model P).cylinder ∧
        Tendsto (fun n => ∫ z, F.gradient (L.σ n) i z*f z ∂(D.model P).cylinder)
          (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (∫ z, G z*f z ∂(D.model P).cylinder)) :=
  L.gradient_limit_of_spend i F.bound_pos (fun _ => (F.split_bound _ D.terminal).2.2)

end Limit

end Sequence

end
end LSV.Calibration.CIR
