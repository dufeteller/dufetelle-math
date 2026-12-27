/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FactorTesting
import LSV.Interval.PlanarExhaustion

/-!
# Removing the price test

The price drift, price diffusion and cross terms vanish by dominated
convergence. The three surviving terms involve only time, factor
drift and factor variance.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {F G : ℕ → Ω → ℝ} {a b : Ω → ℝ}

theorem DominatedLimit.sub (hf : DominatedLimit ν F a) (hg : DominatedLimit ν G b) :
    DominatedLimit ν (fun n z => F n z - G n z) (fun z => a z - b z) := by
  obtain ⟨A,hA,h₁⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨_,hA.fun_add hB,?_⟩
  filter_upwards [h₁,h₂] with z h h'
  exact ⟨fun n => (norm_sub_le _ _).trans (add_le_add (h.1 n) (h'.1 n)),h.2.sub h'.2⟩

theorem DominatedLimit.weight (hf : DominatedLimit ν F a)
    {M : ℝ} (hb : ∀ᵐ z ∂ν, ‖b z‖ ≤ M) :
    DominatedLimit ν (fun n z => b z * F n z) (fun z => b z * a z) := by
  obtain ⟨A,hA,h₁⟩ := hf
  refine ⟨_,hA.const_mul M,?_⟩
  filter_upwards [h₁,hb] with z h h'
  refine ⟨fun n => ?_,h.2.const_mul _⟩
  rw [norm_mul]
  exact mul_le_mul h' (h.1 n) (norm_nonneg _) ((norm_nonneg _).trans h')

theorem ColumnLimit.product {g : ℕ → smoothCompactTests} {x : ℝ}
    (h : ColumnLimit g x) {f : Point → ℝ} (hi : Integrable f m) :
    DominatedLimit m (fun n w => f w * g n w.2) (fun w => f w * x) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨_,hi.norm.mul_const M,ae_of_all _ fun w => ⟨fun n => ?_,(hM w.2).2.const_mul _⟩⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM w.2).1 n) (norm_nonneg _)

theorem ColumnLimit.base {g : ℕ → smoothCompactTests} {x : ℝ}
    [IsFiniteMeasure ν] (h : ColumnLimit g x) (q : Ω → ℝ × ℝ) :
    DominatedLimit ν (fun n z => g n (q z)) (fun _ => x) := by
  obtain ⟨M,hM⟩ := h
  exact ⟨_,integrable_const M,ae_of_all _ fun z => hM (q z)⟩

theorem Profile.weight {K : Set ℝ} {u : ℝ × ℝ → ℝ} (hu : Profile d K u)
    (hk : IsCompact K) {F : ℕ → Point → ℝ} {a : Point → ℝ}
    (h : DominatedLimit (d.occupation p) F a) :
    DominatedLimit (d.occupation p) (fun n w => u (Potential.ty w) * F n w)
      (fun w => u (Potential.ty w) * a w) := by
  obtain ⟨M,_,hh⟩ := hu.bound hk
  exact h.weight ((d.occupation_domain p).mono fun _ hw => hh _ hw.1 _)

namespace FactorTest
variable (J : FactorTest d)

def factorRate (w : Point) :=
  J.ut (Potential.ty w) + (J.uy (Potential.ty w) * d.b w +
    J.uyy (Potential.ty w) * (d.eta w^2/2))

theorem factor_balance [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C) :
    Balance d μ C (d.occupation p) (fun w => J.u (Potential.ty w)) J.factorRate := by
  obtain ⟨G,hg,hx,hy,hxx,hxy,hyy⟩ := Exhaustion.exists_columns
  have he (t : ℝ) (ht : t ∈ Icc 0 d.T) (η : ProbabilityMeasure (ℝ × ℝ)) :
      DominatedLimit (η : Measure (ℝ × ℝ)) (fun n z => J.u (t,z.2) * G n z)
        (fun z => J.u (t,z.2)) := by
    obtain ⟨M,_,hh⟩ := J.value.bound J.compact
    have hh' : ∀ᵐ z ∂(η : Measure (ℝ × ℝ)), ‖J.u (t,z.2)‖ ≤ M :=
      ae_of_all _ fun _ => hh _ ht _
    simpa only [mul_one,id_eq] using (hg.base id).weight hh'
  refine Balance.limit (fun n => J.test p (G n) h)
    (he 0 ⟨le_rfl,d.T_pos.le⟩ μ) (fun t ht => he t ht (C t)) ?_
  obtain ⟨hv,hb,hy',hc⟩ := h.coefficients
  have h₀ := J.time.weight J.compact (p := p) (hg.base Prod.snd)
  have h₁ := J.value.weight J.compact ((((hy.product hb).add
    (hyy.product (hy'.div_const 2))).add
      ((hxx.product (hv.div_const 2)).sub (hx.product (hv.div_const 2)))).add (hxy.product hc))
  have h₂ := J.first.weight J.compact (((hg.product hb).add (hy.product hy')).add (hx.product hc))
  have h₃ := J.second.weight J.compact (hg.product (hy'.div_const 2))
  have hh := h₀.add ((h₁.add h₂).add h₃)
  simp only [mul_zero,mul_one,zero_add,add_zero,sub_zero] at hh
  exact hh

end FactorTest
end
end LSV.Interval
