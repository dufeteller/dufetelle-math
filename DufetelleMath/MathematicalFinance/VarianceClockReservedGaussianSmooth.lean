import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import DufetelleMath.MathematicalFinance.DissipativeLampertiFlow

/-! Joint control and reserved-coordinate regularity of the variance-clock flow. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Joint differentiability in the control parameters and the reserved
Gaussian coordinate for the actual dissipative variance-clock equation.
The height and the residual additive path can vary with the parameters. -/
theorem exists_contDiff_varianceClock_reserved_flow
    {T : ℝ} (hT : 0 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u input : E → C(Icc (0 : ℝ) T,ℝ)) (q V : C(Icc (0 : ℝ) T,ℝ))
    (hV : ∀ t, 0 ≤ V t) {n : ℕ} (hn : n ≠ 0) {a : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (hu : ContDiff ℝ n u) (hInput : ContDiff ℝ n input) (hSign : ∀ z, 0 ≤ deriv a z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    ∃ X : E × ℝ → P, ContDiff ℝ n X ∧
      ∀ v g t, X (v,g) t = input v t+
        g*((∫ r in (0 : ℝ)..t.val,u v (cl r)*q (cl r))/Real.sqrt A)-
        ∫ r in (0 : ℝ)..t.val,(u v (cl r))^2*V (cl r)*a (X (v,g) (cl r)) := by
  intro P cl A
  let prim := timePrimitiveContinuousMap hT
  let J := fun p : E × ℝ => input p.1+p.2 • ((Real.sqrt A)⁻¹ • prim (u p.1*q))
  let w := fun p : E × ℝ => (u p.1)^2*V
  have hJ : ContDiff ℝ n J := by
    have hDu : ContDiff ℝ n (fun p : E × ℝ => u p.1*q) :=
      (hu.comp contDiff_fst).mul contDiff_const
    exact (hInput.comp contDiff_fst).add
      (contDiff_snd.smul ((prim.contDiff.comp hDu).const_smul _))
  have hw : ContDiff ℝ n w := ((hu.comp contDiff_fst).pow 2).mul contDiff_const
  have hw₀ (p : E × ℝ) (t : Icc (0 : ℝ) T) : 0 ≤ w p t :=
    mul_nonneg (sq_nonneg (u p.1 t)) (hV t)
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hOne : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  obtain ⟨flow,hC,hEq,_,_⟩ := exists_dissipativeLampertiFlow_continuous hT
    (fun z => ((ha.differentiable hn') z).hasDerivAt) (ha.continuous_deriv hOne)
    hSign hL hB hLip hBound
  let p : E × ℝ → P × {f : P // ∀ t, 0 ≤ f t} := fun s => (J s,⟨w s,hw₀ s⟩)
  let X := flow ∘ p
  have hX : Continuous X := hC.comp (hJ.continuous.prodMk (hw.continuous.subtype_mk _))
  have he (s : E × ℝ) (t : Icc (0 : ℝ) T) :
      X s t = J s t-∫ r in (0 : ℝ)..t.val,w s (cl r)*a (X s (cl r)) := hEq (p s) t
  refine ⟨X,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    exact contDiffAt_lampertiIntegralFlow_of_equation hT J w X s hn ha hJ.contDiffAt hw.contDiffAt
      hX.continuousAt (Eventually.of_forall he)
  · intro v g t
    rw [he]
    change input v t+g*((Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..t.val,u v (cl r)*q (cl r)))-_ = _
    congr 2
    simp only [div_eq_mul_inv]
    ring

end DufetelleMath.MathematicalFinance
