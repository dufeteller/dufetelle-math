/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.GaussianFixingsRecursiveIdentification
import DufetelleMath.MathematicalFinance.VarianceClockConditionalTerminalFlow

/-! Conditional product densities for fixing paths solving the Lamperti cell equations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- If the actual grid paths solve the conditional cell equations with
independent reserves, their fixing law is the product of the measurable
Lamperti transition densities. -/
theorem exists_lamperti_fixings_conditional_density
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (ξ : Ω → E) (G X : Ω → Fin n → ℝ)
    (hξ : Measurable ξ) (hG : Measurable G) (hInd : IndepFun ξ G μ)
    (hLaw : μ.map G = Measure.pi (fun _ => gaussianReal 0 1))
    (T : ℕ → ℝ) (hT : ∀ k, 0 ≤ T k)
    (u q w input : (k : ℕ) → (E × (Fin k → ℝ)) → C(Icc (0 : ℝ) (T k),ℝ))
    (huM : ∀ k, Measurable (u k)) (hqM : ∀ k, Measurable (q k))
    (hwM : ∀ k, Measurable (w k)) (hiM : ∀ k, Measurable (input k))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z) (hCa' : Continuous a')
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ a' z ∧ a' z ≤ S)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hLip' : ∀ x y, |a' x-a' y| ≤ K*|x-y|)
    (hBound : ∀ x, |a x| ≤ B)
    (hu : ∀ k e s, lo ≤ u k e s ∧ u k e s ≤ hi) (hq : ∀ k e s, 0 ≤ q k e s)
    (hw : ∀ k e s, 0 ≤ w k e s) (hDamp : ∀ k e s, w k e s*S ≤ C*q k e s) :
    let cl := fun k => projIcc 0 (T k) (hT k)
    let A := fun k e => ∫ s in (0 : ℝ)..T k,q k e (cl k s)
    let D := fun k e (t : Icc (0 : ℝ) (T k)) =>
      (∫ s in (0 : ℝ)..t.val,u k e (cl k s)*q k e (cl k s))/Real.sqrt (A k e)
    let state := fun ω (i : Fin n) => (ξ ω,fun j : Fin i.val => X ω ⟨j.val,j.isLt.trans i.isLt⟩)
    (∀ k e, 0 < A k e) →
    (∀ᵐ ω ∂μ, ∀ i : Fin n, ∃ P : C(Icc (0 : ℝ) (T i.val),ℝ),
      X ω i = P ⟨T i.val,hT i.val,le_rfl⟩ ∧
      ∀ t, P t = input i.val (state ω i) t+G ω i*D i.val (state ω i) t-
        ∫ s in (0 : ℝ)..t.val,w i.val (state ω i) (cl i.val s)*a (P (cl i.val s))) →
    ∃ (F : E → (k : ℕ) → (Fin k → ℝ) → ℝ ≃o ℝ) (J : E → (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ)
        (p : E → (k : ℕ) → ((Fin k → ℝ) × ℝ) → ℝ≥0∞),
      (∀ e k x g, HasDerivAt (F e k x) (J e k x g) g ∧
        lo*Real.sqrt (A k (e,x))/(1+C*A k (e,x)) ≤ J e k x g ∧ J e k x g ≤ hi*Real.sqrt (A k (e,x))) ∧
      (∀ e k x y, p e k (x,y) = ENNReal.ofReal
        (gaussianTransportDensity ((F e k x).symm y) (J e k x ((F e k x).symm y)))) ∧
      μ.map (fun ω => (ξ ω,X ω)) =
        ((μ.map ξ).prod volume).withDensity
          (fun x : E × (Fin n → ℝ) => gaussianTerminalFixingsDensity (p x.1) n x.2) := by
  intro cl A D state hA hPath
  have hFamilies (k : ℕ) := exists_measurable_varianceClock_reserved_terminal_family (hT k)
    (u k) (q k) (w k) (input k) (huM k) (hqM k) (hwM k) (hiM k) hDa hCa'
    hL hK hB hC hlo hhi hSign hLip hLip' hBound (hu k) (hq k) (hw k) (hDamp k) (hA k)
  choose F J Z hZE hJ hZm hFm hJm hInvm hPm using hFamilies
  let f := fun e k x => F k (e,x)
  let j := fun e k x z => J k (e,x) z
  let p := fun e k (xy : (Fin k → ℝ) × ℝ) =>
    ENNReal.ofReal (gaussianTransportDensity ((f e k xy.1).symm xy.2) (j e k xy.1 ((f e k xy.1).symm xy.2)))
  have hRec : ∀ᵐ ω ∂μ, ∀ i : Fin n, X ω i = f (ξ ω) i.val
      (fun j => X ω ⟨j.val,j.isLt.trans i.isLt⟩) (G ω i) := by
    filter_upwards [hPath] with ω hω i
    obtain ⟨P,hP,hPE⟩ := hω i
    let inp := input i.val (state ω i)+G ω i •
      (⟨D i.val (state ω i),by
        have hm : Continuous (fun s => u i.val (state ω i) (cl i.val s)*q i.val (state ω i) (cl i.val s)) :=
          (((u i.val (state ω i)).continuous).comp continuous_projIcc).mul
            (((q i.val (state ω i)).continuous).comp continuous_projIcc)
        exact ((intervalIntegral.continuous_primitive
          (fun x y => hm.intervalIntegrable x y) 0).div_const _).comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) (T i.val),ℝ))
    have he := eq_dissipative_lamperti_paths (hT i.val) inp (w i.val (state ω i))
      P (Z i.val (state ω i) (G ω i)) hDa hCa' (fun z => (hSign z).1) (hw i.val (state ω i))
      hPE (hZE i.val (state ω i) (G ω i))
    rw [hP,he]
    exact (hJ i.val (state ω i) (G ω i)).1.symm
  have hAssoc (k : ℕ) : Measurable (fun z : E × ((Fin k → ℝ) × ℝ) => ((z.1,z.2.1),z.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨f,j,p,fun e k x g => (hJ k (e,x) g).2,fun _ _ _ _ => rfl,?_⟩
  apply map_recursively_identified_gaussian_fixings μ n ξ G X hξ hG hInd hLaw f j
    (fun e k x z => (hJ k (e,x) z).2.1) (fun e k x z => ?_)
    (fun k => (hFm k).comp (hAssoc k)) p (fun _ _ _ _ => rfl)
    (fun k => ((hPm k).comp (hAssoc k)).ennreal_ofReal) hRec
  exact (div_pos (mul_pos hlo (Real.sqrt_pos.2 (hA k (e,x))))
    (by have := mul_nonneg hC (hA k (e,x)).le; linarith)).trans_le (hJ k (e,x) z).2.2.1

end DufetelleMath.MathematicalFinance
