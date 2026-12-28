/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

/-! Projective complexification of real normed spaces.

The norm of a tensor is the infimum of `∑ ‖zᵢ‖ ‖xᵢ‖` over its decompositions as
`∑ zᵢ ⊗ xᵢ`. The coordinate bounds identify its topology with the product topology
and give an isometric inclusion of the real space. Linear maps retain their norm.
-/

open scoped TensorProduct

noncomputable section

namespace DufetelleMath.Analysis

/-- The algebraic scalar extension from `ℝ` to `ℂ`. -/
def Complexification (E : Type*) [AddCommGroup E] [Module ℝ E] := ℂ ⊗[ℝ] E

namespace Complexification

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance : AddCommGroup (Complexification E) := inferInstanceAs (AddCommGroup (ℂ ⊗[ℝ] E))
instance : Module ℝ (Complexification E) := inferInstanceAs (Module ℝ (ℂ ⊗[ℝ] E))
instance : Module ℂ (Complexification E) := inferInstanceAs (Module ℂ (ℂ ⊗[ℝ] E))
instance : IsScalarTower ℝ ℂ (Complexification E) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (ℂ ⊗[ℝ] E))

/-- Embed a real vector in its scalar extension. -/
private def ofRealRaw : E →ₗ[ℝ] (ℂ ⊗[ℝ] E) := TensorProduct.mk ℝ ℂ E 1

private theorem ofRealRaw_apply (x : E) : ofRealRaw x = 1 ⊗ₜ[ℝ] x := rfl

private def coord (f : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] E) →ₗ[ℝ] E :=
  TensorProduct.lift (LinearMap.lsmul ℝ E ∘ₗ f)

/-- The real coordinate of a complexified vector. -/
private def reRaw : (ℂ ⊗[ℝ] E) →ₗ[ℝ] E := coord Complex.reLm

/-- The imaginary coordinate of a complexified vector. -/
private def imRaw : (ℂ ⊗[ℝ] E) →ₗ[ℝ] E := coord Complex.imLm

private theorem re_tmul (z : ℂ) (x : E) : reRaw (z ⊗ₜ[ℝ] x) = z.re • x := rfl
private theorem im_tmul (z : ℂ) (x : E) : imRaw (z ⊗ₜ[ℝ] x) = z.im • x := rfl

private theorem ofRealRaw_re_add_I_smul_ofRealRaw_im (x : (ℂ ⊗[ℝ] E)) :
    ofRealRaw (reRaw x) + Complex.I • ofRealRaw (imRaw x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    change (1 : ℂ) ⊗ₜ[ℝ] (z.re • x) + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (z.im • x)) = z ⊗ₜ[ℝ] x
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    rw [Algebra.smul_def, Algebra.smul_def]
    simp [mul_comm Complex.I, Complex.re_add_im]
  | add z w hz hw =>
    simp only [map_add, smul_add]
    calc
      _ = (ofRealRaw (reRaw z) + Complex.I • ofRealRaw (imRaw z)) +
          (ofRealRaw (reRaw w) + Complex.I • ofRealRaw (imRaw w)) := by abel
      _ = z + w := congrArg₂ (· + ·) hz hw

private def encode (p : List (ℂ × E)) : (ℂ ⊗[ℝ] E) :=
  (p.map fun (z, x) => (z ⊗ₜ[ℝ] x : (ℂ ⊗[ℝ] E))).sum

private theorem encode_append (p q : List (ℂ × E)) : encode (p ++ q) = encode p + encode q := by
  simp only [encode, List.map_append, List.sum_append]

private theorem exists_encode (x : (ℂ ⊗[ℝ] E)) : ∃ p, encode p = x := by
  refine ⟨[(1, reRaw x), (Complex.I, imRaw x)], ?_⟩
  change (1 ⊗ₜ[ℝ] reRaw x : (ℂ ⊗[ℝ] E)) + (Complex.I ⊗ₜ[ℝ] imRaw x + 0) = x
  rw [add_zero]
  simpa only [ofRealRaw_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    ofRealRaw_re_add_I_smul_ofRealRaw_im x

end Algebraic

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private def cost (p : List (ℂ × E)) : ℝ :=
  (p.map fun (z, x) => ‖z‖ * ‖x‖).sum

omit [NormedSpace ℝ E] in
private theorem cost_nonneg (p : List (ℂ × E)) : 0 ≤ cost p :=
  List.sum_nonneg fun a ha => by
    obtain ⟨⟨z, x⟩, _, rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

omit [NormedSpace ℝ E] in
private theorem cost_append (p q : List (ℂ × E)) : cost (p ++ q) = cost p + cost q := by
  simp [cost]

private abbrev Lift (x : (ℂ ⊗[ℝ] E)) := {p : List (ℂ × E) // encode p = x}

private instance (x : (ℂ ⊗[ℝ] E)) : Nonempty (Lift x) := by
  obtain ⟨p, hp⟩ := exists_encode x
  exact ⟨⟨p, hp⟩⟩

private theorem cost_bddBelow (x : (ℂ ⊗[ℝ] E)) :
    BddBelow (Set.range fun p : Lift x => cost p.val) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact cost_nonneg l.val⟩

local instance projectiveNorm : Norm (ℂ ⊗[ℝ] E) := ⟨fun x => ⨅ p : Lift x, cost p.val⟩

private theorem norm_le_cost {x : (ℂ ⊗[ℝ] E)} (p : List (ℂ × E)) (hp : encode p = x) :
    ‖x‖ ≤ cost p := by
  change (⨅ q : Lift x, cost q.val) ≤ cost p
  exact ciInf_le (cost_bddBelow x) (⟨p, hp⟩ : Lift x)

private theorem norm_nonneg' (x : (ℂ ⊗[ℝ] E)) : 0 ≤ ‖x‖ := le_ciInf fun p => cost_nonneg p.val

private theorem norm_zero' : ‖(0 : (ℂ ⊗[ℝ] E))‖ = 0 :=
  le_antisymm (norm_le_cost [] rfl) (norm_nonneg' 0)

private theorem norm_add_le' (x y : (ℂ ⊗[ℝ] E)) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  apply le_ciInf_add_ciInf
  intro p q
  rw [← cost_append]
  exact norm_le_cost _ (by rw [encode_append, p.property, q.property])

private theorem encode_smul (c : ℂ) (p : List (ℂ × E)) :
    encode (p.map fun (z, x) => (c * z, x)) = c • encode p := by
  induction p with
  | nil => simp [encode]
  | cons a p hp =>
    rcases a with ⟨z, x⟩
    simpa only [encode, List.map_cons, List.sum_cons, smul_add, TensorProduct.smul_tmul', smul_eq_mul] using
      congrArg (fun y : (ℂ ⊗[ℝ] E) => (c * z) ⊗ₜ[ℝ] x + y) hp

omit [NormedSpace ℝ E] in
private theorem cost_smul (c : ℂ) (p : List (ℂ × E)) :
    cost (p.map fun (z, x) => (c * z, x)) = ‖c‖ * cost p := by
  simp [cost, Function.comp_def, mul_assoc, List.sum_map_mul_left]

private theorem norm_smul_le' (c : ℂ) (x : (ℂ ⊗[ℝ] E)) : ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
  change ‖c • x‖ ≤ ‖c‖ * ⨅ p : Lift x, cost p.val
  rw [Real.mul_iInf_of_nonneg (norm_nonneg _)]
  apply le_ciInf
  intro p
  rw [← cost_smul]
  exact norm_le_cost _ (by rw [encode_smul, p.property])

private theorem norm_coord_le (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ z, ‖f z‖ ≤ ‖z‖)
    (x : ℂ ⊗[ℝ] E) : ‖coord f x‖ ≤ ‖x‖ := by
  change ‖coord f x‖ ≤ ⨅ p : Lift x, cost p.val
  apply le_ciInf
  rintro ⟨p, rfl⟩
  induction p with
  | nil => simp [encode, cost]
  | cons a p hp =>
    rcases a with ⟨z, y⟩
    change ‖coord f ((z ⊗ₜ[ℝ] y) + encode p)‖ ≤ ‖z‖ * ‖y‖ + cost p
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add
      (by change ‖(f z) • y‖ ≤ _; rw [norm_smul]; gcongr; exact hf _) hp)

/-- The projective norm bounds the real coordinate. -/
private theorem norm_reRaw_le (x : ℂ ⊗[ℝ] E) : ‖reRaw x‖ ≤ ‖x‖ :=
  norm_coord_le Complex.reLm (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z) x

/-- The projective norm bounds the imaginary coordinate. -/
private theorem norm_imRaw_le (x : ℂ ⊗[ℝ] E) : ‖imRaw x‖ ≤ ‖x‖ :=
  norm_coord_le Complex.imLm (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z) x

private theorem core : NormedSpace.Core ℂ (ℂ ⊗[ℝ] E) where
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      have h₁ := (norm_reRaw_le x).trans_eq hx
      have h₂ := (norm_imRaw_le x).trans_eq hx
      rw [norm_le_zero_iff] at h₁ h₂
      simpa only [h₁, h₂, map_zero, smul_zero, zero_add] using (ofRealRaw_re_add_I_smul_ofRealRaw_im x).symm
    · rintro rfl
      exact norm_zero'
  norm_nonneg := norm_nonneg'
  norm_triangle := norm_add_le'
  norm_smul c x := by
    refine le_antisymm (norm_smul_le' c x) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul, zero_smul, norm_zero']
    have hb := norm_smul_le' c⁻¹ (c • x)
    rw [inv_smul_smul₀ hc, norm_inv] at hb
    rwa [← le_inv_mul_iff₀ (by positivity : 0 < ‖c‖)]

instance : Norm (Complexification E) := projectiveNorm

instance : NormedAddCommGroup (Complexification E) := NormedAddCommGroup.ofCore
  (show NormedSpace.Core ℂ (Complexification E) from core)

instance : NormedSpace ℂ (Complexification E) := NormedSpace.ofCore
  (show NormedSpace.Core ℂ (Complexification E) from core)

instance : NormedSpace ℝ (Complexification E) := NormedSpace.restrictScalars ℝ ℂ _

/-- The real coordinate of a projectively normed complexified vector. -/
def re : Complexification E →ₗ[ℝ] E := reRaw

/-- The imaginary coordinate of a projectively normed complexified vector. -/
def im : Complexification E →ₗ[ℝ] E := imRaw

/-- The projective norm bounds the real coordinate. -/
theorem norm_re_le (x : Complexification E) : ‖re x‖ ≤ ‖x‖ := norm_reRaw_le x

/-- The projective norm bounds the imaginary coordinate. -/
theorem norm_im_le (x : Complexification E) : ‖im x‖ ≤ ‖x‖ := norm_imRaw_le x

/-- The canonical embedding of a real vector in its projective complexification is isometric. -/
def ofReal : E →ₗᵢ[ℝ] Complexification E where
  toLinearMap := ofRealRaw
  norm_map' x := le_antisymm ((norm_le_cost [(1, x)] rfl).trans_eq (by simp [cost]))
    (by
      change ‖x‖ ≤ ‖(1 : ℂ) ⊗ₜ[ℝ] x‖
      simpa only [re_tmul, Complex.one_re, one_smul] using norm_reRaw_le ((1 : ℂ) ⊗ₜ[ℝ] x))

@[simp] theorem re_ofReal (x : E) : re (ofReal x) = x := by
  change reRaw (ofRealRaw x) = x
  simp [ofRealRaw_apply, re_tmul]

@[simp] theorem im_ofReal (x : E) : im (ofReal x) = 0 := by
  change imRaw (ofRealRaw x) = 0
  simp [ofRealRaw_apply, im_tmul]

/-- Every vector is the sum of its real and imaginary parts. -/
theorem ofReal_re_add_I_smul_ofReal_im (x : Complexification E) :
    ofReal (re x) + Complex.I • ofReal (im x) = x := ofRealRaw_re_add_I_smul_ofRealRaw_im x

/-- Real and imaginary coordinates identify the underlying real additive group with a product. -/
def coordinates : Complexification E ≃+ E × E where
  toFun x := (re x, im x)
  invFun x := ofReal x.1 + Complex.I • ofReal x.2
  map_add' x y := Prod.ext (map_add re x y) (map_add im x y)
  left_inv := ofReal_re_add_I_smul_ofReal_im
  right_inv x := by
    change (reRaw (ofRealRaw x.1 + Complex.I • ofRealRaw x.2),
      imRaw (ofRealRaw x.1 + Complex.I • ofRealRaw x.2)) = x
    simp only [map_add, ofRealRaw_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      re_tmul, im_tmul, Complex.one_re, one_smul, Complex.I_re, zero_smul, add_zero,
      Complex.one_im, Complex.I_im, zero_add]

instance [CompleteSpace E] : CompleteSpace (Complexification E) := by
  let e : Complexification E ≃+ E × E := coordinates
  have hw (x : Complexification E) : ‖e x‖ ≤ ‖x‖ := max_le (norm_re_le x) (norm_im_le x)
  have hv (x : E × E) : ‖e.symm x‖ ≤ 2 * ‖x‖ := by
    change ‖ofReal x.1 + Complex.I • ofReal x.2‖ ≤ 2 * ‖x‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul, ofReal.norm_map, ofReal.norm_map, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have forward : LipschitzWith 1 (⇑e) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using hw (x - y)
  have reverse : LipschitzWith 2 (⇑e.symm) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat] using hv (x - y)
  exact (e.toEquiv.isUniformEmbedding forward.uniformContinuous reverse.uniformContinuous).isUniformInducing.completeSpace_congr
    e.surjective |>.mpr inferInstance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def extendRaw (f : E →L[ℝ] F) : (ℂ ⊗[ℝ] E) →ₗ[ℂ] ℂ ⊗[ℝ] F :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) f.toLinearMap

private theorem norm_extendRaw_le (f : E →L[ℝ] F) (x : ℂ ⊗[ℝ] E) :
    ‖extendRaw f x‖ ≤ ‖f‖ * ‖x‖ := by
  change ‖extendRaw f x‖ ≤ ‖f‖ * ⨅ p : Lift x, cost p.val
  rw [Real.mul_iInf_of_nonneg (norm_nonneg _)]
  apply le_ciInf
  rintro ⟨p, rfl⟩
  let q := p.map fun (z, y) => (z, f y)
  have he : encode q = extendRaw f (encode p) := by
    simp [q, encode, extendRaw, List.map_map, Function.comp_def, map_list_sum]
  refine (norm_le_cost q he).trans ?_
  simp only [q, cost, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro a ha
  rcases a with ⟨z, y⟩
  dsimp
  simpa only [← mul_assoc, mul_comm ‖z‖ ‖f‖] using
    mul_le_mul_of_nonneg_left (f.le_opNorm y) (norm_nonneg z)

/-- Extend a real bounded linear map complex linearly without increasing its operator norm. -/
def extend (f : E →L[ℝ] F) : Complexification E →L[ℂ] Complexification F :=
  (show Complexification E →ₗ[ℂ] Complexification F from extendRaw f).mkContinuous ‖f‖
    (norm_extendRaw_le f)

@[simp] theorem extend_ofReal (f : E →L[ℝ] F) (x : E) : extend f (ofReal x) = ofReal (f x) := by
  change extendRaw f (ofRealRaw x) = ofRealRaw (f x)
  simp [extendRaw, ofRealRaw_apply]

@[simp] theorem norm_extend (f : E →L[ℝ] F) : ‖extend f‖ = ‖f‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (norm_extendRaw_le f)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [extend_ofReal, ofReal.norm_map] using (extend f).le_opNorm (ofReal x)

end Norm

section Algebra

attribute [local instance] projectiveNorm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

instance : CommRing (Complexification A) := inferInstanceAs (CommRing (ℂ ⊗[ℝ] A))
instance : Algebra ℂ (Complexification A) := inferInstanceAs (Algebra ℂ (ℂ ⊗[ℝ] A))
instance : Algebra ℝ (Complexification A) := inferInstanceAs (Algebra ℝ (ℂ ⊗[ℝ] A))

private def prodTerm (a b : ℂ × A) : ℂ × A := (a.1 * b.1, a.2 * b.2)

private theorem encode_map_prodTerm (a : ℂ × A) (q : List (ℂ × A)) :
    encode (q.map (prodTerm a)) = (a.1 ⊗ₜ[ℝ] a.2) * encode q := by
  induction q with
  | nil => simp [encode]
  | cons b q ih =>
    change ((a.1 * b.1) ⊗ₜ[ℝ] (a.2 * b.2)) + encode (q.map (prodTerm a)) =
      (a.1 ⊗ₜ[ℝ] a.2) * ((b.1 ⊗ₜ[ℝ] b.2) + encode q)
    rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, ih]

private theorem encode_flatMap_prodTerm (p q : List (ℂ × A)) :
    encode (p.flatMap (fun a => q.map (prodTerm a))) = encode p * encode q := by
  induction p with
  | nil => simp [encode]
  | cons a p ih =>
    rw [List.flatMap_cons, encode_append, encode_map_prodTerm, ih]
    change (a.1 ⊗ₜ[ℝ] a.2) * encode q + encode p * encode q =
      ((a.1 ⊗ₜ[ℝ] a.2) + encode p) * encode q
    rw [add_mul]

omit [NormedAlgebra ℝ A] in
private theorem cost_map_prodTerm (a : ℂ × A) (q : List (ℂ × A)) :
    cost (q.map (prodTerm a)) ≤ (‖a.1‖ * ‖a.2‖) * cost q := by
  simp only [cost, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro b _
  change ‖a.1 * b.1‖ * ‖a.2 * b.2‖ ≤ (‖a.1‖ * ‖a.2‖) * (‖b.1‖ * ‖b.2‖)
  rw [norm_mul, mul_mul_mul_comm]
  gcongr
  exact norm_mul_le _ _

omit [NormedAlgebra ℝ A] in
private theorem cost_flatMap_prodTerm (p q : List (ℂ × A)) :
    cost (p.flatMap (fun a => q.map (prodTerm a))) ≤ cost p * cost q := by
  induction p with
  | nil => simp [cost]
  | cons a p ih =>
    rw [List.flatMap_cons, cost_append]
    change cost (q.map (prodTerm a)) + cost (p.flatMap fun a => q.map (prodTerm a)) ≤
      (‖a.1‖ * ‖a.2‖ + cost p) * cost q
    rw [add_mul]
    exact add_le_add (cost_map_prodTerm a q) ih

private theorem norm_mul_raw_le (x y : ℂ ⊗[ℝ] A) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  change ‖x * y‖ ≤ (⨅ p : Lift x, cost p.val) * ⨅ q : Lift y, cost q.val
  have hy : 0 ≤ ⨅ q : Lift y, cost q.val := norm_nonneg' y
  rw [Real.iInf_mul_of_nonneg hy]
  apply le_ciInf
  intro p
  rw [Real.mul_iInf_of_nonneg (cost_nonneg _)]
  apply le_ciInf
  intro q
  refine (norm_le_cost _ ?_).trans (cost_flatMap_prodTerm p.val q.val)
  rw [encode_flatMap_prodTerm, p.property, q.property]

instance : NormedCommRing (Complexification A) where
  __ := (inferInstance : CommRing (Complexification A))
  __ := (inferInstance : MetricSpace (Complexification A))
  norm := norm
  dist_eq x y := by simpa only [sub_eq_neg_add] using dist_eq_norm' x y
  norm_mul_le := norm_mul_raw_le

instance : NormedAlgebra ℂ (Complexification A) where
  norm_smul_le c x := (norm_smul c x).le

/-- The isometric real embedding also preserves the algebra operations. -/
def ofRealAlgHom : A →ₐ[ℝ] Complexification A := Algebra.TensorProduct.includeRight

@[simp] theorem ofRealAlgHom_apply (x : A) : ofRealAlgHom x = ofReal x := rfl

end Algebra
end Complexification
end DufetelleMath.Analysis
