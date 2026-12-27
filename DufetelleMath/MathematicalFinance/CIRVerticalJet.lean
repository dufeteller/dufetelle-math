/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeEnergyComponentAgreement
import DufetelleMath.MathematicalFinance.CIRPhysicalPerturbedVerticalCurrent
import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetSquareRootNorm

/-! Reconstruction of vertical currents at every weak price order on one weight. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

/-- Two fields with the same physical observations on a common measure produce
the same current under restriction. -/
theorem cirCurrent_eq_of_observations {Z : Type} [MeasurableSpace Z] {μ η : Measure Z}
    (h : μ ≪ η) {u v u' v' f g : Z → ℝ} (a : Z → ℝ → ℝ → ℝ)
    (hu : u =ᵐ[μ] u') (hv : v =ᵐ[μ] v')
    (hf : f =ᵐ[μ] fun z => a z (u z) (v z)) (hg : g =ᵐ[η] fun z => a z (u' z) (v' z)) :
    f =ᵐ[μ] g :=
  hf.trans (Filter.EventuallyEq.trans ((hu.and hv).mono fun z hz => congrArg₂ (a z) hz.1 hz.2) (h.ae_eq hg).symm)

/-- Integration in time preserves the comparison on the smaller measure. -/
theorem cirCurrent_eq_of_observations_time {Z : Type} [MeasurableSpace Z]
    {μ η : Measure Z} {σ : Measure ℝ} (h : μ ≪ η) {u v u' v' f g : ℝ → Z → ℝ}
    (a : ℝ → Z → ℝ → ℝ → ℝ)
    (hu : ∀ᵐ t ∂σ, u t =ᵐ[μ] u' t) (hv : ∀ᵐ t ∂σ, v t =ᵐ[μ] v' t)
    (hf : ∀ᵐ t ∂σ, f t =ᵐ[μ] fun z => a t z (u t z) (v t z))
    (hg : ∀ᵐ t ∂σ, g t =ᵐ[η] fun z => a t z (u' t z) (v' t z)) :
    ∀ᵐ t ∂σ, f t =ᵐ[μ] g t :=
  ((hu.and hv).and (hf.and hg)).mono fun t ht =>
    cirCurrent_eq_of_observations h (a t) ht.1.1 ht.1.2 ht.2.1 ht.2.2

private theorem verticalField {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) {B K : ℝ} (u : Fin (n+1) → E)
    (F : E →L[ℝ] P) (V : E → P → Prop) (D : P → P → Prop)
    (hb : ∀ i, ‖u i‖ ≤ B) (hk : ‖F‖ ≤ K) (hv : ∀ v, V v (F v))
    (hd : ∀ k : Fin n, D (F (u k.castSucc)) (F (u k.succ))) :
    ∃ f : ℕ → P, (∀ d ≤ n, ‖f d‖ ≤ K*B) ∧ (∀ k : Fin (n+1), V (u k) (f k.val)) ∧
      ∀ k : Fin n, D (f k.castSucc.val) (f k.succ.val) := by
  let f (k : ℕ) := F (u ⟨min k n,Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have eq (k : Fin (n+1)) : f k.val = F (u k) :=
    congrArg (fun l => F (u l)) (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt)))
  refine ⟨f,?_,fun k => (eq k).symm ▸ hv (u k),fun k => ?_⟩
  · intro d _
    exact (F.le_of_opNorm_le hk _).trans (mul_le_mul_of_nonneg_left (hb _) ((norm_nonneg _).trans hk))
  · rw [eq,eq]
    exact hd k

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "H[" i "," w "]" => (Lp ℝ 2 μ[i,w] : Type)
local notation "V[" i "," w "]" => (cirClosedEnergyGraph ν rate μ[i,w] : Type)
local notation "A[" i "," w "," d "]" => cirClosedEnergyGraph_component ν rate μ[i,w] d
local notation "Field" => (ℝ → ℝ × ℝ → ℝ → ℝ → ℝ)
local notation "Profile" => (Θ → ℝ → ℝ)
local notation "Data[" w "]" => (∀ i : ℤ, ℕ → Lp H[i,w] 2 τ)

/-- Pointwise expression with the gradient already normalized by √y. -/
noncomputable def cirVerticalCurrentValue (ν rate : ℝ) (hT : 0 ≤ T) (ξ : ℝ)
    (e b : Θ → ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) (u v : ℝ) :=
  let r := projIcc 0 T hT t
  let q := cirFactorDiffusionIncrement ξ e r z.2
  q/2*v + ((ν-rate*z.2)*q/2+z.2*deriv (cirFactorDiffusionIncrement ξ e r) z.2/2 -
    (1+z.2)*b r z.2)/Real.sqrt z.2*u

variable (heavy : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "X[" n "]" => cirWeakEnergyJet hν hr hT heavy n
local notation "Z[" n "," j "," k "," u "]" => (cirEnergyJetCoord hν hr hT heavy n k j u).val.2
local notation "N[" n "," u "]" => cirEnergyJetNorm hν hr hT heavy n u
local notation "M[" ξ "," e "," b "]" => cirVerticalCurrentValue ν rate hT ξ e b

/-- Physical values at every order, including the last weak derivative. -/
def IsCIRVerticalJet (n : ℕ) (u : X[n]) (f : Data[heavy]) (a : Field) : Prop :=
  ∀ (i : ℤ) (k : Fin (n+1)), ∀ᵐ t ∂τ, f i k.val t =ᵐ[μ[i,heavy]] fun z =>
    a t z (A[i,heavy,0] (Z[n,i,k,u] t) z) (A[i,heavy,2] (Z[n,i,k,u] t) z)

private theorem verticalCenters (n : ℕ) (u : X[n]) (f : Data[heavy]) (a : Field)
    (hf : IsCIRVerticalJet hν hr hT heavy n u f a) (i j : ℤ) (k : Fin (n+1)) :
    ∀ᵐ t ∂τ, f i k.val t =ᵐ[μ[i,heavy]] f j k.val t := by
  have he := cirUniformTimeEnergyFamily_component_changeCenter hν hr hT heavy (u.val.val k) i j
  have hm := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_center_le (zero_lt_one.trans hν) hr (j : ℝ) (i : ℝ) heavy)
  exact cirCurrent_eq_of_observations_time hm (σ := τ)
    (u := fun t => A[i,heavy,0] (Z[n,i,k,u] t)) (v := fun t => A[i,heavy,2] (Z[n,i,k,u] t))
    (u' := fun t => A[j,heavy,0] (Z[n,j,k,u] t)) (v' := fun t => A[j,heavy,2] (Z[n,j,k,u] t))
    (f := fun t => f i k.val t) (g := fun t => f j k.val t)
    a (he 0) (he 2) (hf i k) (hf j k)

/-- The order-independent vertical operator acts on the entire price jet,
with mutually compatible representatives in all price bands. -/
theorem exists_cirVerticalJet (n : ℕ) (u : X[n]) (ξ : ℝ) {e b : Profile} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) :
    let K := cirPerturbedVerticalFluxConstant ν rate * max ε (ξ^2*((2+ε)*ε))
    ∃ f : Data[heavy], IsCIRPivotJet ν rate heavy f n (K*N[n,u]) ∧
      IsCIRVerticalJet hν hr hT heavy n u f M[ξ,e,b] := by
  intro K
  have coord (i : ℤ) (k : Fin (n+1)) : ‖Z[n,i,k,u]‖ ≤ N[n,u] :=
    (le_max_right _ _ : ‖Z[n,i,k,u]‖ ≤ ‖cirEnergyJetCoord hν hr hT heavy n k i u‖).trans
      (norm_cirEnergyJetCoord_le hν hr hT heavy n u i k)
  have op (i : ℤ) := exists_cirPhysicalPerturbedVerticalCurrent hν hr (i : ℝ) heavy hT ξ he hb hd hc
  have build (i : ℤ) := verticalField n (fun k => Z[n,i,k,u]) (op i).choose
    (fun v g => ∀ᵐ t ∂τ, g t =ᵐ[μ[i,heavy]] fun z =>
      M[ξ,e,b] t z (A[i,heavy,0] (v t) z) (A[i,heavy,2] (v t) z))
    (fun g g' => ∀ᵐ t ∂τ, cirFluxHasWeakPriceDerivative (i : ℝ) heavy (g t) (g' t))
    (coord i) (op i).choose_spec.1 (op i).choose_spec.2.1
    (fun k => (op i).choose_spec.2.2 _ _ (cirWeakEnergyJet_localWeakTests hν hr hT heavy n u i k))
  let f (i : ℤ) := (build i).choose
  have hf : IsCIRVerticalJet hν hr hT heavy n u f M[ξ,e,b] := fun i => (build i).choose_spec.2.1
  refine ⟨f,⟨fun i => (build i).choose_spec.1,fun i j k hk =>
    verticalCenters hν hr hT heavy n u f M[ξ,e,b] hf i j ⟨k,Nat.lt_succ_of_le hk⟩,?_⟩,hf⟩
  intro i
  exact (ae_all_iff.mpr (build i).choose_spec.2.2).mono fun _ ht d hd' => ht ⟨d,hd'⟩

end DufetelleMath.MathematicalFinance
