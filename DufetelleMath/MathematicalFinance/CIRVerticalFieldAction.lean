/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalCurrentAction
import DufetelleMath.MathematicalFinance.CIRPerturbedDirectionRead
import DufetelleMath.MathematicalFinance.CIRVerticalField

/-! The three physical vertical fields act linearly on the light energy space. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate T₀ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "W" => (B × B × B)
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "P" => (cirFactorDirections T₀ : Type)
local notation "E" => cirFactorDirectionE
local notation "D" => cirFactorDirectionD
local notation "R" => cirFactorDirectionB

private theorem factor_class_add (f : P → B) (a : P → ℝ → ℝ)
    (hf : ∀ p, ∀ᵐ r ∂μ, f p r = a p r.2)
    (ha : ∀ p q y, a (p+q) y = a p y + a q y) (p q : P) :
    f (p+q) = f p + f q := by
  apply Lp.ext
  filter_upwards [hf (p+q),hf p,hf q,Lp.coeFn_add (f p) (f q)] with r hpq hp hq hs
  rw [hpq,ha,hs,Pi.add_apply,hp,hq]

include hν in
private theorem exists_verticalFieldMap (s : Θ) :
    ∃ z : P →L[ℝ] W, (∀ p, ‖z p‖ ≤ 2*‖p‖) ∧ ∀ p, ∀ᵐ r ∂μ,
      (z p).1 r = 2*E p s r.2 ∧ (z p).2.1 r = D p s r.2 ∧ (z p).2.2 r = R p s r.2 := by
  choose a d b hn he using fun p : P => exists_cirVerticalFieldClasses hν (rate := rate) j p s
  have ha := factor_class_add j a (fun p y => 2*E p s y)
    (fun p => (he p).mono fun _ h => h.1)
    (fun p q y => mul_add 2 (E p s y) (E q s y))
  have hd := factor_class_add j d (fun p => D p s)
    (fun p => (he p).mono fun _ h => h.2.1) (fun _ _ _ => rfl)
  have hb := factor_class_add j b (fun p => R p s)
    (fun p => (he p).mono fun _ h => h.2.2) (fun _ _ _ => rfl)
  let f (p : P) := (a p,d p,b p)
  have add (p q : P) : f (p+q) = f p + f q := Prod.ext (ha p q) (Prod.ext (hd p q) (hb p q))
  have zero : f 0 = 0 := by
    have h := add 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  let L : P →+ W := { toFun := f, map_add' := add, map_zero' := zero }
  exact ⟨L.toRealLinearMap (AddMonoidHomClass.continuous_of_bound L 2 hn),hn,he⟩

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- A measurable choice of time, including clamping to an initial interval,
gives the physical vertical coefficients and their uniform light action. -/
theorem exists_cirVerticalFieldAction (θ : ℝ → Θ) (hθ : Measurable θ) :
    ∃ z : ℝ → P →L[ℝ] W, (∀ t p, ∀ᵐ r ∂μ,
      (z t p).1 r = 2*E p (θ t) r.2 ∧ (z t p).2.1 r = D p (θ t) r.2 ∧
        (z t p).2.2 r = R p (θ t) r.2) ∧
      HasCIRLinearCurrentAction (ν := ν) (rate := rate) (T := T) j
        (fun t x => cirPerturbedVerticalEnergyForm hν hr j false (z t x) 0)
        (cirPerturbedVerticalFluxConstant ν rate*2) := by
  choose z hn he using fun t => exists_verticalFieldMap hν (rate := rate) j (θ t)
  have hm : Measurable (fun r : ℝ × ℝ × ℝ => (θ r.1,r.2.2)) :=
    (hθ.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨z,he,exists_cirVerticalCurrentAction hν hr j z ?_ ?_ ?_
    (by norm_num : (0 : ℝ) ≤ 2) (fun x => ae_of_all _ fun t => hn t x)⟩
  all_goals intro p
  · exact ⟨_,measurable_const.mul ((cirFactorDirectionE_jointlyMeasurable p).comp hm),
      fun t => (he t p).mono fun _ h => h.1⟩
  · exact ⟨_,(cirFactorDirectionD_jointlyMeasurable p).comp hm,
      fun t => (he t p).mono fun _ h => h.2.1⟩
  · exact ⟨_,(cirFactorDirectionB_jointlyMeasurable p).comp hm,
      fun t => (he t p).mono fun _ h => h.2.2⟩

end DufetelleMath.MathematicalFinance
