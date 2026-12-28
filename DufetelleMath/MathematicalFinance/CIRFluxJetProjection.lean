/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRUniformFluxCenterRepresentatives

/-! Projection of a normalized weak flux jet onto its two scalar pivot jets. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem fluxPair_component_bounds {E : Type*} [NormedAddCommGroup E] {m : Measure ℝ}
    {p : Lp (E × E) 2 m} {u v : Lp E 2 m} (he : ∀ᵐ t ∂m, p t = (u t, v t))
    {B : ℝ} (hb : ‖p‖ ≤ B) : ‖u‖ ≤ B ∧ ‖v‖ ≤ B := by
  constructor
  · refine le_trans ?_ hb
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with t ht
    rw [ht]
    exact norm_fst_le (u t, v t)
  · refine le_trans ?_ hb
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with t ht
    rw [ht]
    exact norm_snd_le (u t, v t)

private theorem fluxPair_eq_projections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Measure ℝ} (p : Lp (E × E) 2 m) :
    p = bochnerPair ((ContinuousLinearMap.fst ℝ E E).compLpL 2 m p)
      ((ContinuousLinearMap.snd ℝ E E).compLpL 2 m p) := by
  let L := ContinuousLinearMap.fst ℝ E E
  let R := ContinuousLinearMap.snd ℝ E E
  apply Lp.ext
  refine EventuallyEq.trans ?_ (bochnerPair_ae _ _).symm
  exact ((L.coeFn_compLpL p).and (R.coeFn_compLpL p)).mono fun _ ht =>
    (congrArg₂ Prod.mk ht.1 ht.2).symm

private theorem fluxPair_transport {E F : Type} {m : Measure ℝ}
    (R : E → F → Prop) (p : ℝ → E × E) (q : ℝ → F × F)
    (u v : ℝ → E) (x y : ℝ → F)
    (hp : ∀ᵐ t ∂m, p t = (u t, v t)) (hq : ∀ᵐ t ∂m, q t = (x t, y t))
    (hr : ∀ᵐ t ∂m, R (p t).1 (q t).1 ∧ R (p t).2 (q t).2) :
    ∀ᵐ t ∂m, R (u t) (x t) ∧ R (v t) (y t) := by
  filter_upwards [hp, hq, hr] with t ht ht' he
  rw [ht, ht'] at he
  exact he

variable {ν rate T : ℝ}

local notation "τ₀" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i : ℝ) b
local notation "H[" i "," b "]" => (Lp ℝ 2 μ[i,b] : Type)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp H[i,b] 2 τ₀)

section Components

variable {hν : 1 < ν} {hr : 0 < rate} {heavy : Bool}
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)] {n : ℕ}

local notation "A" => cirFluxJetCoord (T := T) hν hr heavy n
local notation "N" => cirOneWeightFluxJetNorm (T := T) hν hr heavy n
local notation "X" => cirWeakFluxJet (T := T) hν hr heavy n
local notation "R" => RealizesCIRFluxPair (T := T) hν hr heavy n

/-- Coordinate identity for a single flux pair. -/
def IsCIRFluxPairCoord (U : X) (f g : Y[heavy]) (i : ℤ) (d : Fin (n+1)) : Prop :=
    ∀ᵐ t ∂τ₀, A U d i t = (f i d.val t, g i d.val t)

/-- At every retained order, both pivot representatives realize their flux coordinate
at almost every date. -/
theorem RealizesCIRFluxPair.coord_ae {U : X} {f g : Y[heavy]} (h : R U f g)
    (i : ℤ) (d : Fin (n+1)) :
    IsCIRFluxPairCoord (hν := hν) (hr := hr) (heavy := heavy) (n := n) (T := T) U f g i d := by
  have he : A U d i = bochnerPair (f i d.val) (g i d.val) := h i d
  unfold IsCIRFluxPairCoord
  rw [he]
  exact bochnerPair_ae _ _

private theorem fluxJet_realized_bounds {U : X} {f g : Y[heavy]} (h : R U f g)
    (i : ℤ) (d : Fin (n+1)) :
    ‖f i d.val‖ ≤ N U ∧ ‖g i d.val‖ ≤ N U := by
  have hb : ‖A U d i‖ ≤ N U :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (U.val d).val i).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero U.val d)
  exact fluxPair_component_bounds (h.coord_ae i d) hb

private theorem fluxJet_realized_centers {U : X} {f g : Y[heavy]} (h : R U f g)
    (i j : ℤ) (d : Fin (n+1)) :
    ∀ᵐ t ∂τ₀, f i d.val t =ᵐ[μ[i,heavy]] f j d.val t ∧
      g i d.val t =ᵐ[μ[i,heavy]] g j d.val t := by
  have hc : ∀ᵐ t ∂τ₀, (A U d i t).1 =ᵐ[μ[i,heavy]] (A U d j t).1 ∧
      (A U d i t).2 =ᵐ[μ[i,heavy]] (A U d j t).2 :=
    cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr heavy (U.val d) i j
  exact fluxPair_transport (m := τ₀)
    (fun x : H[i,heavy] => fun y : H[j,heavy] => x =ᵐ[μ[i,heavy]] y)
    (A U d i) (A U d j) (f i d.val) (g i d.val) (f j d.val) (g j d.val)
    (h.coord_ae i d) (h.coord_ae j d) hc

private theorem fluxJet_realized_tests {U : X} {f g : Y[heavy]} (h : R U f g) (i : ℤ) :
    ∀ᵐ t ∂τ₀, ∀ d : Fin n,
      cirFluxHasWeakPriceDerivative (i : ℝ) heavy (f i d.val t) (f i (d.val+1) t) ∧
      cirFluxHasWeakPriceDerivative (i : ℝ) heavy (g i d.val t) (g i (d.val+1) t) := by
  apply ae_all_iff.mpr
  intro d
  have hc : cirBochnerFluxHasWeakPriceDerivative (T := T) (i : ℝ) heavy
      (A U d.castSucc i) (A U d.succ i) :=
    cirUniformFluxPriceSpace_localWeakDerivative (T := T) hν hr heavy n U d i
  exact fluxPair_transport (m := τ₀)
    (cirFluxHasWeakPriceDerivative (ν := ν) (rate := rate) (i : ℝ) heavy)
    (A U d.castSucc i) (A U d.succ i) (f i d.val) (g i d.val) (f i (d.val+1)) (g i (d.val+1))
    (h.coord_ae i d.castSucc) (h.coord_ae i d.succ) hc

/-- Both projected components satisfy all the weak jet conditions. -/
def HasCIRFluxPivotJets (U : X) (f g : Y[heavy]) : Prop :=
    IsCIRPivotJet (τ := τ₀) ν rate heavy f n (N U) ∧
    IsCIRPivotJet (τ := τ₀) ν rate heavy g n (N U)

/-- Both components inherit the native flux bound, compatibility and weak price tests. -/
theorem RealizesCIRFluxPair.pivotJets {U : X} {f g : Y[heavy]} (h : R U f g) :
    HasCIRFluxPivotJets (hν := hν) (hr := hr) (heavy := heavy) (n := n) (T := T) U f g := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun i d hd => (fluxJet_realized_bounds h i ⟨d,Nat.lt_succ_of_le hd⟩).1
  · exact fun i j d hd =>
      (fluxJet_realized_centers h i j ⟨d,Nat.lt_succ_of_le hd⟩).mono fun _ ht => ht.1
  · exact fun i => (fluxJet_realized_tests h i).mono fun _ ht d hd => (ht ⟨d,hd⟩).1
  · exact fun i d hd => (fluxJet_realized_bounds h i ⟨d,Nat.lt_succ_of_le hd⟩).2
  · exact fun i j d hd =>
      (fluxJet_realized_centers h i j ⟨d,Nat.lt_succ_of_le hd⟩).mono fun _ ht => ht.2
  · exact fun i => (fluxJet_realized_tests h i).mono fun _ ht d hd => (ht ⟨d,hd⟩).2

end Components

variable (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

/-- Existence of scalar representatives of every flux coordinate. -/
def HasCIRFluxJetPivots (n : ℕ) (U : cirWeakFluxJet (T := T) hν hr heavy n) : Prop :=
    ∃ f g : Y[heavy],
      IsCIRPivotJet (τ := τ₀) ν rate heavy f n (cirOneWeightFluxJetNorm (T := T) hν hr heavy n U) ∧
      IsCIRPivotJet (τ := τ₀) ν rate heavy g n (cirOneWeightFluxJetNorm (T := T) hν hr heavy n U) ∧
      RealizesCIRFluxPair (T := T) hν hr heavy n U f g

/-- A one-weight flux jet decomposes into its two physical pivot jets without
any loss in the native norm. -/
theorem exists_cirFluxJetPivots (n : ℕ) (U : cirWeakFluxJet (T := T) hν hr heavy n) :
    HasCIRFluxJetPivots (T := T) hν hr heavy n U := by
  let c (i : ℤ) (k : ℕ) := cirFluxJetCoord (T := T) hν hr heavy n U
    ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩ i
  let p (i : ℤ) := ContinuousLinearMap.fst ℝ H[i,heavy] H[i,heavy]
  let q (i : ℤ) := ContinuousLinearMap.snd ℝ H[i,heavy] H[i,heavy]
  let f : Y[heavy] := fun i k => (p i).compLpL 2 τ₀ (c i k)
  let g : Y[heavy] := fun i k => (q i).compLpL 2 τ₀ (c i k)
  have he : RealizesCIRFluxPair (T := T) hν hr heavy n U f g := by
    intro i d
    have hc : c i d.val = cirFluxJetCoord (T := T) hν hr heavy n U d i :=
      congrArg (fun k => cirFluxJetCoord (T := T) hν hr heavy n U k i)
        (Fin.ext (min_eq_left (Nat.le_of_lt_succ d.isLt)))
    exact hc.symm.trans (fluxPair_eq_projections (c i d.val))
  have hv := he.pivotJets
  exact ⟨f, g, hv.1, hv.2, he⟩

end DufetelleMath.MathematicalFinance
