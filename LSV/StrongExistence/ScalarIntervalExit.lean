/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.AdaptedPlanarExit

/-! First exit of one real-valued continuous adapted path from an interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV

noncomputable def centeredScalarLift {T : ℝ} (m : ℝ) (X : C(Icc (0 : ℝ) T,ℝ)) :
    C(Icc (0 : ℝ) T,ℝ × ℝ) :=
  ⟨fun t => (X t-m,0),(X.continuous.sub continuous_const).prodMk continuous_const⟩

/-- First contact with either endpoint, or the end of the horizon. -/
noncomputable def scalarIntervalExit {T : ℝ} (hT : 0 ≤ T) (l r : ℝ)
    (X : C(Icc (0 : ℝ) T,ℝ)) : Icc (0 : ℝ) T :=
  planarPathExit T hT ((r-l)/2) (centeredScalarLift ((l+r)/2) X)

theorem scalarIntervalExit_isStoppingTime
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} [Fact (0 ≤ T)]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) T,ℝ)) (hX : StronglyAdapted ℱ (fun t ξ => X ξ t))
    (l r : ℝ) :
    IsStoppingTime ℱ (fun ξ => (scalarIntervalExit Fact.out l r (X ξ) : WithTop (Icc (0 : ℝ) T))) :=
  planarPathExit_adapted ℱ (fun ξ => centeredScalarLift ((l+r)/2) (X ξ))
    (fun t => ((hX t).sub stronglyMeasurable_const).prodMk stronglyMeasurable_const) _

/-- If the initial point is outside the interval, the exit is immediate. -/
theorem scalarIntervalExit_eq_zero_of_initial_notMem
    {T : ℝ} (hT : 0 ≤ T) (l r : ℝ) (X : C(Icc (0 : ℝ) T,ℝ))
    (h : X ⟨0,le_rfl,hT⟩ ∉ Icc l r) :
    scalarIntervalExit hT l r X = ⟨0,le_rfl,hT⟩ := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let Z := centeredScalarLift ((l+r)/2) X
  let R := (r-l)/2
  have hn : R ≤ ‖Z t₀‖ := by
    change R ≤ ‖(X t₀-(l+r)/2,(0 : ℝ))‖
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_eq_left (abs_nonneg (_ : ℝ))]
    by_contra hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge hn)
    apply h
    exact ⟨by dsimp only [R] at h₁; linarith only [h₁],by dsimp only [R] at h₂; linarith only [h₂]⟩
  have hle : scalarIntervalExit hT l r X ≤ t₀ := by
    change energyLevelStop (fun t P => ‖planarStoppedPath t P‖) R Z ≤ t₀
    apply sInf_le
    change R ≤ ‖planarStoppedPath t₀ Z‖
    exact hn.trans (by simpa only [planarStoppedPath_apply,min_self] using
      (planarStoppedPath t₀ Z).norm_coe_le_norm t₀)
  exact le_antisymm hle (show t₀ ≤ scalarIntervalExit hT l r X from (scalarIntervalExit hT l r X).2.1)

/-- A path that stays strictly inside the interval over the entire
horizon is unaffected by stopping. -/
theorem scalarIntervalExit_eq_horizon
    {T : ℝ} (hT : 0 ≤ T) (l r : ℝ) (X : C(Icc (0 : ℝ) T,ℝ))
    (h : ∀ t, X t ∈ Ioo l r) :
    scalarIntervalExit hT l r X = ⟨T,hT,le_rfl⟩ := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  let Z := centeredScalarLift ((l+r)/2) X
  let R := (r-l)/2
  have ha : PlanarPathAlive R (⊤ : Icc (0 : ℝ) T) Z := by
    apply (planarPathAlive_iff hT R _ Z).mpr
    intro t _
    change ‖(X t-(l+r)/2,(0 : ℝ))‖ < R
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_eq_left (abs_nonneg (_ : ℝ)),abs_lt]
    obtain ⟨h₁,h₂⟩ := h t
    constructor <;> dsimp only [R] <;> linarith only [h₁,h₂]
  change energyLevelStop (fun t P => ‖planarStoppedPath t P‖) R Z = (⊤ : Icc (0 : ℝ) T)
  exact energyLevelStop_eq_top_of_total_lt _ planarStoppedPath_norm_monotone R Z ha

/-- Before the exit the path is in the open interval. With the initial
point in the closed interval, it stays in the closed interval through
the exit and touches an endpoint if the exit precedes the horizon. -/
theorem scalarIntervalExit_path
    {T : ℝ} (hT : 0 ≤ T) (l r : ℝ)
    (X : C(Icc (0 : ℝ) T,ℝ)) (hzero : X ⟨0,le_rfl,hT⟩ ∈ Icc l r) :
    let τ := scalarIntervalExit hT l r X
    (∀ t, X (min t τ) ∈ Icc l r) ∧
      (τ.val < T → X τ=l ∨ X τ=r) ∧
      (∀ t < τ, X t ∈ Ioo l r) := by
  intro τ
  let : Fact (0 ≤ T) := ⟨hT⟩
  let Z := centeredScalarLift ((l+r)/2) X
  let R := (r-l)/2
  let H := fun t (Z : C(Icc (0 : ℝ) T,ℝ × ℝ)) => ‖planarStoppedPath t Z‖
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  have hn (t : Icc (0 : ℝ) T) : ‖Z t‖ = |X t-(l+r)/2| := by
    change ‖(X t-(l+r)/2,(0 : ℝ))‖ = _
    simp [Prod.norm_def,Real.norm_eq_abs]
  have hClosed (t : Icc (0 : ℝ) T) : ‖Z t‖ ≤ R ↔ X t ∈ Icc l r := by
    rw [hn,abs_le]
    constructor
    · intro h
      exact ⟨by dsimp [R] at h; linarith only [h.1],by dsimp [R] at h; linarith only [h.2]⟩
    · intro h
      constructor <;> dsimp [R] <;> linarith only [h.1,h.2]
  have hOpen (t : Icc (0 : ℝ) T) : ‖Z t‖ < R ↔ X t ∈ Ioo l r := by
    rw [hn,abs_lt]
    constructor
    · intro h
      exact ⟨by dsimp [R] at h; linarith only [h.1],by dsimp [R] at h; linarith only [h.2]⟩
    · intro h
      constructor <;> dsimp [R] <;> linarith only [h.1,h.2]
  have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr (hzero.1.trans hzero.2)) (by norm_num)
  have hτ : τ = energyLevelStop H R Z := rfl
  have h₀ : H ⊥ Z ≤ R := by
    apply (ContinuousMap.norm_le _ hR).mpr
    intro t
    change ‖Z (min t (⊥ : Icc (0 : ℝ) T))‖ ≤ R
    rw [min_eq_right bot_le]
    exact (hClosed t₀).mpr hzero
  have hStop : H τ Z ≤ R := by
    rw [hτ]
    exact energyLevelStop_value_le H planarStoppedPath_norm_continuous R Z h₀
  have hIn (t : Icc (0 : ℝ) T) (ht : t < τ) : X t ∈ Ioo l r := by
    apply (hOpen t).mp
    have hR' : H t Z < R := by
      by_contra hn
      have hh := (energyLevelStop_le_iff H planarStoppedPath_norm_continuous
        planarStoppedPath_norm_monotone R Z t).mpr (Or.inr (le_of_not_gt hn))
      exact (not_le_of_gt ht) (hτ ▸ hh)
    simpa only [planarStoppedPath_apply,min_self] using
      ((planarStoppedPath t Z).norm_coe_le_norm t).trans_lt hR'
  refine ⟨fun t => (hClosed _).mp ((planarStoppedPath τ Z).norm_coe_le_norm t |>.trans hStop),?_,hIn⟩
  intro hτT
  have hRτ : R ≤ H τ Z := by
    have hh := (energyLevelStop_le_iff H planarStoppedPath_norm_continuous
      planarStoppedPath_norm_monotone R Z τ).mp (by rw [← hτ])
    exact hh.resolve_left (fun h => hτT.ne (congrArg Subtype.val h))
  have hbd : X τ ∈ Icc l r := (hClosed τ).mp (by
    simpa only [planarStoppedPath_apply,min_self] using
      ((planarStoppedPath τ Z).norm_coe_le_norm τ).trans hStop)
  by_contra hn
  push Not at hn
  have hi : X τ ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hbd.1 hn.1.symm,lt_of_le_of_ne hbd.2 hn.2⟩
  have hAlive : PlanarPathAlive R τ Z := by
    apply (planarPathAlive_iff hT R τ Z).mpr
    intro u hu
    rcases lt_or_eq_of_le hu with hl | rfl
    · exact (hOpen u).mpr (hIn u hl)
    · exact (hOpen τ).mpr hi
  exact (not_lt_of_ge hRτ) hAlive

/-- Translate an initial point outside the localization interval to the
lower endpoint. The translation is only used on paths with immediate exit. -/
noncomputable def scalarIntervalInitialShift (l r x : ℝ) : ℝ := by
  classical
  exact if x ∈ Icc l r then 0 else l-x

theorem scalarIntervalInitialShift_measurable (l r : ℝ) :
    Measurable (scalarIntervalInitialShift l r) := by
  unfold scalarIntervalInitialShift
  exact measurable_const.ite measurableSet_Icc (measurable_const.sub measurable_id)

theorem scalarIntervalExit_shifted_path
    {T : ℝ} (hT : 0 ≤ T) (l r : ℝ) (hlr : l ≤ r)
    (P : C(Icc (0 : ℝ) T,ℝ)) :
    let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
    let u := scalarIntervalExit hT l r P
    let z := scalarIntervalInitialShift l r (P t₀)
    ((u.val > 0) → z=0) ∧ (∀ t, P (min t u)+z ∈ Icc l r) ∧
      (u.val < T → P u+z=l ∨ P u+z=r) ∧ (∀ t < u, P t+z ∈ Ioo l r) := by
  intro t₀ u z
  by_cases h : P t₀ ∈ Icc l r
  · obtain ⟨hb,he,hI⟩ := scalarIntervalExit_path hT l r P h
    have hz : z=0 := if_pos h
    rw [hz]
    simp only [add_zero]
    exact ⟨fun _ => trivial,hb,he,hI⟩
  · have hU : u=t₀ := scalarIntervalExit_eq_zero_of_initial_notMem hT l r P h
    have hK : P t₀+z=l := by
      rw [show z = l-P t₀ from if_neg h]
      ring
    refine ⟨?_,?_,?_,?_⟩
    · intro hz
      rw [hU] at hz
      exact False.elim (lt_irrefl (0 : ℝ) hz)
    · intro t
      rw [hU,min_eq_right (show t₀ ≤ t from t.2.1),hK]
      exact ⟨le_rfl,hlr⟩
    · intro _
      left
      rwa [hU]
    · intro t ht
      rw [hU] at ht
      exact False.elim ((not_lt_of_ge (show t₀ ≤ t from t.2.1)) ht)

end LSV
