/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.LampertiFixingsConditionalDensity
import LSV.ScalarPathBracketTime

/-! Cell restriction and successive fixing densities of a global Lamperti flow. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace DufetelleMath.MathematicalFinance

open LSV

/-- Embed the elapsed time on a fixing cell in the original calendar. -/
def varianceClockCellShift {T : ℝ} (a b : Icc (0 : ℝ) T) :
    C(Icc (0 : ℝ) (b.val-a.val),Icc (0 : ℝ) T) :=
  ⟨fun s => ⟨a.val+s.val,add_nonneg a.2.1 s.2.1,
      (show a.val+s.val ≤ b.val by linarith only [s.2.2]).trans b.2.2⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

private theorem varianceClockCellShift_projIcc {T : ℝ} (hT : 0 ≤ T)
    (a b : Icc (0 : ℝ) T) (hab : a ≤ b) (s : ℝ)
    (hs : s ∈ Icc 0 (b.val-a.val)) :
    varianceClockCellShift a b (projIcc 0 (b.val-a.val) (sub_nonneg.mpr hab) s) =
      projIcc 0 T hT (a.val+s) := by
  have hS : a.val+s ∈ Icc 0 T :=
    ⟨add_nonneg a.2.1 hs.1,(show a.val+s ≤ b.val by linarith only [hs.2]).trans b.2.2⟩
  apply Subtype.ext
  rw [projIcc_of_mem hT hS,projIcc_of_mem (sub_nonneg.mpr (show a.val ≤ b.val from hab)) hs]
  rfl

/-- Subtract the global dissipative equation at the left endpoint and
translate the integral to elapsed time on the fixing cell. -/
theorem varianceClock_lamperti_restrict_to_cell
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (Z N w : C(Icc (0 : ℝ) T,ℝ)) {f : ℝ → ℝ} (hf : Continuous f) (z₀ : ℝ)
    (hEq : ∀ t : Icc (0 : ℝ) T,
      Z t = z₀+N t-∫ s in (0 : ℝ)..t.val,w (projIcc 0 T hT s)*f (Z (projIcc 0 T hT s))) :
    let shift := varianceClockCellShift a b
    let clamp := projIcc 0 (b.val-a.val) (sub_nonneg.mpr hab)
    ∀ t : Icc (0 : ℝ) (b.val-a.val), Z (shift t) =
      Z a+(N (shift t)-N a)-∫ s in (0 : ℝ)..t.val,w (shift (clamp s))*f (Z (shift (clamp s))) := by
  intro shift clamp t
  let F := fun s => w (projIcc 0 T hT s)*f (Z (projIcc 0 T hT s))
  have hF : Continuous F := (w.continuous.comp continuous_projIcc).mul
    (hf.comp (Z.continuous.comp continuous_projIcc))
  have hAdjacent := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hF.intervalIntegrable 0 a.val)
    (hF.intervalIntegrable a.val (shift t).val)
  have hShift : (∫ s in (0 : ℝ)..t.val,w (shift (clamp s))*f (Z (shift (clamp s)))) =
      ∫ s in a.val..(shift t).val,F s := by
    have hEqInt : (∫ s in (0 : ℝ)..t.val,w (shift (clamp s))*f (Z (shift (clamp s)))) =
        ∫ s in (0 : ℝ)..t.val,F (a.val+s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) (b.val-a.val) := by
        rw [uIcc_of_le t.2.1] at hs
        exact ⟨hs.1,hs.2.trans t.2.2⟩
      have h := varianceClockCellShift_projIcc hT a b hab s hs'
      change w (varianceClockCellShift a b (projIcc 0 _ (sub_nonneg.mpr hab) s))*
        f (Z (varianceClockCellShift a b (projIcc 0 _ (sub_nonneg.mpr hab) s))) = _
      rw [h]
    rw [hEqInt,intervalIntegral.integral_comp_add_left,add_zero]
    rfl
  rw [hShift]
  have hLeft := hEq a
  have hEnd := hEq (shift t)
  change Z a = z₀+N a-(∫ s in 0..a.val,F s) at hLeft
  change Z (shift t) = z₀+N (shift t)-(∫ s in 0..(shift t).val,F s) at hEnd
  linarith only [hLeft,hEnd,hAdjacent]

/-- The physical-time loading integrated from the cell start is the
elapsed-time loading used by the terminal transport. -/
theorem varianceClock_cell_prefix_translate
    {T : ℝ} (hT : 0 ≤ T) (a b : Icc (0 : ℝ) T) (hab : a ≤ b)
    (f : Icc (0 : ℝ) T → ℝ) (t : Icc (0 : ℝ) (b.val-a.val)) :
    let shift := varianceClockCellShift a b
    let clamp := projIcc 0 (b.val-a.val) (sub_nonneg.mpr hab)
    (∫ s in Ioc a.val (min (shift t).val b.val),f (scalarTimeClamp T hT s)) =
      ∫ s in (0 : ℝ)..t.val,f (shift (clamp s)) := by
  intro shift clamp
  have htb : (shift t).val ≤ b.val := by
    change a.val+t.val ≤ b.val
    linarith only [t.2.2]
  have hat : a.val ≤ (shift t).val := by
    change a.val ≤ a.val+t.val
    linarith only [t.2.1]
  rw [min_eq_left htb,← intervalIntegral.integral_of_le hat]
  have hEq : (∫ s in (0 : ℝ)..t.val,f (shift (clamp s))) =
      ∫ s in (0 : ℝ)..t.val,f (scalarTimeClamp T hT (a.val+s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have hsr : s ∈ Icc (0 : ℝ) (b.val-a.val) := ⟨hs.1,hs.2.trans t.2.2⟩
    have hin : a.val+s ∈ Icc 0 T :=
      ⟨add_nonneg a.2.1 hs.1,(show a.val+s ≤ b.val by linarith only [hsr.2]).trans b.2.2⟩
    have h : shift (clamp s) = scalarTimeClamp T hT (a.val+s) := by
      apply Subtype.ext
      rw [scalarTimeClamp_value T hT _ hin]
      exact congrArg Subtype.val (varianceClockCellShift_projIcc hT a b hab s hsr) |>.trans
        (congrArg Subtype.val (projIcc_of_mem hT hin))
    exact congrArg f h
  rw [hEq]
  have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t.val)
    (fun s => f (scalarTimeClamp T hT s)) a.val
  change (∫ s in a.val..a.val+t.val,f (scalarTimeClamp T hT s)) =
    ∫ s in (0 : ℝ)..t.val,f (scalarTimeClamp T hT (a.val+s))
  simpa only [add_zero] using h.symm

/-- The global Lamperti path has the conditional product law of its
successive fixings once its additive noise has the cellwise reserve
decomposition. The initial condition and all cell residuals can be
part of the measurable background. -/
theorem exists_global_lamperti_fixings_density
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (ξ : Ω → E) (G : Ω → Fin (n+1) → ℝ)
    (hξ : Measurable ξ) (hG : Measurable G) (hInd : IndepFun ξ G μ)
    (hLaw : μ.map G = Measure.pi (fun _ => gaussianReal 0 1))
    (a b : Fin (n+1) → Icc (0 : ℝ) T) (hab : ∀ i, a i < b i)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (Z N : Ω → C(Icc (0 : ℝ) T,ℝ)) (R : E → Fin (n+1) → C(Icc (0 : ℝ) T,ℝ))
    (hR : ∀ i, Measurable (fun e => R e i))
    (z₀ : E → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ᵐ ω ∂μ, Z ω (a 0) = z₀ (ξ ω))
    (u : C(Icc (0 : ℝ) T,ℝ)) (q w : E → C(Icc (0 : ℝ) T,ℝ))
    (hqM : Measurable q) (hwM : Measurable w)
    {d d' : ℝ → ℝ} (hD : ∀ z, HasDerivAt d (d' z) z) (hD' : Continuous d')
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ d' z ∧ d' z ≤ S)
    (hLip : ∀ x y, |d x-d y| ≤ L*|x-y|) (hLip' : ∀ x y, |d' x-d' y| ≤ K*|x-y|)
    (hBound : ∀ x, |d x| ≤ B) (hu : ∀ t, lo ≤ u t ∧ u t ≤ hi)
    (hq : ∀ e t, 0 < q e t) (hw : ∀ e t, 0 ≤ w e t) (hDamp : ∀ e t, w e t*S ≤ C*q e t)
    (hFlow : ∀ᵐ ω ∂μ, ∀ t, Z ω t = z₀ (ξ ω)+N ω t-
      ∫ s in (0 : ℝ)..t.val, w (ξ ω) (projIcc 0 T hT s)*d (Z ω (projIcc 0 T hT s))) :
    let cl := scalarTimeClamp T hT
    let clock := fun e (i : Fin (n+1)) => ∫ s in Ioc (a i).val (b i).val,q e (cl s)
    (∀ᵐ ω ∂μ, ∀ i (t : Icc (0 : ℝ) ((b i).val-(a i).val)),
      let t' := varianceClockCellShift (a i) (b i) t
      N ω t'-N ω (a i) = R (ξ ω) i t'+G ω i*
        ((∫ s in Ioc (a i).val (min t'.val (b i).val),u (cl s)*q (ξ ω) (cl s))/Real.sqrt (clock (ξ ω) i))) →
    ∃ p : E → (k : ℕ) → (Fin k → ℝ) × ℝ → ℝ≥0∞,
      μ.map (fun ω => (ξ ω,fun i => Z ω (b i))) =
        ((μ.map ξ).prod volume).withDensity
          (fun x : E × (Fin (n+1) → ℝ) => gaussianTerminalFixingsDensity (p x.1) (n+1) x.2) := by
  intro cl clock hNoise
  let index := fun k => Fin.ofNat (n+1) k
  have hIdx (i : Fin (n+1)) : index i.val = i := by
    apply Fin.ext
    exact (Fin.coe_ofNat_eq_mod _ _).trans (Nat.mod_eq_of_lt i.isLt)
  let elapsed := fun k => (b (index k)).val-(a (index k)).val
  have hElapsed (k : ℕ) : 0 ≤ elapsed k := sub_nonneg.mpr (hab (index k)).le
  let shift := fun k => varianceClockCellShift (a (index k)) (b (index k))
  let u' := fun k (_ : E × (Fin k → ℝ)) => u.comp (shift k)
  let q' := fun k (x : E × (Fin k → ℝ)) => (q x.1).comp (shift k)
  let w' := fun k (x : E × (Fin k → ℝ)) => (w x.1).comp (shift k)
  let start : (k : ℕ) → E × (Fin k → ℝ) → ℝ
    | 0,x => z₀ x.1
    | k+1,x => x.2 (Fin.last k)
  let inp := fun k (x : E × (Fin k → ℝ)) =>
    ContinuousMap.const _ (start k x)+(R x.1 (index k)).comp (shift k)
  have hSeed (k : ℕ) : Measurable (start k) := by
    cases k with
    | zero => exact hz₀.comp measurable_fst
    | succ k => exact (measurable_pi_apply (Fin.last k)).comp measurable_snd
  have hm (k : ℕ) {g : E → C(Icc (0 : ℝ) T,ℝ)} (hg : Measurable g) :
      Measurable (fun x : E × (Fin k → ℝ) => (g x.1).comp (shift k)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun t =>
      (ContinuousMap.measurable_eval (shift k t)).comp (hg.comp measurable_fst))
  have hi (k : ℕ) : Measurable (inp k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun t =>
      (hSeed k).add ((ContinuousMap.measurable_eval (shift k t)).comp ((hR (index k)).comp measurable_fst)))
  let X := fun ω (i : Fin (n+1)) => Z ω (b i)
  have hPos (k : ℕ) (x : E × (Fin k → ℝ)) :
      0 < ∫ s in (0 : ℝ)..elapsed k,q' k x (projIcc 0 (elapsed k) (hElapsed k) s) := by
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (((q' k x).continuous.comp continuous_projIcc).intervalIntegrable (μ := volume) _ _)
      (fun s => hq x.1 (shift k (projIcc 0 (elapsed k) (hElapsed k) s)))
      (sub_pos.mpr (hab (index k)))
  have hCell : ∀ᵐ ω ∂μ, ∀ i : Fin (n+1), ∃ P : C(Icc (0 : ℝ) (elapsed i.val),ℝ),
      let x : E × (Fin i.val → ℝ) := (ξ ω,fun j => X ω ⟨j.val,j.isLt.trans i.isLt⟩)
      let clamp := projIcc 0 (elapsed i.val) (hElapsed i.val)
      X ω i = P ⟨elapsed i.val,hElapsed i.val,le_rfl⟩ ∧
      ∀ t, P t = inp i.val x t + G ω i*
          ((∫ s in (0 : ℝ)..t.val,u' i.val x (clamp s)*q' i.val x (clamp s))/
            Real.sqrt (∫ s in (0 : ℝ)..elapsed i.val,q' i.val x (clamp s)))-
        ∫ s in (0 : ℝ)..t.val,w' i.val x (clamp s)*d (P (clamp s)) := by
    filter_upwards [hStart,hFlow,hNoise] with ω hStartω hFlowω hNoiseω
    intro i
    let x : E × (Fin i.val → ℝ) := (ξ ω,fun j => X ω ⟨j.val,j.isLt.trans i.isLt⟩)
    let P := (Z ω).comp (shift i.val)
    refine ⟨P,?_,?_⟩
    · change Z ω (b i) = Z ω (shift i.val ⟨elapsed i.val,hElapsed i.val,le_rfl⟩)
      apply congrArg (Z ω)
      apply Subtype.ext
      change (b i).val = (a (index i.val)).val+((b (index i.val)).val-(a (index i.val)).val)
      rw [hIdx]
      ring
    · intro t
      have hSeedEq (j : Fin (n+1)) :
          Z ω (a j) = start j.val (ξ ω,fun k => X ω ⟨k.val,k.isLt.trans j.isLt⟩) := by
        refine Fin.cases ?_ (fun k => ?_) j
        · exact hStartω
        · change Z ω (a k.succ) = Z ω (b k.castSucc)
          rw [hAdj k]
      have hRestrict := varianceClock_lamperti_restrict_to_cell hT
        (a (index i.val)) (b (index i.val)) (hab _).le (Z ω) (N ω) (w (ξ ω))
        (continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)) (z₀ (ξ ω)) hFlowω t
      have hNoise' := hNoiseω (index i.val) t
      have hLoad := varianceClock_cell_prefix_translate hT (a (index i.val)) (b (index i.val))
        (hab _).le (fun s => u s*q (ξ ω) s) t
      have hClock := varianceClock_cell_prefix_translate hT (a (index i.val)) (b (index i.val))
        (hab _).le (q (ξ ω)) ⟨elapsed i.val,hElapsed i.val,le_rfl⟩
      have hTop : (shift i.val ⟨elapsed i.val,hElapsed i.val,le_rfl⟩).val = (b (index i.val)).val := by
        change (a (index i.val)).val+elapsed i.val = _
        dsimp only [elapsed]
        ring
      change (∫ s in Ioc (a (index i.val)).val (min (shift i.val _).val (b (index i.val)).val),_) = _ at hClock
      rw [hTop,min_self] at hClock
      have hCa : clock (ξ ω) (index i.val) =
          ∫ s in (0 : ℝ)..elapsed i.val,q' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s) := hClock
      have hB : (∫ s in Ioc (a (index i.val)).val (min (shift i.val t).val (b (index i.val)).val),
          u (cl s)*q (ξ ω) (cl s)) =
          ∫ s in (0 : ℝ)..t.val,u' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s)*
            q' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s) := hLoad
      change N ω (shift i.val t)-N ω (a (index i.val)) =
        R (ξ ω) (index i.val) (shift i.val t)+G ω (index i.val)*
          ((∫ s in Ioc (a (index i.val)).val (min (shift i.val t).val (b (index i.val)).val),
            u (cl s)*q (ξ ω) (cl s))/Real.sqrt (clock (ξ ω) (index i.val))) at hNoise'
      rw [hCa,hB] at hNoise'
      have hAt : a (index i.val) = a i := congrArg a (hIdx i)
      have hRt : R (ξ ω) (index i.val) = R (ξ ω) i := congrArg (R (ξ ω)) (hIdx i)
      have hGt : G ω (index i.val) = G ω i := congrArg (G ω) (hIdx i)
      rw [congrArg (N ω) hAt,hRt,hGt] at hNoise'
      change Z ω (shift i.val t) = Z ω (a (index i.val))+
        (N ω (shift i.val t)-N ω (a (index i.val)))-
        ∫ s in (0 : ℝ)..t.val,
          w' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s)*
            d (P (projIcc 0 (elapsed i.val) (hElapsed i.val) s)) at hRestrict
      rw [congrArg (N ω) hAt,congrArg (Z ω) hAt,hNoise',hSeedEq i] at hRestrict
      change Z ω (shift i.val t) = _
      rw [hRestrict]
      have hInp : inp i.val x t = start i.val x+R (ξ ω) i (shift i.val t) := by
        change start i.val x+R (ξ ω) (index i.val) (shift i.val t) = _
        rw [hRt]
      rw [hInp]
      ring
  obtain ⟨_,_,p,_,_,h⟩ := exists_lamperti_fixings_conditional_density
    μ (n+1) ξ G X hξ hG hInd hLaw elapsed hElapsed u' q' w' inp
    (fun _ => measurable_const) (fun k => hm k hqM) (fun k => hm k hwM) hi hD hD'
    hL hK hB hC hlo hhi hSign hLip hLip' hBound
    (fun k _ t => hu (shift k t)) (fun k x t => (hq x.1 (shift k t)).le)
    (fun k x t => hw x.1 (shift k t)) (fun k x t => hDamp x.1 (shift k t)) hPos hCell
  exact ⟨p,h⟩

end DufetelleMath.MathematicalFinance
