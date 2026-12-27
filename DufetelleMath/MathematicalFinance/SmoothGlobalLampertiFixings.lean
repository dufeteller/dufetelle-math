/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmoothLampertiFixingRepresentation
import DufetelleMath.MathematicalFinance.GlobalLampertiFixingsDensity

/-! Restriction of smooth global Lamperti control lines to fixing cells. -/

open Filter LSV MeasureTheory Set
open scoped ContDiff ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace DufetelleMath.MathematicalFinance

/-- Global Lamperti paths admit a smooth conditional path on each fixing
cell with the same clock, reserve and entering state as the terminal map. -/
theorem exists_smooth_global_lamperti_fixing_cell_paths
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (ξ : Ω → E) (G : Ω → Fin (n+1) → ℝ)
    (a b : Fin (n+1) → Icc (0 : ℝ) T) (hab : ∀ i, a i < b i)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (Z N : ℝ → Ω → C(Icc (0 : ℝ) T,ℝ))
    (R : ℝ → E → Fin (n+1) → C(Icc (0 : ℝ) T,ℝ))
    (hRm : ∀ i, Measurable (fun p : ℝ × E => R p.1 p.2 i))
    (hRC : ∀ e i, ContDiff ℝ 3 (fun θ => R θ e i))
    (z₀ : E → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, Z θ w (a 0) = z₀ (ξ w))
    (u : ℝ → C(Icc (0 : ℝ) T,ℝ)) (q V : E → C(Icc (0 : ℝ) T,ℝ))
    (huC : ContDiff ℝ 3 u) (hqM : Measurable q) (hVM : Measurable V)
    {d : ℝ → ℝ} (hd : ContDiff ℝ 3 d)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ deriv d z ∧ deriv d z ≤ S)
    (hLip : ∀ x y, |d x-d y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv d x-deriv d y| ≤ K*|x-y|)
    (hBound : ∀ x, |d x| ≤ B) (hu : ∀ θ t, lo ≤ u θ t ∧ u θ t ≤ hi)
    (hq : ∀ e t, 0 ≤ q e t) (hV : ∀ e t, 0 ≤ V e t)
    (hDamp : ∀ θ e t, (u θ t)^2*V e t*S ≤ C*q e t)
    (hFlow : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, ∀ t, Z θ w t = z₀ (ξ w)+N θ w t-
      ∫ s in (0 : ℝ)..t.val, (u θ (projIcc 0 T hT s))^2*V (ξ w) (projIcc 0 T hT s)*
        d (Z θ w (projIcc 0 T hT s))) :
    let cl := scalarTimeClamp T hT
    let clock := fun e (i : Fin (n+1)) => ∫ s in Ioc (a i).val (b i).val,q e (cl s)
    (∀ e i, 0 < clock e i) →
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, ∀ i (t : Icc (0 : ℝ) ((b i).val-(a i).val)),
      let t' := varianceClockCellShift (a i) (b i) t
      N θ w t'-N θ w (a i) = R θ (ξ w) i t'+G w i*
        ((∫ s in Ioc (a i).val (min t'.val (b i).val),u θ (cl s)*q (ξ w) (cl s))/Real.sqrt (clock (ξ w) i))) →
    let index := fun j => Fin.ofNat (n+1) j
    let elapsed := fun j => (b (index j)).val-(a (index j)).val
    let shift := fun j => varianceClockCellShift (a (index j)) (b (index j))
    let cellClamp := fun j => projIcc 0 (elapsed j) (sub_nonneg.mpr (hab (index j)).le)
    let A := fun j e => ∫ s in (0 : ℝ)..elapsed j,q e (shift j (cellClamp j s))
    let start : (j : ℕ) → E × (Fin j → ℝ) → ℝ
      | 0,x => z₀ x.1
      | j+1,x => x.2 (Fin.last j)
    ∃ (F : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
      (J : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
      (path : (j : ℕ) → ℝ → E × (Fin j → ℝ) → ℝ → C(Icc (0 : ℝ) (elapsed j),ℝ)),
      (∀ j θ x g t, path j θ x g t = start j x + R θ x.1 (index j) (shift j t) +
        g*((∫ s in (0 : ℝ)..t.val,u θ (shift j (cellClamp j s))*q x.1 (shift j (cellClamp j s)))/
          Real.sqrt (A j x.1)) -
        ∫ s in (0 : ℝ)..t.val,(u θ (shift j (cellClamp j s)))^2*V x.1 (shift j (cellClamp j s))*
          d (path j θ x g (cellClamp j s))) ∧
      (∀ j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => path j z.1 x z.2)) ∧
      (∀ θ e j x g,
        F θ e j x g = path j θ (e,x) g ⟨elapsed j,sub_nonneg.mpr (hab (index j)).le,le_rfl⟩ ∧
        lo*Real.sqrt (A j e)/(1+C*A j e) ≤ J θ e j x g ∧ J θ e j x g ≤ hi*Real.sqrt (A j e)) ∧
      (∀ θ e j x g, HasDerivAt (F θ e j x) (J θ e j x g) g ∧
        0 < J θ e j x g) ∧
      (∀ j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ => F z.1.1 z.1.2.1 j z.1.2.2 z.2)) ∧
      (∀ e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 e j x z.2)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, (fun w i => Z θ w (b i)) =ᵐ[μ]
        fun w => gaussianTerminalFixings (F θ (ξ w)) (n+1) (G w)) := by
  intro cl clock hClockPos hNoise index elapsed shift cellClamp A start
  have hIdx (i : Fin (n+1)) : index i.val = i := by
    apply Fin.ext
    exact (Fin.coe_ofNat_eq_mod _ _).trans (Nat.mod_eq_of_lt i.isLt)
  have hElapsed (k : ℕ) : 0 ≤ elapsed k := sub_nonneg.mpr (hab (index k)).le
  let u' := fun k θ (_ : E × (Fin k → ℝ)) => (u θ).comp (shift k)
  let q' := fun k (x : E × (Fin k → ℝ)) => (q x.1).comp (shift k)
  let V' := fun k (x : E × (Fin k → ℝ)) => (V x.1).comp (shift k)
  let inp := fun k θ (x : E × (Fin k → ℝ)) =>
    ContinuousMap.const _ (start k x)+(R θ x.1 (index k)).comp (shift k)
  have hSeed (k : ℕ) : Measurable (start k) := by
    cases k with
    | zero => exact hz₀.comp measurable_fst
    | succ k => exact (measurable_pi_apply (Fin.last k)).comp measurable_snd
  have hmU (k : ℕ) : Measurable (Function.uncurry (u' k)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (ContinuousMap.measurable_eval (shift k s)).comp (huC.continuous.measurable.comp measurable_fst)
  have hm (k : ℕ) {g : E → C(Icc (0 : ℝ) T,ℝ)} (hg : Measurable g) :
      Measurable (fun x : E × (Fin k → ℝ) => (g x.1).comp (shift k)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun t =>
      (ContinuousMap.measurable_eval (shift k t)).comp (hg.comp measurable_fst))
  have hiM (k : ℕ) : Measurable (Function.uncurry (inp k)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((hSeed k).comp measurable_snd).add ((ContinuousMap.measurable_eval (shift k t)).comp
      ((hRm (index k)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  have hUC (k : ℕ) (e : E × (Fin k → ℝ)) : ContDiff ℝ 3 (fun θ => u' k θ e) := by
    let L := (shift k).compCLM ℝ ℝ
    exact L.contDiff.comp huC
  have hIC (k : ℕ) (e : E × (Fin k → ℝ)) : ContDiff ℝ 3 (fun θ => inp k θ e) := by
    let L := (shift k).compCLM ℝ ℝ
    exact contDiff_const.add (L.contDiff.comp (hRC e.1 (index k)))
  let X := fun θ w (i : Fin (n+1)) => Z θ w (b i)
  let weight := fun θ e => (u θ)^2*V e
  have hPos (k : ℕ) (x : E × (Fin k → ℝ)) :
      0 < ∫ s in (0 : ℝ)..elapsed k,q' k x (projIcc 0 (elapsed k) (hElapsed k) s) := by
    have hClock := varianceClock_cell_prefix_translate hT (a (index k)) (b (index k))
      (hab _).le (q x.1) ⟨elapsed k,hElapsed k,le_rfl⟩
    have hTop : (shift k ⟨elapsed k,hElapsed k,le_rfl⟩).val = (b (index k)).val := by
      change (a (index k)).val+elapsed k = _
      dsimp only [elapsed]
      ring
    change (∫ s in Ioc (a (index k)).val (min (shift k _).val (b (index k)).val),_) = _ at hClock
    rw [hTop,min_self] at hClock
    exact hClock ▸ hClockPos x.1 (index k)
  have hCell (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ∀ᵐ sample ∂μ, ∀ i : Fin (n+1), ∃ P : C(Icc (0 : ℝ) (elapsed i.val),ℝ),
      let x : E × (Fin i.val → ℝ) := (ξ sample,fun j => X θ sample ⟨j.val,j.isLt.trans i.isLt⟩)
      let clamp := projIcc 0 (elapsed i.val) (hElapsed i.val)
      X θ sample i = P ⟨elapsed i.val,hElapsed i.val,le_rfl⟩ ∧
      ∀ t, P t = inp i.val θ x t + G sample i*
          ((∫ s in (0 : ℝ)..t.val,u' i.val θ x (clamp s)*q' i.val x (clamp s))/
            Real.sqrt (∫ s in (0 : ℝ)..elapsed i.val,q' i.val x (clamp s)))-
        ∫ s in (0 : ℝ)..t.val,(u' i.val θ x (clamp s))^2*V' i.val x (clamp s)*d (P (clamp s)) := by
    filter_upwards [hStart θ hθ,hFlow θ hθ,hNoise θ hθ] with sample hAtStart hAtFlow hAtNoise
    intro i
    let x : E × (Fin i.val → ℝ) := (ξ sample,fun j => X θ sample ⟨j.val,j.isLt.trans i.isLt⟩)
    let P := (Z θ sample).comp (shift i.val)
    refine ⟨P,?_,?_⟩
    · change Z θ sample (b i) = Z θ sample (shift i.val ⟨elapsed i.val,hElapsed i.val,le_rfl⟩)
      apply congrArg (Z θ sample)
      apply Subtype.ext
      change (b i).val = (a (index i.val)).val+((b (index i.val)).val-(a (index i.val)).val)
      rw [hIdx]
      ring
    · intro t
      have hSeedEq (j : Fin (n+1)) :
          Z θ sample (a j) = start j.val (ξ sample,fun k => X θ sample ⟨k.val,k.isLt.trans j.isLt⟩) := by
        refine Fin.cases ?_ (fun k => ?_) j
        · exact hAtStart
        · change Z θ sample (a k.succ) = Z θ sample (b k.castSucc)
          rw [hAdj k]
      have hRestrict := varianceClock_lamperti_restrict_to_cell hT
        (a (index i.val)) (b (index i.val)) (hab _).le (Z θ sample) (N θ sample) (weight θ (ξ sample))
        hd.continuous (z₀ (ξ sample)) hAtFlow t
      have hNoise' := hAtNoise (index i.val) t
      have hLoad := varianceClock_cell_prefix_translate hT (a (index i.val)) (b (index i.val))
        (hab _).le (fun s => u θ s*q (ξ sample) s) t
      have hClock := varianceClock_cell_prefix_translate hT (a (index i.val)) (b (index i.val))
        (hab _).le (q (ξ sample)) ⟨elapsed i.val,hElapsed i.val,le_rfl⟩
      have hTop : (shift i.val ⟨elapsed i.val,hElapsed i.val,le_rfl⟩).val = (b (index i.val)).val := by
        change (a (index i.val)).val+elapsed i.val = _
        dsimp only [elapsed]
        ring
      change (∫ s in Ioc (a (index i.val)).val (min (shift i.val _).val (b (index i.val)).val),_) = _ at hClock
      rw [hTop,min_self] at hClock
      have hCa : clock (ξ sample) (index i.val) =
          ∫ s in (0 : ℝ)..elapsed i.val,q' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s) := hClock
      have hB : (∫ s in Ioc (a (index i.val)).val (min (shift i.val t).val (b (index i.val)).val),
          u θ (cl s)*q (ξ sample) (cl s)) =
          ∫ s in (0 : ℝ)..t.val,u' i.val θ x (projIcc 0 (elapsed i.val) (hElapsed i.val) s)*
            q' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s) := hLoad
      change N θ sample (shift i.val t)-N θ sample (a (index i.val)) =
        R θ (ξ sample) (index i.val) (shift i.val t)+G sample (index i.val)*
          ((∫ s in Ioc (a (index i.val)).val (min (shift i.val t).val (b (index i.val)).val),
            u θ (cl s)*q (ξ sample) (cl s))/Real.sqrt (clock (ξ sample) (index i.val))) at hNoise'
      rw [hCa,hB] at hNoise'
      have hAt : a (index i.val) = a i := congrArg a (hIdx i)
      have hRt : R θ (ξ sample) (index i.val) = R θ (ξ sample) i := congrArg (R θ (ξ sample)) (hIdx i)
      have hGt : G sample (index i.val) = G sample i := congrArg (G sample) (hIdx i)
      rw [congrArg (N θ sample) hAt,hRt,hGt] at hNoise'
      change Z θ sample (shift i.val t) = Z θ sample (a (index i.val))+
        (N θ sample (shift i.val t)-N θ sample (a (index i.val)))-
        ∫ s in (0 : ℝ)..t.val,
          (u' i.val θ x (projIcc 0 (elapsed i.val) (hElapsed i.val) s))^2*
            V' i.val x (projIcc 0 (elapsed i.val) (hElapsed i.val) s)*
            d (P (projIcc 0 (elapsed i.val) (hElapsed i.val) s)) at hRestrict
      rw [congrArg (N θ sample) hAt,congrArg (Z θ sample) hAt,hNoise',hSeedEq i] at hRestrict
      change Z θ sample (shift i.val t) = _
      rw [hRestrict]
      have hInp : inp i.val θ x t = start i.val x+R θ (ξ sample) i (shift i.val t) := by
        change start i.val x+R θ (ξ sample) (index i.val) (shift i.val t) = _
        rw [hRt]
      rw [hInp]
      ring
  obtain ⟨F,J,path,hPath,hJac,hMF,hCF,hPathC,hLaw⟩ := exists_smooth_lamperti_fixing_representation μ (n+1)
    ξ G X elapsed hElapsed u' inp q' V' hmU hiM (fun k => hm k hqM) (fun k => hm k hVM) hUC hIC hd
    hL hK hB hC hlo hhi hSign hLip hLip' hBound
    (fun k θ _ t => hu θ (shift k t)) (fun k x t => hq x.1 (shift k t))
    (fun k x t => hV x.1 (shift k t)) (fun k θ x t => hDamp θ x.1 (shift k t)) hPos hCell
  refine ⟨F,J,path,fun j θ x g t => hPath j θ x g t,hPathC,?_,
    fun θ e j x g => ⟨(hJac θ e j x g).2.1,?_⟩,hMF,hCF,hLaw⟩
  · intro θ e j x g
    exact ⟨(hJac θ e j x g).1,(hJac θ e j x g).2.2⟩
  have hA := hPos j (e,x)
  have hDen : 0 < 1+C*(∫ r in (0 : ℝ)..elapsed j,q' j (e,x) (projIcc 0 (elapsed j) (hElapsed j) r)) := by
    have := mul_nonneg hC hA.le
    linarith
  exact (div_pos (mul_pos hlo (Real.sqrt_pos.2 hA)) hDen).trans_le (hJac θ e j x g).2.2.1

/-- A physical family of global Lamperti paths with common Gaussian
reserves is represented on the control segment by smooth measurable
conditional terminal maps of its successive fixing cells. -/
theorem exists_smooth_global_lamperti_fixings_representation
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (ξ : Ω → E) (G : Ω → Fin (n+1) → ℝ)
    (a b : Fin (n+1) → Icc (0 : ℝ) T) (hab : ∀ i, a i < b i)
    (hAdj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (Z N : ℝ → Ω → C(Icc (0 : ℝ) T,ℝ))
    (R : ℝ → E → Fin (n+1) → C(Icc (0 : ℝ) T,ℝ))
    (hRm : ∀ i, Measurable (fun p : ℝ × E => R p.1 p.2 i))
    (hRC : ∀ e i, ContDiff ℝ 3 (fun θ => R θ e i))
    (z₀ : E → ℝ) (hz₀ : Measurable z₀)
    (hStart : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, Z θ w (a 0) = z₀ (ξ w))
    (u : ℝ → C(Icc (0 : ℝ) T,ℝ)) (q V : E → C(Icc (0 : ℝ) T,ℝ))
    (huC : ContDiff ℝ 3 u) (hqM : Measurable q) (hVM : Measurable V)
    {d : ℝ → ℝ} (hd : ContDiff ℝ 3 d)
    {L K B S C lo hi : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hSign : ∀ z, 0 ≤ deriv d z ∧ deriv d z ≤ S)
    (hLip : ∀ x y, |d x-d y| ≤ L*|x-y|)
    (hLip' : ∀ x y, |deriv d x-deriv d y| ≤ K*|x-y|)
    (hBound : ∀ x, |d x| ≤ B) (hu : ∀ θ t, lo ≤ u θ t ∧ u θ t ≤ hi)
    (hq : ∀ e t, 0 ≤ q e t) (hV : ∀ e t, 0 ≤ V e t)
    (hDamp : ∀ θ e t, (u θ t)^2*V e t*S ≤ C*q e t)
    (hFlow : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, ∀ t, Z θ w t = z₀ (ξ w)+N θ w t-
      ∫ s in (0 : ℝ)..t.val, (u θ (projIcc 0 T hT s))^2*V (ξ w) (projIcc 0 T hT s)*
        d (Z θ w (projIcc 0 T hT s))) :
    let cl := scalarTimeClamp T hT
    let clock := fun e (i : Fin (n+1)) => ∫ s in Ioc (a i).val (b i).val,q e (cl s)
    (∀ e i, 0 < clock e i) →
    (∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂μ, ∀ i (t : Icc (0 : ℝ) ((b i).val-(a i).val)),
      let t' := varianceClockCellShift (a i) (b i) t
      N θ w t'-N θ w (a i) = R θ (ξ w) i t'+G w i*
        ((∫ s in Ioc (a i).val (min t'.val (b i).val),u θ (cl s)*q (ξ w) (cl s))/Real.sqrt (clock (ξ w) i))) →
    ∃ (F : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ ≃o ℝ)
      (J : ℝ → E → (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ),
      (∀ θ e j x g, HasDerivAt (F θ e j x) (J θ e j x g) g ∧
        0 < J θ e j x g) ∧
      (∀ j, Measurable (fun z : (ℝ × E × (Fin j → ℝ)) × ℝ => F z.1.1 z.1.2.1 j z.1.2.2 z.2)) ∧
      (∀ e j x, ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 e j x z.2)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, (fun w i => Z θ w (b i)) =ᵐ[μ]
        fun w => gaussianTerminalFixings (F θ (ξ w)) (n+1) (G w)) := by
  intro cl clock hClockPos hNoise
  obtain ⟨F,J,_,_,_,_,hJac,hMF,hCF,hLaw⟩ := exists_smooth_global_lamperti_fixing_cell_paths μ hT n
    ξ G a b hab hAdj Z N R hRm hRC z₀ hz₀ hStart u q V huC hqM hVM hd hL hK hB hC hlo hhi
    hSign hLip hLip' hBound hu hq hV hDamp hFlow hClockPos hNoise
  exact ⟨F,J,hJac,hMF,hCF,hLaw⟩

end DufetelleMath.MathematicalFinance
