/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! L² representers of continuous-curve functionals and measurable L² families. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A continuous-curve differential bounded by the L² shock norm has
a unique L² adjoint with the same norm bound. -/
theorem existsUnique_L2_adjoint_of_continuousMap_bound
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [T2Space ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (μ : Measure ι) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (D : C(ι,ℝ) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ k, ‖D k‖ ≤ C*‖ContinuousMap.toLp 2 μ ℝ k‖) :
    ∃! a : Lp ℝ 2 μ, ‖a‖ ≤ C ∧ ∀ k, D k = ∫ t,a t*k t ∂μ := by
  let e := ContinuousMap.toLp (E := ℝ) 2 μ ℝ
  have hDense : DenseRange e := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
  have hRep (k : C(ι,ℝ)) : (e k : ι → ℝ) =ᵐ[μ] k := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ k
  let L := D.toLinearMap.extendOfNorm e.toLinearMap
  have hL (k : C(ι,ℝ)) : L (e k) = D k := LinearMap.extendOfNorm_eq hDense ⟨C,hD⟩ k
  have hLBound : ‖L‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hDense hC hD
  let R := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  let a := R.symm L
  have hA : ‖a‖ ≤ C := (R.symm.norm_map L).le.trans hLBound
  have hPair (k : C(ι,ℝ)) : ⟪a,e k⟫_ℝ = ∫ t,a t*k t ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRep k] with t ht
    rw [ht,Real.inner_apply,mul_comm]
  refine ⟨a,⟨hA,?_⟩,?_⟩
  · intro k
    rw [← hPair k,InnerProductSpace.toDual_symm_apply,hL]
  · intro a' ha'
    have hPair' (k : C(ι,ℝ)) : (R a') (e k) = D k := by
      rw [InnerProductSpace.toDual_apply_apply,L2.inner_def,ha'.2 k]
      apply integral_congr_ae
      filter_upwards [hRep k] with t ht
      rw [ht,Real.inner_apply,mul_comm]
    apply R.injective
    have he : (R a' : Lp ℝ 2 μ → ℝ) = L := hDense.equalizer (R a').continuous L.continuous
      (funext (fun k => (hPair' k).trans (hL k).symm))
    exact (ContinuousLinearMap.ext (congrFun he)).trans (R.apply_symm_apply L).symm

/-- Measuring all scalar products suffices for Borel measurability in a
separable real Hilbert space. -/
theorem measurable_of_measurable_real_inner_right
    {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (f : α → H) (h : ∀ v : H, Measurable (fun x => ⟪f x,v⟫_ℝ)) : Measurable f := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  let encode := fun (u : H) n => ⟪u,d n⟫_ℝ
  have hC : Continuous encode := continuous_pi (fun n => continuous_id.inner continuous_const)
  have hInj : Function.Injective encode := by
    intro x y hxy
    have he : (fun v => ⟪x,v⟫_ℝ) = fun v => ⟪y,v⟫_ℝ :=
      hd.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
        (funext (fun n => congrFun hxy n))
    have hz : ⟪x-y,x-y⟫_ℝ = 0 := by rw [inner_sub_left,congrFun he (x-y),sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hEmbed := hC.measurableEmbedding hInj
  exact hEmbed.measurable_comp_iff.mp (Measurable.of_eval (fun n => h (d n)))

/-- A measurable family of square-integrable functions in a separable
L² space has jointly measurable representatives, even at each parameter. -/
theorem exists_measurable_L2_representatives
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SecondCountableTopology (Lp ℝ 2 ν)]
    [MeasurableSpace (Lp ℝ 2 ν)] [BorelSpace (Lp ℝ 2 ν)]
    (f : α → Lp ℝ 2 ν) (hf : Measurable f) :
    ∃ F : α × β → ℝ, Measurable F ∧ ∀ a, (fun b => F (a,b)) =ᵐ[ν] f a := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 ν)
  let r : ℕ → ℝ := fun n => (1/2)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  let p := fun (n : ℕ) (a : α) (j : ℕ) => dist (d j) (f a) < r n
  have hex (n : ℕ) (a : α) : ∃ j, p n a j := by
    obtain ⟨v,hvB,hvR⟩ := hd.inter_open_nonempty (Metric.ball (f a) (r n))
      Metric.isOpen_ball ⟨f a, Metric.mem_ball_self (hr n)⟩
    obtain ⟨j,rfl⟩ := hvR
    exact ⟨j,hvB⟩
  let g := fun j => (Lp.aestronglyMeasurable (d j)).mk (d j)
  have hg (j : ℕ) : Measurable (g j) := (Lp.aestronglyMeasurable (d j)).measurable_mk
  let Fₙ := fun (n : ℕ) (a : α × β) => g (Nat.find (hex n a.1)) a.2
  have hFₙ (n : ℕ) : Measurable (Fₙ n) := by
    exact Measurable.find (fun j => (hg j).comp measurable_snd)
      (fun j => measurableSet_lt (measurable_const.dist (hf.comp measurable_fst)) measurable_const) (fun a : α × β => hex n a.1)
  let F := fun (a : α × β) => (limsup (fun n => (Fₙ n a : EReal)) atTop).toReal
  refine ⟨F,measurable_ereal_toReal.comp (Measurable.limsup (fun n => (hFₙ n).coe_real_ereal)),?_⟩
  intro a
  let j := fun (n : ℕ) => Nat.find (hex n a)
  have hdiff n : ‖d (j n)-f a‖ ≤ r n := le_of_lt (by
    rw [← dist_eq_norm]
    exact Nat.find_spec (hex n a))
  have hSum : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heLp : ∑' n, eLpNorm (fun b => d (j n) b-f a b) 2 ν ≠ ∞ := by
    have hE (n : ℕ) : eLpNorm (fun b => d (j n) b-f a b) 2 ν ≤ ENNReal.ofReal (r n) := by
      change eLpNorm ((d (j n) : β → ℝ)-(f a : β → ℝ)) 2 ν ≤ _
      rw [← eLpNorm_congr_ae (Lp.coeFn_sub (d (j n)) (f a)),← Lp.enorm_def,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hdiff n)
    exact ne_of_lt ((ENNReal.tsum_le_tsum hE).trans_lt
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hr n).le) hSum]; exact ENNReal.ofReal_lt_top))
  have hG : ∀ᵐ b ∂ν, ∀ n, d (j n) b = g (j n) b := ae_all_iff.2
    (fun n => (Lp.aestronglyMeasurable (d (j n))).ae_eq_mk)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) heLp,hG] with b hb hGb
  have hT : Tendsto (fun n => Fₙ n (a,b)) atTop (𝓝 (f a b)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    convert hb.tendsto_atTop_zero using 1
    funext n
    rw [dist_eq_norm,hGb n]
  have hLim := (EReal.tendsto_coe.mpr hT).limsup_eq
  change (limsup (fun n => (Fₙ n (a,b) : EReal)) atTop).toReal = _
  rw [hLim,EReal.toReal_coe]

end DufetelleMath.MeasureTheory
