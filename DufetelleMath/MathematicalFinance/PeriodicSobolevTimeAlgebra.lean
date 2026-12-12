import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeProduct
import DufetelleMath.MathematicalFinance.PeriodicSobolevFourierTests
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Analytic.Constructions

/-! The renormalized real Banach algebra of periodic time-dependent fields. -/

open Set MeasureTheory
open scoped Ring NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000

private abbrev H := periodicSobolevHn 1 1
private abbrev lower (s : ℕ) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))

/-- The order restriction between two Sobolev graphs is injective. -/
theorem periodicSobolevHnRestrict_injective {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    {r k : ℕ} (h : r ≤ k) : Function.Injective (periodicSobolevHnRestrict Lx Ly h) := by
  intro u v e
  apply periodicSobolevHn_value_injective hx hy k
  let α : PeriodicDerivativeIndex r := ⟨(0,0), by simp⟩
  exact congrArg (fun w : periodicSobolevHn Lx Ly r => w.val α) e

/-- Bounded evaluation of a higher Sobolev graph as a continuous field. -/
def periodicUnitSobolevToContinuous {k : ℕ} (h : 2 ≤ k) : H k →L[ℝ] C(PeriodicUnitCell, ℝ) :=
  periodicUnitSobolevH2ToContinuous.comp (periodicSobolevHnRestrict 1 1 h)

/-- A continuous representative determines the higher Sobolev jet. -/
theorem periodicUnitSobolevToContinuous_injective {k : ℕ} (h : 2 ≤ k) :
    Function.Injective (periodicUnitSobolevToContinuous h) := by
  have inj : Function.Injective periodicUnitSobolevH2ToContinuous := by
    intro u v huv
    let α : PeriodicDerivativeIndex 2 := ⟨(0,0),by decide⟩
    let ν := (LSV.CommonMarginal.cellMeasure 1).prod (LSV.CommonMarginal.cellMeasure 1)
    have ex : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rw [show ν = LSV.rectangleMeasure 1 1 by
        simp [ν, LSV.CommonMarginal.cellMeasure, LSV.rectangleMeasure]]
      exact LSV.rectangleMeasure_ae_mem 1 1
    have E : u.val α = v.val α := by
      apply Lp.ext
      filter_upwards [periodicUnitSobolevH2ToContinuous_ae u,
        periodicUnitSobolevH2ToContinuous_ae v, ex] with z hu hv hz
      exact (hu hz).symm.trans ((DFunLike.congr_fun huv ⟨z,hz⟩).trans (hv hz))
    exact periodicSobolevHn_value_injective zero_lt_one zero_lt_one 2 E
  exact inj.comp (periodicSobolevHnRestrict_injective zero_lt_one zero_lt_one h)

private def spatialConstant (k : ℕ) (c : ℝ) : H k :=
  smoothPeriodicHigherSobolevLinearMap 1 1 k
    ⟨fun _ => c, contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem restrict_spatialConstant {j k : ℕ} (h : j ≤ k) (c : ℝ) :
    periodicSobolevHnRestrict 1 1 h (spatialConstant k c) = spatialConstant j c :=
  periodicSobolevHnRestrict_on_smooth 1 1 h _

private theorem toContinuous_spatialConstant {k : ℕ} (h : 2 ≤ k) (c : ℝ) (x : PeriodicUnitCell) :
    periodicUnitSobolevToContinuous h (spatialConstant k c) x = c := by
  change periodicUnitSobolevH2ToContinuous (periodicSobolevHnRestrict 1 1 h (spatialConstant k c)) x = c
  rw [restrict_spatialConstant]
  exact periodicUnitSobolevH2ToContinuous_on_smooth _ _

private def timeConstant {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (c : ℝ) : periodicSobolevTimeZ hT s := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let v : C(↥(Icc 0 T), H (s + 1)) := ContinuousMap.const _ (spatialConstant (s + 1) c)
  let w : Lp (H (s + 2)) 2 μ := Lp.const 2 μ (spatialConstant (s + 2) c)
  refine ⟨(v,w),(Analysis.mem_timeContinuousImageGraph_iff hT (lower s) _ _).mpr ?_⟩
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (c := spatialConstant (s + 2) c)] with t ht
  change spatialConstant (s + 1) c = lower s (w t)
  rw [show w t = spatialConstant (s + 2) c from ht, restrict_spatialConstant]

private theorem trace_injective {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :
    Function.Injective (fun w : periodicSobolevTimeZ hT s => w.val.1) := by
  intro u v h
  have eu := (Analysis.mem_timeContinuousImageGraph_iff hT (lower s) _ _).mp u.prop
  have ev := (Analysis.mem_timeContinuousImageGraph_iff hT (lower s) _ _).mp v.prop
  apply Subtype.ext
  refine Prod.ext h (Lp.ext ?_)
  filter_upwards [eu, ev] with t hu hv
  apply periodicSobolevHnRestrict_injective zero_lt_one zero_lt_one (Nat.le_succ (s + 1))
  exact hu.symm.trans ((congrArg (fun z : C(↥(Icc 0 T), H (s + 1)) =>
    z (Analysis.clampTimeInterval hT t)) h).trans hv)

/-- The renormalized copy of the time graph used for Banach-algebra operations. -/
structure PeriodicSobolevTimeAlgebra {T : ℝ} (hT : 0 ≤ T) (s : ℕ) where
  /-- The underlying time graph of an algebra element. -/
  toGraph : periodicSobolevTimeZ hT s

variable {T : ℝ} {hT : 0 ≤ T} {s : ℕ}

private def graphEquiv : PeriodicSobolevTimeAlgebra hT s ≃ periodicSobolevTimeZ hT s where
  toFun := PeriodicSobolevTimeAlgebra.toGraph
  invFun := PeriodicSobolevTimeAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (PeriodicSobolevTimeAlgebra hT s) := graphEquiv.addCommGroup

private def graphAddEquiv : PeriodicSobolevTimeAlgebra hT s ≃+ periodicSobolevTimeZ hT s where
  toEquiv := graphEquiv
  map_add' _ _ := rfl

instance : Module ℝ (PeriodicSobolevTimeAlgebra hT s) := graphAddEquiv.module ℝ

instance : Norm (PeriodicSobolevTimeAlgebra hT s) :=
  ⟨fun w => (4 * (2 : ℝ) ^ (s + 2)) * periodicSobolevTimeZSumNorm w.toGraph⟩

/-- The norm is the specified common rescaling of the sum of the two graph norms. -/
theorem PeriodicSobolevTimeAlgebra.norm_eq (w : PeriodicSobolevTimeAlgebra hT s) :
    ‖w‖ = (4 * (2 : ℝ) ^ (s + 2)) * periodicSobolevTimeZSumNorm w.toGraph := rfl

private theorem core : NormedSpace.Core ℝ (PeriodicSobolevTimeAlgebra hT s) where
  norm_eq_zero_iff w := by
    change (4 * (2 : ℝ) ^ (s + 2)) * (‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖) = 0 ↔ w = 0
    rw [mul_eq_zero, or_iff_right (by positivity : 4 * (2 : ℝ) ^ (s + 2) ≠ 0),
      add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _), norm_eq_zero, norm_eq_zero]
    exact ⟨fun h => graphEquiv.injective (Subtype.ext (Prod.ext h.1 h.2)), fun h => by subst w; exact ⟨rfl,rfl⟩⟩
  norm_nonneg w := by
    change 0 ≤ (4 * (2 : ℝ) ^ (s + 2)) * (‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖)
    positivity
  norm_triangle w z := by
    change (4 * (2 : ℝ) ^ (s + 2)) *
      (‖w.toGraph.val.1 + z.toGraph.val.1‖ + ‖w.toGraph.val.2 + z.toGraph.val.2‖) ≤
      (4 * (2 : ℝ) ^ (s + 2)) * (‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖) +
      (4 * (2 : ℝ) ^ (s + 2)) * (‖z.toGraph.val.1‖ + ‖z.toGraph.val.2‖)
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (norm_add_le w.toGraph.val.1 z.toGraph.val.1)
      (norm_add_le w.toGraph.val.2 z.toGraph.val.2)) (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (s + 2) by positivity)]
  norm_smul c w := by
    have h₁ := norm_smul c w.toGraph.val.1
    have h₂ := norm_smul c w.toGraph.val.2
    change (4 * (2 : ℝ) ^ (s + 2)) * (‖c • w.toGraph.val.1‖ + ‖c • w.toGraph.val.2‖) =
      ‖c‖ * ((4 * (2 : ℝ) ^ (s + 2)) * (‖w.toGraph.val.1‖ + ‖w.toGraph.val.2‖))
    let C : ℝ := 4 * (2 : ℝ) ^ (s + 2)
    let a : ℝ := ‖w.toGraph.val.1‖
    let b : ℝ := ‖w.toGraph.val.2‖
    exact (congrArg₂ (fun u v : ℝ => C * (u + v)) h₁ h₂).trans
      ((congrArg (C * ·) (mul_add ‖c‖ a b).symm).trans (mul_left_comm C ‖c‖ (a + b)))

instance : NormedAddCommGroup (PeriodicSobolevTimeAlgebra hT s) := NormedAddCommGroup.ofCore core
instance : NormedSpace ℝ (PeriodicSobolevTimeAlgebra hT s) := NormedSpace.ofCore (core (hT := hT) (s := s))

private theorem norm_toGraph_le (w : PeriodicSobolevTimeAlgebra hT s) : ‖w.toGraph‖ ≤ ‖w‖ := by
  change ‖w.toGraph‖ ≤ (4 * (2 : ℝ) ^ (s + 2)) * periodicSobolevTimeZSumNorm w.toGraph
  have hc : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (s + 2) := calc
    1 ≤ (4 : ℝ) := by norm_num
    _ = 4 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℝ) ^ (s + 2)) (by norm_num)
  have hn : 0 ≤ periodicSobolevTimeZSumNorm w.toGraph :=
    (norm_nonneg w.toGraph).trans (norm_le_periodicSobolevTimeZSumNorm w.toGraph)
  exact (norm_le_periodicSobolevTimeZSumNorm w.toGraph).trans (le_mul_of_one_le_left hn hc)

private def upperFactor (s : ℕ) : ℝ≥0 := 2 * (4 * 2 ^ (s + 2))

private theorem norm_ofGraph_le (w : periodicSobolevTimeZ hT s) :
    ‖(PeriodicSobolevTimeAlgebra.mk w : PeriodicSobolevTimeAlgebra hT s)‖ ≤ (upperFactor s : ℝ) * ‖w‖ := by
  let C := (4 : ℝ) * (2 : ℝ) ^ (s + 2)
  change C * periodicSobolevTimeZSumNorm w ≤ (2 * C) * ‖w‖
  have hn : 0 ≤ C := by dsimp only [C]; positivity
  exact (mul_le_mul_of_nonneg_left (periodicSobolevTimeZSumNorm_le w) hn).trans_eq
    ((mul_left_comm C 2 ‖w‖).trans (mul_assoc 2 C ‖w‖).symm)

private theorem complete_of_norm_bounds {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [CompleteSpace B] (e : A ≃+ B) (C : ℝ≥0)
    (hf : ∀ a, ‖e a‖ ≤ ‖a‖) (hi : ∀ b, ‖e.symm b‖ ≤ (C : ℝ) * ‖b‖) : CompleteSpace A := by
  have forward : LipschitzWith 1 (⇑e) := LipschitzWith.of_dist_le_mul fun w z => by
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using hf (w - z)
  have reverse : LipschitzWith C (⇑e.symm) := LipschitzWith.of_dist_le_mul fun w z => by
    simpa only [dist_eq_norm, ← map_sub] using hi (w - z)
  exact (e.toEquiv.isUniformEmbedding forward.uniformContinuous reverse.uniformContinuous).isUniformInducing.completeSpace_congr
    e.surjective |>.mpr inferInstance

instance : CompleteSpace (PeriodicSobolevTimeAlgebra hT s) := by
  exact @complete_of_norm_bounds (PeriodicSobolevTimeAlgebra hT s) (periodicSobolevTimeZ hT s)
    (inferInstanceAs (NormedAddCommGroup (PeriodicSobolevTimeAlgebra hT s)))
    (inferInstanceAs (NormedAddCommGroup (periodicSobolevTimeZ hT s)))
    (completeSpace_periodicSobolevTimeZ hT s) graphAddEquiv (upperFactor s) norm_toGraph_le norm_ofGraph_le

private def evaluate (hs : 4 ≤ s) (w : PeriodicSobolevTimeAlgebra hT s)
    (tx : ↥(Icc 0 T) × PeriodicUnitCell) : ℝ :=
  periodicUnitSobolevToContinuous (show 2 ≤ s + 1 by omega) (w.toGraph.val.1 tx.1) tx.2

private theorem evaluate_injective (hs : 4 ≤ s) :
    Function.Injective (evaluate (hT := hT) hs) := by
  intro u v e
  apply graphEquiv.injective
  apply trace_injective hT s
  apply ContinuousMap.ext
  intro t
  apply periodicUnitSobolevToContinuous_injective (show 2 ≤ s + 1 by omega)
  exact ContinuousMap.ext fun x => congrFun e (t,x)

instance : One (PeriodicSobolevTimeAlgebra hT s) := ⟨⟨timeConstant hT s 1⟩⟩

instance [Fact (4 ≤ s)] : Mul (PeriodicSobolevTimeAlgebra hT s) :=
  ⟨fun u v => ⟨periodicSobolevTimeZProduct hT s Fact.out u.toGraph v.toGraph⟩⟩

variable [Fact (4 ≤ s)]

/-- The algebra multiplication is the canonical pointwise product of the time graph. -/
theorem PeriodicSobolevTimeAlgebra.toGraph_mul (u v : PeriodicSobolevTimeAlgebra hT s) :
    (u * v).toGraph = periodicSobolevTimeZProduct hT s Fact.out u.toGraph v.toGraph := rfl

@[simp] private theorem evaluate_one : evaluate (hT := hT) (Fact.out : 4 ≤ s) 1 = 1 := by
  funext tx
  exact toContinuous_spatialConstant _ 1 tx.2

@[simp] private theorem evaluate_mul (u v : PeriodicSobolevTimeAlgebra hT s) :
    evaluate (Fact.out : 4 ≤ s) (u * v) = evaluate Fact.out u * evaluate Fact.out v := by
  funext tx
  have spec := (periodicSobolevTimeZProduct_spec hT s Fact.out u.toGraph v.toGraph).1 tx.1
  change periodicUnitSobolevToContinuous _
    ((periodicSobolevTimeZProduct hT s Fact.out u.toGraph v.toGraph).val.1 tx.1) tx.2 = _
  rw [spec]
  exact DFunLike.congr_fun
    (periodicUnitSobolevProduct_continuousRepresentative s Fact.out (u.toGraph.val.1 tx.1) (v.toGraph.val.1 tx.1)) tx.2

@[simp] private theorem evaluate_add (u v : PeriodicSobolevTimeAlgebra hT s) :
    evaluate (Fact.out : 4 ≤ s) (u + v) = evaluate Fact.out u + evaluate Fact.out v := by
  funext tx
  change periodicUnitSobolevToContinuous _ (u.toGraph.val.1 tx.1 + v.toGraph.val.1 tx.1) tx.2 = _
  rw [map_add]
  rfl

@[simp] private theorem evaluate_zero : evaluate (hT := hT) (Fact.out : 4 ≤ s) 0 = 0 := by
  funext tx
  change periodicUnitSobolevToContinuous _ 0 tx.2 = _
  rw [map_zero]
  rfl

instance : CommRing (PeriodicSobolevTimeAlgebra hT s) where
  __ := (inferInstance : AddCommGroup (PeriodicSobolevTimeAlgebra hT s))
  __ := (inferInstance : One (PeriodicSobolevTimeAlgebra hT s))
  __ := (inferInstance : Mul (PeriodicSobolevTimeAlgebra hT s))
  one_mul u := evaluate_injective Fact.out (by simp)
  mul_one u := evaluate_injective Fact.out (by simp)
  mul_assoc u v w := evaluate_injective Fact.out (by simp only [evaluate_mul, mul_assoc])
  mul_comm u v := evaluate_injective Fact.out (by simp only [evaluate_mul, mul_comm])
  zero_mul u := evaluate_injective Fact.out (by simp)
  mul_zero u := evaluate_injective Fact.out (by simp)
  left_distrib u v w := evaluate_injective Fact.out (by simp only [evaluate_add, evaluate_mul, mul_add])
  right_distrib u v w := evaluate_injective Fact.out (by simp only [evaluate_add, evaluate_mul, add_mul])

instance : NormedCommRing (PeriodicSobolevTimeAlgebra hT s) where
  __ := (inferInstance : CommRing (PeriodicSobolevTimeAlgebra hT s))
  __ := (inferInstance : NormedAddCommGroup (PeriodicSobolevTimeAlgebra hT s))
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le u v := by
    let C := (4 : ℝ) * (2 : ℝ) ^ (s + 2)
    change C * periodicSobolevTimeZSumNorm (periodicSobolevTimeZProduct hT s Fact.out u.toGraph v.toGraph) ≤
      (C * periodicSobolevTimeZSumNorm u.toGraph) * (C * periodicSobolevTimeZSumNorm v.toGraph)
    calc
      _ ≤ C * (C * (periodicSobolevTimeZSumNorm u.toGraph * periodicSobolevTimeZSumNorm v.toGraph)) :=
        mul_le_mul_of_nonneg_left (periodicSobolevTimeZProduct_spec hT s Fact.out u.toGraph v.toGraph).2.2
          (by dsimp only [C]; positivity)
      _ = _ := by ac_rfl

@[simp] private theorem evaluate_smul (c : ℝ) (u : PeriodicSobolevTimeAlgebra hT s) :
    evaluate (Fact.out : 4 ≤ s) (c • u) = c • evaluate Fact.out u := by
  funext tx
  change periodicUnitSobolevToContinuous _ (c • u.toGraph.val.1 tx.1) tx.2 = _
  rw [map_smul]
  rfl

instance : Algebra ℝ (PeriodicSobolevTimeAlgebra hT s) := Algebra.ofModule
  (fun c u v => evaluate_injective Fact.out (by simp only [evaluate_mul, evaluate_smul, smul_mul_assoc]))
  (fun c u v => evaluate_injective Fact.out (by simp only [evaluate_mul, evaluate_smul, mul_smul_comm]))

instance : NormedAlgebra ℝ (PeriodicSobolevTimeAlgebra hT s) := ⟨norm_smul_le⟩

instance : Nontrivial (PeriodicSobolevTimeAlgebra hT s) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  let t : ↥(Icc 0 T) := ⟨0, le_rfl, hT⟩
  let x : PeriodicUnitCell := ⟨(0,0), ⟨le_rfl,zero_le_one⟩, ⟨le_rfl,zero_le_one⟩⟩
  have bad : (1 : ℝ) = 0 := by
    simpa only [evaluate_one, evaluate_zero, Pi.one_apply, Pi.zero_apply] using
      congrArg (fun w : PeriodicSobolevTimeAlgebra hT s => evaluate Fact.out w (t,x)) h
  exact one_ne_zero bad

/-- The normalized perturbation `1 + x` has a convergent inverse series on the unit ball. -/
theorem PeriodicSobolevTimeAlgebra.hasFPowerSeriesOnBall_inverse_one_add :
    let A := PeriodicSobolevTimeAlgebra hT s
    HasFPowerSeriesOnBall (fun x : A => (1 + x)⁻¹ʳ) (alternatingGeometricSeries ℝ A) 0 1 :=
  _root_.hasFPowerSeriesOnBall_inverse_one_add ℝ _

/-- The inverse perturbation satisfies the V13 bound `‖1‖ + 2` on the half-ball. -/
theorem PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le
    (x : PeriodicSobolevTimeAlgebra hT s) (hx : ‖x‖ ≤ 1 / 2) :
    IsUnit (1 + x) ∧ ‖(1 + x)⁻¹ʳ‖ ≤ ‖(1 : PeriodicSobolevTimeAlgebra hT s)‖ + 2 := by
  have h : ‖-x‖ < 1 := by rw [norm_neg]; linarith
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle (n : ℕ) : ‖(-x) ^ (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n :=
    (norm_pow_le' _ (Nat.succ_pos n)).trans <|
      (pow_le_pow_left₀ (norm_nonneg (-x)) (show ‖-x‖ ≤ (1 / 2 : ℝ) by simpa only [norm_neg] using hx) (n + 1)).trans <| by
        rw [pow_succ]
        exact mul_le_of_le_one_right (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity) (by norm_num)
  have heg : Summable (fun n : ℕ => ‖(-x) ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeo
  have hb : ‖∑' n : ℕ, (-x) ^ (n + 1)‖ ≤ 2 := by
    refine (norm_tsum_le_tsum_norm heg).trans ((heg.tsum_le_tsum hle hgeo).trans_eq ?_)
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  rw [← sub_neg_eq_add, NormedRing.inverse_one_sub _ h]
  refine ⟨(Units.oneSub (-x) h).isUnit, ?_⟩
  change ‖∑' n : ℕ, (-x) ^ n‖ ≤ _
  have ee := (summable_geometric_of_norm_lt_one h).sum_add_tsum_nat_add 1
  rw [← ee, Finset.sum_range_one, pow_zero]
  exact (norm_add_le _ _).trans (add_le_add_right hb _)
/-- Evaluation of the pointwise periodic representative at one time and
one point of the spatial cell. -/
def PeriodicSobolevTimeAlgebra.evalAlgHom (tx : ↥(Icc 0 T) × PeriodicUnitCell) :
    PeriodicSobolevTimeAlgebra hT s →ₐ[ℝ] ℝ where
  toFun := fun w => evaluate (Fact.out : 4 ≤ s) w tx
  map_zero' := congrFun evaluate_zero tx
  map_one' := congrFun evaluate_one tx
  map_add' u v := congrFun (evaluate_add u v) tx
  map_mul' u v := congrFun (evaluate_mul u v) tx
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, evaluate_smul, evaluate_one]
    exact mul_one c

end
end DufetelleMath.MathematicalFinance
