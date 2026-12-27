import DufetelleMath.MathematicalFinance.CIRPerturbedPhysicalBranches
import DufetelleMath.MathematicalFinance.CIRPerturbedAdmissibility
import DufetelleMath.MathematicalFinance.CIRFrozenReferenceCorrelation

/-! Initial intervals with synchronized state, scalar and coefficient bounds. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

section General

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The state radius is common to the initial intervals. Each interval has
a joint market and coefficient ball with its own Taylor estimates. -/
def HasCIRInitialPerturbedMarkets (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPerturbedJetBranch hν hr ht n (fun h u x w y =>
      (IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a₀ ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u)

theorem HasCIRInitialPerturbedBranches.weakMarket (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ)
    (q c : B) (Q C : ℝ) (P : P₀) (stationary : Bool) (τ r δ : ℝ)
    (hδ : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (sol : HasCIRInitialPerturbedBranches hν hr n hs a₀ ξ q c Q C P stationary τ) :
    HasCIRInitialPerturbedMarkets hν hr n hs a₀ ξ q c P stationary τ r δ := by
  obtain ⟨H,R,_,hR,h⟩ := sol
  refine ⟨hδ,R,hR,?_⟩
  intro t ht hτ
  have hm := HasCIRPerturbedPhysicalBranch.weakMarket hν hr ht n hs a₀ ξ q c Q C (P t) H stationary R
    (h t ht hτ)
  have he := HasCIRPerturbedMarketRealization.signed hν hr ht n hs a₀ ξ q c (P t) stationary R hm
  have lift := HasCIRPerturbedJetBranch.coefficients hν hr ht n
    (P := fun h u x w y => IsCIRStateRadius hν hr ht n R x ∧
      IsCIRSignedPerturbedState hν hr ht n hs a₀ ξ q c (P t) stationary R h u x w y) hδ
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`he].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The conclusion does not have the requested type"
    return proof

end General

section References

open scoped ContDiff
open DufetelleMath.Analysis

variable {a b ν rate ξ r T₀ : ℝ}

local notation "I" => Icc (0 : ℝ) T₀
local notation "Loc[" w "]" => ∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)
local notation "finite[" h "," k "," w "]" => fun j : ℤ =>
  cirEnergyMeasure_locallyFinite (zero_lt_one.trans h) k (j : ℝ) w

/-- For the fixed point at the compensated reference, no shrinkage of the
time horizon is needed. The variance cutoff does not depend on the order. -/
theorem cirCompensatedGaussian_perturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (ha₀ : a < cirCompensatedGaussianFrozenCap hb hν hr hξ)
    (hT₀ : 0 < T₀) (n : ℕ) (hn : 2 ≤ n) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ δ : ℝ, (∀ (t : I) (x : ℝ),
      |cirGaussianCompensatedCorrelationPath (T := T₀) ha.le hb.le ν ξ (ν/rate) t x| ≤ 1/2) ∧
      HasCIRInitialPerturbedMarkets hν hr n (Nat.le_succ_of_le hn) a ξ
      (cirGaussianLogScoreJet ha.le hb.le hT₀.le) (cirGaussianCovarianceJet ha.le hb.le hT₀.le ν)
      (cirCompensatedJetFamily hν hr T₀ ha hb.le ξ) false T₀ (1/2) δ := by
  intro inst₀ inst₁
  have H := exists_cirCompensatedGaussianGardingInputs hb.le hν hξ hr
  have hA : a ≤ H.choose := ha₀.le.trans (min_le_right _ _)
  obtain ⟨_,_,_,_,_,_,_,_,_,hbound⟩ := H.choose_spec
  have ha' := (ha₀.trans_le (cirCompensatedGaussianFrozenCap_le hb hν hr hξ)).trans_le
    (cirCompensatedGaussianLocalBaseCap_le hb hν hr hξ)
  obtain ⟨Q,C,_,_,sol⟩ := cirCompensatedGaussian_perturbedPhysicalBranches ha hb hν hr hξ ha' hT₀ n hn
  obtain ⟨δ,hδ⟩ := exists_cirPerturbedCoefficientBall hν hr hξ (show (1:ℝ)/2 < 1 by norm_num)
  exact ⟨δ,fun t x => (hbound ha hA t x 0).2.1,HasCIRInitialPerturbedBranches.weakMarket hν hr
    n _ a ξ _ _ Q C _ false T₀ (1/2) δ hδ sol⟩

/-- At the stationary reference with pointwise continuous correlation in time,
the physical source fixed point is analytic and locally unique up to a positive
time. The same cutoff is used for every price order. -/
theorem cirPointwiseStationary_perturbedMarkets (ha : 0 < a) (hb : 1 < b)
    (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hT₀ : 0 < T₀) (ρ : I → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (ha₀ : a < cirStationaryPointwiseVarianceCap hb hν hr hξ hr₀ hr₁ ρ)
    (s : ℕ) (hs : 4 ≤ s) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let _ : Loc[false] := finite[hν,hr,false]
    let _ : Loc[true] := finite[hν,hr,true]
    ∃ τ δ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRInitialPerturbedMarkets hν hr (s-1) (by omega) a ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a ξ hT₀.le ρ)
      (cirPointwiseStationaryJetFamily ha hb hν hr ξ ρ) true τ r δ := by
  intro inst₀ inst₁
  obtain ⟨τ,hτ,hle,sol⟩ := cirPointwiseStationary_perturbedPhysicalBranches ha hb hν hr hξ
    hr₀ hr₁ hT₀ ρ ht hρb ha₀ s hs hM hρ hρB
  obtain ⟨δ,hδ⟩ := exists_cirPerturbedCoefficientBall hν hr hξ hr₁
  exact ⟨τ,δ,hτ,hle,HasCIRInitialPerturbedBranches.weakMarket hν hr (s-1) _ a ξ _ _ _ _ _
    true τ r δ hδ sol⟩

end References

end DufetelleMath.MathematicalFinance
