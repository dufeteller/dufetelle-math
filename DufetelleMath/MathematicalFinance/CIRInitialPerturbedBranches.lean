import DufetelleMath.MathematicalFinance.CIRPerturbedPhysicalBranch
import DufetelleMath.MathematicalFinance.CIRPointwisePhysicalInverse
import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverse

/-! Initial-interval perturbed branches for the two reference families. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T₀ a₀ b ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- The duration and state radius are uniform on the initial intervals.
The neighborhood of the coefficient parameters may depend on the interval. -/
def HasCIRInitialPerturbedBranches (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B) (Q C : ℝ)
    (P : P₀) (stationary : Bool) (τ : ℝ) : Prop :=
  ∃ H r : ℝ, 0 ≤ H ∧ 0 < r ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPerturbedPhysicalBranch hν hr ht n hs a₀ ξ q c Q C (P t) H stationary r

/-- With the pure center defect set to zero, there is no further restriction
on the horizon in the normalized source fixed point. -/
theorem HasCIRHigherPhysicalInverse.compensatedPerturbedBranches
    (n : ℕ) (hn : 2 ≤ n) (a₀ ξ : ℝ) (q c : B) (Q C : ℝ) (P : P₀)
    (hi : HasCIRHigherPhysicalInverse hν hr T₀ n P)
    (hjets : ∀ μ, IsCIRBoundedPriceJet μ q (n+1) Q ∧ IsCIRBoundedPriceJet μ c (n+2) C) :
    HasCIRInitialPerturbedBranches hν hr n (Nat.le_succ_of_le hn) a₀ ξ q c Q C P false T₀ := by
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T₀ n P hi
  obtain ⟨r,d,ε,hrad,_⟩ := exists_cirPhysicalBranchRadius hν hr n a₀ Q C hH zero_lt_one
  refine ⟨H,r,hH,hrad.1.state_pos,?_⟩
  intro t ht _
  have hj := hjets (volume.restrict (Ioc 0 t.val))
  exact cirPairedEnergyJet_perturbedPhysicalBranch hν hr ht n (Nat.le_succ_of_le hn) a₀ ξ
    q c Q C (P t) H false r d ε hn hj.1 hj.2 hrad.1 (hsol t ht.le) (fun h => False.elim (Bool.false_ne_true h))

variable (hT₀ : 0 < T₀) (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ)

/-- The stationary center has norm at most a fixed constant times the square root
of the duration. Thus the same state radius works up to a positive time. -/
theorem HasCIRHigherPhysicalInverse.stationaryPerturbedBranches (a₀ ξ : ℝ) (hb : 1 ≤ b)
    (ht : ∀ x, Continuous (fun t => ρ t x)) (n : ℕ) (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < n+1+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ n+1+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M)
    (P : P₀) (hi : HasCIRHigherPhysicalInverse hν hr T₀ n P) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ HasCIRInitialPerturbedBranches hν hr n (Nat.le_succ_of_le hn) a₀ ξ
      (cirStationaryPriceScoreJet b) (cirPointwiseCovarianceJet ν rate a₀ ξ hT₀.le ρ)
      (cirStationaryPriceScoreJetBound b (n+1)) (|ξ * Real.sqrt (a₀ * rate / ν)| * M) P true τ := by
  let Q := cirStationaryPriceScoreJetBound b (n+1)
  let C := |ξ * Real.sqrt (a₀ * rate / ν)| * M
  obtain ⟨H,hH,hsol⟩ := HasCIRHigherPhysicalInverse.stateSolutionMaps hν hr T₀ n P hi
  obtain ⟨r,d,ε,hrad,_⟩ := exists_cirPhysicalBranchRadius hν hr n a₀ Q C hH zero_lt_one
  obtain ⟨τ,hτ,hle,hsmall⟩ := exists_cirShortDuration hT₀ hH
    (cirStationaryPureCenterBudget_nonneg hν hr a₀ ξ b n M) hrad.1.forcing_pos
  refine ⟨τ,hτ,hle,H,r,hH,hrad.1.state_pos,?_⟩
  intro t ht' hτ'
  have hs := Nat.le_succ_of_le hn
  let μ := volume.restrict (Ioc 0 t.val)
  refine cirPairedEnergyJet_perturbedPhysicalBranch hν hr ht' n hs a₀ ξ _ _ Q C (P t) H true r d ε hn
    (isCIRBoundedPriceJet_stationaryScore hb (n+1) μ)
    (isCIRBoundedPriceJet_pointwiseCovariance μ ν rate a₀ ξ hT₀.le ρ ht (n+1) hM hρ hρB)
    hrad.1 (hsol t ht'.le) ?_
  intro _ y hy
  have hz := cirScalarPriceTimeAlgebra_one_center ht' n hs
  exact (mul_le_mul_of_nonneg_left
    (hz.norm_stationaryPureSource_le hν hr a₀ ξ hb hT₀.le ρ ht n hM hρ hρB hy) hH).trans
    (hsmall t.val hτ')

end DufetelleMath.MathematicalFinance
