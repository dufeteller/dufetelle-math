import Examples.V13SyntheticScale.Reference
import DufetelleMath.MathematicalFinance.TransportPutPieces
import Foundations.MeasureTheory.RationalCutGrid
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

open DufetelleMath.MathematicalFinance DufetelleMath.Optimization
open scoped BigOperators

/-! The four exact outer programs of the synthetic benchmark. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace DufetelleMath.Examples.V13SyntheticScale

open DufetelleMath.MeasureTheory

abbrev strikeCount (r : ℕ) : ℕ := 10*2^r+1

def normalizedStrike (r : ℕ) (i : StrikeIndex r) : ℚ := strike r i/4400

theorem normalizedStrike_strictMono (r : ℕ) : StrictMono (normalizedStrike r) := by
  intro i j hij
  have h : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hij
  unfold normalizedStrike strike
  gcongr

/-- The recall strike is already a quoted strike at every refinement. -/
theorem recall_is_quoted (r : ℕ) : ∃ i : StrikeIndex r, normalizedStrike r i = 1 := by
  let i : StrikeIndex r := ⟨5*2^r, by omega⟩
  refine ⟨i,?_⟩
  change (3900+100*((5*2^r : ℕ) : ℚ)/2^r)/4400 = 1
  push_cast
  field_simp
  norm_num

/-- The loss strike is a separate terminal cut on all four benchmark grids. -/
theorem loss_is_not_quoted (r : ℕ) (hr : r ≤ 3) (i : StrikeIndex r) :
    normalizedStrike r i ≠ 9/10 := by
  intro h
  have h' : (5*i.val : ℚ) = 3*2^r := by
    unfold normalizedStrike strike at h
    field_simp at h
    linarith only [h]
  have hNat : 5*i.val = 3*2^r := by exact_mod_cast h'
  interval_cases r <;> norm_num at hNat <;> omega

def firstGrid (r : ℕ) : RationalCutGrid (strikeCount r) where
  cut := Fin.cons 0 (normalizedStrike r)
  zero := rfl
  increasing := Fin.strictMono_cons.mpr ⟨fun i => div_pos
    ((by norm_num : (0 : ℚ) < 3900).trans_le (strike_grid_bounds r i).1) (by norm_num),
    normalizedStrike_strictMono r⟩

private def lossSlot (r : ℕ) : Fin (strikeCount r+1+1) :=
  ⟨(3*2^r)/5+2,by
    have h := Nat.div_le_self (3*2^r) 5
    change (3*2^r)/5+2 < 10*2^r+1+1+1
    omega⟩

def lastGrid (r : ℕ) (hr : r ≤ 3) : RationalCutGrid (strikeCount r+1) where
  cut := (lossSlot r).insertNth (9/10) (firstGrid r).cut
  zero := by interval_cases r <;> rfl
  increasing := (Fin.strictMono_insertNth_iff _ _ _).mpr
    ⟨(firstGrid r).increasing,
      by interval_cases r <;> decide +kernel,
      by interval_cases r <;> decide +kernel⟩

private theorem verifyThreshold_of_grid_cut {n : ℕ} (g : RationalCutGrid n)
    (i j : Fin (n+1)) : (g.cell i).verifyThreshold (g.cut j) = true := by
  by_cases h : j ≤ i
  · have h' := g.increasing.monotone h
    simp [HalfOpenCell.verifyThreshold,RationalCutGrid.cell,h']
  · have hi : i < j := lt_of_not_ge h
    have hx : i.val+1 < n+1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) j.isLt
    have hj : (⟨i.val+1,hx⟩ : Fin (n+1)) ≤ j := hi
    have h' := g.increasing.monotone hj
    simp [HalfOpenCell.verifyThreshold,RationalCutGrid.cell,hx,h']

theorem normalizedStrike_firstGrid_threshold (r : ℕ) (k : StrikeIndex r)
    (i : Fin (strikeCount r+1)) : ((firstGrid r).cell i).verifyThreshold (normalizedStrike r k) = true := by
  exact verifyThreshold_of_grid_cut (firstGrid r) i k.succ

theorem normalizedStrike_lastGrid_threshold (r : ℕ) (hr : r ≤ 3) (k : StrikeIndex r)
    (i : Fin (strikeCount r+1+1)) :
    ((lastGrid r hr).cell i).verifyThreshold (normalizedStrike r k) = true := by
  have h := verifyThreshold_of_grid_cut (lastGrid r hr) i ((lossSlot r).succAbove k.succ)
  simpa [lastGrid,firstGrid] using h

def autocall : ThresholdPayoff :=
  .initialAtLeast 1
    (.terminalAtLeast (9/10) (.affine 0 (98/100)) (.affine ((27/25)*(98/100)) 0))
    (.affine ((26/25)*(99/100)) 0)

def signedAutocall (side : Bool) : ThresholdPayoff := if side then autocall.scale (-1) else autocall

theorem signedAutocall_verifyPieces (r : ℕ) (hr : r ≤ 3) (side : Bool) :
    (signedAutocall side).verifyPieces (firstGrid r).cell (lastGrid r hr).cell = true := by
  have h₁ (i : Fin (strikeCount r+1)) : ((firstGrid r).cell i).verifyThreshold 1 = true := by
    obtain ⟨j,hj⟩ := recall_is_quoted r
    rw [← hj]
    exact normalizedStrike_firstGrid_threshold r j i
  have h₂ (j : Fin (strikeCount r+1+1)) : ((lastGrid r hr).cell j).verifyThreshold (9/10) = true := by
    have h := verifyThreshold_of_grid_cut (lastGrid r hr) j (lossSlot r)
    simpa [lastGrid] using h
  cases side <;> simp [signedAutocall,ThresholdPayoff.verifyPieces,autocall,
    ThresholdPayoff.verify,ThresholdPayoff.scale,h₁,h₂]

def normalizedBand {r : ℕ} (k : QuoteIndex r) : Interval ℚ :=
  let scale := discount k.1*4400
  ⟨some ((fastMidpoint k-1/4)/scale), some ((fastMidpoint k+1/4)/scale)⟩

theorem normalizedBand_from_reference {r : ℕ} (k : QuoteIndex r) :
    normalizedBand k =
      ⟨some ((midpoint k-1/4)/(discount k.1*4400)),
        some ((midpoint k+1/4)/(discount k.1*4400))⟩ := by
  rw [normalizedBand,fastMidpoint_eq]

/-- The exact outer transport matrix for two models with one common
marginal block, as used in the synthetic refinement benchmark. -/
def outer (r : ℕ) (hr : r ≤ 3) :
    TransportProgram ℚ Unit Bool (Fin (strikeCount r + 1)) (Fin (strikeCount r+1+1))
      (QuoteIndex r) Empty where
  initialCell := (firstGrid r).cell
  terminalCell := (lastGrid r hr).cell
  block _ := ()
  quote k :=
    if k.1 = 0 then MarginalPieces.firstPut (firstGrid r).cell (normalizedStrike r k.2)
    else MarginalPieces.lastPut (lastGrid r hr).cell (normalizedStrike r k.2)
  quoteBand _ := normalizedBand
  signal s _ := s.elim
  signalBand s := s.elim
  payoff h := (signedAutocall h).pieces (firstGrid r).cell (lastGrid r hr).cell

abbrev OuterColumn (r : ℕ) :=
  TransportColumns Unit Bool (Fin (strikeCount r+1)) (Fin (strikeCount r+1+1) × Bool)
    (Fin (strikeCount r+1) × (Fin (strikeCount r+1+1) × Bool))

abbrev OuterRow (r : ℕ) :=
  TransportRows Unit Bool (Fin (strikeCount r+1)) (Fin (strikeCount r+1+1))
    (QuoteIndex r) Empty

/-- The terminal first-cell ceiling is the unused inequality 0 ≤ 0
on the unbounded first-date tail. It is omitted in the sparse solver. -/
theorem outer_vacuous_tail_row (r : ℕ) (hr : r ≤ 3) :
    let row : OuterRow r := .inl ((),.inr (.inl (Fin.last (strikeCount r),true)))
    (∀ c, (outer r hr).linearProblem.matrix row c = 0) ∧
      ((outer r hr).linearProblem.rows row).lower = none ∧
      ((outer r hr).linearProblem.rows row).upper = some 0 := by
  interval_cases r <;> exact ⟨fun _ => rfl,rfl,rfl⟩

theorem outer_columns (r : ℕ) :
    Fintype.card (OuterColumn r) = 4*(strikeCount r)^2+16*strikeCount r+14 := by
  simp only [OuterColumn,TransportColumns,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit,Fintype.card_bool,one_mul]
  ring

theorem outer_rows_without_vacuous_tail (r : ℕ) :
    Fintype.card (OuterRow r)-1 = 12*strikeCount r+15 := by
  simp only [OuterRow,TransportRows,QuoteIndex,StrikeIndex,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit,Fintype.card_bool,Fintype.card_empty,one_mul,add_zero]
  change (2 + ((strikeCount r+1)*2 + 2*strikeCount r) +
    2*((strikeCount r+1+1)*2+(strikeCount r+1)*2))-1 = _
  have h : 2 + ((strikeCount r+1)*2 + 2*strikeCount r) +
    2*((strikeCount r+1+1)*2+(strikeCount r+1)*2) = 12*strikeCount r+16 := by ring
  rw [h]
  omega

theorem benchmark_dimensions :
    (List.range 4).map (fun r =>
      (strikeCount r,Fintype.card (OuterColumn r),Fintype.card (OuterRow r)-1)) =
      [(11,674,147),(21,2114,267),(41,7394,507),(81,27554,987)] := by
  simp_rw [outer_columns,outer_rows_without_vacuous_tail]
  decide +kernel

end DufetelleMath.Examples.V13SyntheticScale
