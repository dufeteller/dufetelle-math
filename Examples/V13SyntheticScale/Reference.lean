import DufetelleMath.MathematicalFinance.RationalPathTree
import Mathlib.Tactic

/-! Exact synthetic reference inputs for the V13 scaling experiment. -/

open DufetelleMath.MathematicalFinance DufetelleMath.Probability DufetelleMath.Optimization
open MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option maxRecDepth 4096

namespace DufetelleMath.Examples.V13SyntheticScale

abbrev First := Fin 81
abbrev Shock := Fin 41
abbrev Path := First × Shock
abbrev StrikeIndex (refinement : ℕ) := Fin (10 * 2^refinement + 1)
abbrev QuoteIndex (refinement : ℕ) := Fin 2 × StrikeIndex refinement

/-- The first fixing moves uniformly through the specified 81 levels. -/
def first (i : First) : ℚ := 3600+20*(i.val : ℚ)

/-- The 41 uniform, independent second-fixing increments. -/
def increment (j : Shock) : ℚ := -400+20*(j.val : ℚ)

def tree : RationalPathTree First Path where
  initial := first
  node := Prod.fst
  terminal p := first p.1+increment p.2
  mass _ := 1/3321

private theorem sum_increment : ∑ j : Shock, increment j = 0 := by decide +kernel

/-- The exact reference tree has unit mass and zero conditional
mean increment at each of its 81 initial nodes. -/
theorem tree_verify : tree.verify = true := by
  refine Bool.and_eq_true_iff.mpr ⟨(verifyRationalLaw_eq_true _).2 ⟨?_,?_⟩,?_⟩
  · intro p
    change 0 ≤ (1/3321 : ℚ)
    norm_num
  · change ∑ _ : Path, (1/3321 : ℚ) = 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod]
    simp only [Fintype.card_fin,nsmul_eq_mul]
    norm_num
  · have hRow (i : First) : (∑ p : Path, if tree.node p = i then
        tree.mass p*(tree.terminal p-tree.initial i) else 0) = 0 := by
      change ∑ p : First × Shock, (if p.1 = i then (1/3321 : ℚ) *
        (first p.1 + increment p.2 - first i) else 0) = 0
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [ite_true,add_sub_cancel_left, ← Finset.mul_sum, sum_increment, mul_zero]
      · intro b _ hb
        simp [hb]
      · simp
    exact @decide_eq_true _ Fintype.decidableForallFintype hRow

theorem tree_first_mean : tree.price (fun x _ => x) = 4400 := by
  have h : ∑ i : First, first i = 81*4400 := by decide +kernel
  change ∑ p : First × Shock, (1/3321 : ℚ)*first p.1 = 4400
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [← mul_assoc]
  rw [← Finset.mul_sum,h]
  norm_num

theorem tree_last_mean : tree.price (fun _ y => y) = 4400 := by
  calc
    _ = tree.price (fun x _ => x) + (1/3321 : ℚ)*∑ j : Shock, (81 : ℚ)*increment j := by
      change ∑ p : First × Shock, (1/3321 : ℚ)*(first p.1+increment p.2) =
        (∑ p : First × Shock, (1/3321 : ℚ)*first p.1) +
          (1/3321 : ℚ)*∑ j : Shock, (81 : ℚ)*increment j
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,add_right_inj,← Finset.mul_sum,Fintype.sum_prod_type_right]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    _ = 4400 := by rw [tree_first_mean,← Finset.mul_sum,sum_increment,mul_zero,mul_zero,add_zero]

/-- Each challenge level halves the uniform strike step taking both
endpoints, so the grid sizes are 11, 21, 41 and 81. -/
def strike (r : ℕ) (i : StrikeIndex r) : ℚ := 3900+100*(i.val : ℚ)/2^r

theorem strike_mono_refinement (r : ℕ) (i : StrikeIndex r) :
    ∃ j : StrikeIndex (r+1), strike (r+1) j = strike r i := by
  have hi : i.val ≤ 10*2^r := Nat.le_of_lt_succ i.isLt
  let j : StrikeIndex (r+1) := ⟨2*i.val, by
    rw [pow_succ]
    omega⟩
  refine ⟨j,?_⟩
  have hp : (2 : ℚ)^r ≠ 0 := by positivity
  change 3900+100*((2*i.val : ℕ) : ℚ)/2^(r+1) = 3900+100*(i.val : ℚ)/2^r
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp

theorem strike_grid_bounds (r : ℕ) (i : StrikeIndex r) :
    3900 ≤ strike r i ∧ strike r i ≤ 4900 := by
  have h : (i.val : ℚ) ≤ 10*(2 : ℚ)^r := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hp : (0 : ℚ) < 2^r := by positivity
  refine ⟨show 3900 ≤ strike r i from by
    unfold strike
    exact le_add_of_nonneg_right (by positivity),?_⟩
  unfold strike
  have hi : (100*(i.val : ℚ))/2^r ≤ 1000 := by
    apply (div_le_iff₀ hp).2
    linarith only [h]
  linarith only [hi]

def discount (date : Fin 2) : ℚ := if date = 0 then 99/100 else 98/100

def putPayoff (date : Fin 2) (K x y : ℚ) : ℚ :=
  discount date * max 0 (K-(if date = 0 then x else y))

def midpoint {r : ℕ} (k : QuoteIndex r) : ℚ :=
  tree.price (putPayoff k.1 (strike r k.2))

/-- These are half-point full spreads in raw discounted index units. -/
def market (r : ℕ) : RationalTwoTimeMarket (QuoteIndex r) where
  payoff k := putPayoff k.1 (strike r k.2)
  quote k := ⟨some (midpoint k-1/4), some (midpoint k+1/4)⟩

theorem market_spread {r : ℕ} (k : QuoteIndex r) :
    ((market r).quote k).upper.getD 0-((market r).quote k).lower.getD 0 = 1/2 := by
  change midpoint k+1/4-(midpoint k-1/4) = _
  ring

theorem market_admissible (r : ℕ) : (market r).Admissible tree.toTree := by
  refine ⟨tree.isMartingale_of_verify tree_verify,fun k => ?_⟩
  rw [tree.price_toTree]
  change (some (midpoint k-1/4) : Option ℚ).elim True (· ≤ midpoint k) ∧
    (some (midpoint k+1/4) : Option ℚ).elim True (midpoint k ≤ ·)
  simp only [Option.elim_some]
  constructor <;> linarith

/-- A genuine martingale realizes all raw synthetic quotes and its
discounted put expectations are exactly their midpoints. -/
theorem market_realization (r : ℕ) :
    let hl := tree.isMartingale_of_verify tree_verify
    let law := hl.1.toMeasure
    Martingale tree.toTree.process RationalTwoTimeLaw.filtration law ∧
      ∀ k : QuoteIndex r,
        (∫ p : First × Path, ((market r).payoff k (first p.1)
          (tree.terminal p.2) : ℝ) ∂law) = (midpoint k : ℝ) := by
  intro hl law
  refine ⟨RationalTwoTimeLaw.martingale hl, fun k => ?_⟩
  have h := RationalTwoTimeMarket.integral_eq_price hl ((market r).payoff k)
  rw [tree.price_toTree] at h
  exact h

abbrev TerminalIndex := Fin 121

def terminalIndex (p : Path) : TerminalIndex :=
  ⟨p.1.val+p.2.val,by have h := p.1.isLt; have h' := p.2.isLt; omega⟩

def terminalCount (k : TerminalIndex) : ℕ := min 81 (k.val+1) - (k.val-40)

theorem terminalCount_eq_fiber (k : TerminalIndex) :
    ((Finset.univ : Finset Path).filter fun p => terminalIndex p = k).card = terminalCount k := by
  rw [terminalCount,← Nat.card_Ico]
  apply Finset.card_bij (fun p _ => p.1.val)
  · intro p hp
    have h := congrArg Fin.val (Finset.mem_filter.mp hp).2
    change p.1.val+p.2.val = k.val at h
    rw [Finset.mem_Ico]
    have hx := p.1.isLt
    have hy := p.2.isLt
    omega
  · intro p hp q hq hpq
    have h := congrArg Fin.val (Finset.mem_filter.mp hp).2
    have h' := congrArg Fin.val (Finset.mem_filter.mp hq).2
    change p.1.val+p.2.val = k.val at h
    change q.1.val+q.2.val = k.val at h'
    exact Prod.ext (Fin.ext hpq) (Fin.ext (by omega))
  · intro x hx
    rw [Finset.mem_Ico] at hx
    let p : Path := (⟨x,by omega⟩,⟨k.val-x,by omega⟩)
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ p, Fin.ext ?_⟩,rfl⟩
    change x+(k.val-x) = k.val
    omega

private def putNumerator (r : ℕ) (i : StrikeIndex r) (x : ℕ) : ℕ :=
  3900*2^r+100*i.val-x*2^r

private theorem putNumerator_eq (r : ℕ) (i : StrikeIndex r) (x : ℕ) :
    max 0 (strike r i-(x : ℚ)) = (putNumerator r i x : ℚ)/2^r := by
  let a : ℕ := 3900*2^r+100*i.val
  let b : ℕ := x*2^r
  have hp : (0 : ℚ) < 2^r := by positivity
  have h : strike r i-(x : ℚ) = ((a : ℚ)-(b : ℚ))/2^r := by
    unfold strike
    dsimp only [a,b]
    push_cast
    field_simp
  rw [h]
  change max 0 (((a : ℚ)-(b : ℚ))/2^r) = ((a-b : ℕ) : ℚ)/2^r
  by_cases hab : b ≤ a
  · rw [Nat.cast_sub hab,max_eq_right]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) hp.le
  · have hab' : a ≤ b := le_of_not_ge hab
    rw [Nat.sub_eq_zero_of_le hab',Nat.cast_zero,zero_div,max_eq_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hab')) hp.le

/-- Exact midpoints evaluated with integer payoff numerators and a
single rational division. The terminal convolution has 121 terms. -/
def fastMidpoint {r : ℕ} (k : QuoteIndex r) : ℚ :=
  let total : ℕ :=
    if k.1 = 0 then
      41*∑ i : First, putNumerator r k.2 (3600+20*i.val)
    else
      ∑ j : TerminalIndex, terminalCount j * putNumerator r k.2 (3200+20*j.val)
  discount k.1*(total : ℚ)/(3321*2^r)

theorem fastMidpoint_eq {r : ℕ} (k : QuoteIndex r) : fastMidpoint k = midpoint k := by
  change _ = ∑ p : Path, (1/3321 : ℚ)*putPayoff k.1 (strike r k.2) (first p.1)
    (first p.1+increment p.2)
  by_cases hd : k.1 = 0
  · simp only [fastMidpoint,hd,ite_true,putPayoff]
    have hp (i : First) : first i = ((3600+20*i.val : ℕ) : ℚ) := by
      simp [first,Nat.cast_add,Nat.cast_mul]
    simp_rw [hp,putNumerator_eq]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    have hfactor (x : ℚ) :
        (41 : ℚ)*(1/3321*(discount 0*(x/2^r))) =
          (discount 0*41/(3321*2^r))*x := by field_simp
    simp_rw [hfactor, ← Finset.mul_sum]
    field_simp
  · simp only [fastMidpoint,hd,ite_false,putPayoff]
    have hp (p : Path) :
        first p.1+increment p.2 = ((3200+20*(terminalIndex p).val : ℕ) : ℚ) := by
      simp only [first,increment,terminalIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp_rw [hp,putNumerator_eq]
    rw [← Finset.sum_fiberwise_of_maps_to
      (f := fun p => (1/3321 : ℚ)*(discount k.1 * ((putNumerator r k.2
        (3200+20*(terminalIndex p).val) : ℚ)/2^r)))
      (g := terminalIndex) (t := (Finset.univ : Finset TerminalIndex))
      (fun _ _ => Finset.mem_univ _)]
    push_cast
    rw [div_eq_mul_inv, mul_assoc, mul_comm _ ((3321*2^r : ℚ)⁻¹), ← mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (g := fun _ => (1/3321 : ℚ)*
      (discount k.1*((putNumerator r k.2 (3200+20*j.val) : ℚ)/2^r)))]
    · rw [Finset.sum_const,nsmul_eq_mul,terminalCount_eq_fiber]
      ring
    · intro p hp
      rw [(Finset.mem_filter.mp hp).2]

end DufetelleMath.Examples.V13SyntheticScale
