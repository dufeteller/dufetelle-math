import Foundations.Optimization.AffineLeastSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Exact replay of the Cboe quote inputs of V13 §§42 and 44.

CSV SHA-256 3d49bf4f9551c0f3ac84d546acc56c5b94d4bb768540c6fb36b5c194ca125eb3
Regenerate with scripts/replay_v13_cboe_quotes.py.
-/

namespace DufetelleMath.Examples.V13CboeQuoteInputs

open Optimization.AffineLeastSquares

def strikes : Fin 9 → ℚ := ![     4200,     4250,     4300,     4350,     4400,     4450,     4500,     4550,     4600]

def callBid : Fin 7 → Fin 9 → ℚ := ![
    ![     (3267 / 10),     (2891 / 10),     (2531 / 10),     (1096 / 5),     (1869 / 10),     (784 / 5),     (1291 / 10),     (521 / 5),     (411 / 5)],
    ![     (1599 / 5),     (565 / 2),     (1237 / 5),     (427 / 2),     (363 / 2),     152,     (1247 / 10),     (501 / 5),     (394 / 5)],
    ![     (1593 / 5),     (1407 / 5),     (1228 / 5),     (2121 / 10),     (901 / 5),     (752 / 5),     (616 / 5),     (494 / 5),     (155 / 2)],
    ![     (1618 / 5),     (2859 / 10),     (2499 / 10),     (2159 / 10),     (367 / 2),     (767 / 5),     (1257 / 10),     (504 / 5),     79],
    ![     (1573 / 5),     (1387 / 5),     (2417 / 10),     (1041 / 5),     (882 / 5),     147,     (1199 / 10),     (959 / 10),     (749 / 10)],
    ![     (613 / 2),     (2701 / 10),     (2349 / 10),     202,     (1707 / 10),     (709 / 5),     (578 / 5),     92,     (717 / 10)],
    ![     301,     (1324 / 5),     (461 / 2),     (1977 / 10),     167,     (1383 / 10),     (1129 / 10),     (448 / 5),     (697 / 10)]]

def callAsk : Fin 7 → Fin 9 → ℚ := ![
    ![     (1647 / 5),     (2917 / 10),     (2557 / 10),     (1106 / 5),     (1887 / 10),     (1581 / 10),     (1301 / 10),     (526 / 5),     (833 / 10)],
    ![     (1612 / 5),     (2851 / 10),     (1242 / 5),     (1072 / 5),     (912 / 5),     (764 / 5),     (1253 / 10),     (1009 / 10),     (797 / 10)],
    ![     (3213 / 10),     (2839 / 10),     (1241 / 5),     (2139 / 10),     (909 / 5),     (759 / 5),     (249 / 2),     100,     (393 / 5)],
    ![     (1631 / 5),     (577 / 2),     (1262 / 5),     (2177 / 10),     (926 / 5),     (774 / 5),     127,     (1019 / 10),     (799 / 10)],
    ![     (1586 / 5),     280,     (1221 / 5),     (2099 / 10),     178,     (1483 / 10),     (606 / 5),     97,     (379 / 5)],
    ![     310,     (1366 / 5),     (2379 / 10),     (2039 / 10),     (863 / 5),     (287 / 2),     117,     (187 / 2),     73],
    ![     (3039 / 10),     (1338 / 5),     (1164 / 5),     200,     (843 / 5),     (701 / 5),     (1143 / 10),     (457 / 5),     (357 / 5)]]

def putBid : Fin 7 → Fin 9 → ℚ := ![
    ![     (903 / 10),     (203 / 2),     (1143 / 10),     (1289 / 10),     (1453 / 10),     164,     (1847 / 10),     (417 / 2),     (2353 / 10)],
    ![     (185 / 2),     (1041 / 10),     (586 / 5),     (1321 / 10),     149,     (838 / 5),     (947 / 5),     (2131 / 10),     (481 / 2)],
    ![     (917 / 10),     (516 / 5),     (581 / 5),     131,     (739 / 5),     (834 / 5),     (1883 / 10),     (1061 / 5),     (1198 / 5)],
    ![     (883 / 10),     (497 / 5),     (561 / 5),     (633 / 5),     143,     (808 / 5),     (912 / 5),     (1031 / 5),     233],
    ![     92,     (518 / 5),     (584 / 5),     (1317 / 10),     (1487 / 10),     (1677 / 10),     (947 / 5),     (1068 / 5),     (1207 / 5)],
    ![     (481 / 5),     (541 / 5),     (1219 / 10),     (1373 / 10),     (1547 / 10),     (349 / 2),     (1969 / 10),     (1108 / 5),     250],
    ![     (999 / 10),     (1123 / 10),     (632 / 5),     (712 / 5),     (802 / 5),     (904 / 5),     (2037 / 10),     (459 / 2),     (2583 / 10)]]

def putAsk : Fin 7 → Fin 9 → ℚ := ![
    ![     (456 / 5),     (205 / 2),     (576 / 5),     130,     (1463 / 10),     (827 / 5),     (373 / 2),     (1052 / 5),     238],
    ![     (467 / 5),     105,     118,     (1331 / 10),     (1497 / 10),     (1691 / 10),     (952 / 5),     (1078 / 5),     (2431 / 10)],
    ![     (463 / 5),     (521 / 5),     (587 / 5),     (1323 / 10),     (746 / 5),     (1683 / 10),     (1899 / 10),     (2147 / 10),     (2423 / 10)],
    ![     (446 / 5),     (502 / 5),     (566 / 5),     (1277 / 10),     (721 / 5),     (1627 / 10),     184,     (2079 / 10),     (1178 / 5)],
    ![     (929 / 10),     (523 / 5),     (589 / 5),     (664 / 5),     (749 / 5),     (1691 / 10),     191,     (2161 / 10),     (2439 / 10)],
    ![     (195 / 2),     (548 / 5),     (616 / 5),     (1387 / 10),     (1563 / 10),     (1763 / 10),     (994 / 5),     (1124 / 5),     (507 / 2)],
    ![     (508 / 5),     (571 / 5),     (1283 / 10),     (722 / 5),     (812 / 5),     (917 / 5),     (2061 / 10),     (1162 / 5),     (1307 / 5)]]

def intercept : Fin 7 → ℚ := ![     (217217 / 50),     (1298861 / 300),     (1299067 / 300),     (3906001 / 900),     (3893033 / 900),     (3883811 / 900),     (1939087 / 450)]

def discount : Fin 7 → ℚ := ![     (19557 / 20000),     (19531 / 20000),     (29303 / 30000),     (9771 / 10000),     (58603 / 60000),     (9771 / 10000),     (9779 / 10000)]

def forward : Fin 7 → ℚ := ![     (86886800 / 19557),     (259772200 / 58593),     (129906700 / 29303),     (390600100 / 87939),     (778606600 / 175809),     (388381100 / 87939),     (387817400 / 88011)]

def leftStrike : Fin 7 → Fin 2 → ℚ := ![
    ![     3990,     4875],
    ![     3990,     4875],
    ![     3980,     4875],
    ![     3990,     4875],
    ![     3980,     4850],
    ![     3970,     4850],
    ![     3960,     4840]]

def leftBid : Fin 7 → Fin 2 → ℚ := ![
    ![     (559 / 10),     (873 / 2)],
    ![     (571 / 10),     (2223 / 5)],
    ![     (277 / 5),     (889 / 2)],
    ![     (272 / 5),     436],
    ![     (111 / 2),     (847 / 2)],
    ![     (567 / 10),     (869 / 2)],
    ![     (115 / 2),     (2189 / 5)]]

def leftAsk : Fin 7 → Fin 2 → ℚ := ![
    ![     (283 / 5),     (2199 / 5)],
    ![     (581 / 10),     (4477 / 10)],
    ![     (561 / 10),     (4477 / 10)],
    ![     (551 / 10),     (2198 / 5)],
    ![     56,     (4319 / 10)],
    ![     (288 / 5),     (2214 / 5)],
    ![     (589 / 10),     (4413 / 10)]]

def rightStrike : Fin 7 → Fin 2 → ℚ := ![
    ![     4000,     4900],
    ![     4000,     4900],
    ![     3990,     4900],
    ![     4000,     4900],
    ![     3990,     4875],
    ![     3975,     4875],
    ![     3970,     4850]]

def rightBid : Fin 7 → Fin 2 → ℚ := ![
    ![     (286 / 5),     (2292 / 5)],
    ![     (293 / 5),     (4667 / 10)],
    ![     (567 / 10),     (2333 / 5)],
    ![     (557 / 10),     (4581 / 10)],
    ![     (567 / 10),     (4453 / 10)],
    ![     (287 / 5),     (2282 / 5)],
    ![     (294 / 5),     (893 / 2)]]

def rightAsk : Fin 7 → Fin 2 → ℚ := ![
    ![     (579 / 10),     (4617 / 10)],
    ![     (296 / 5),     (2349 / 5)],
    ![     (573 / 10),     (4699 / 10)],
    ![     (563 / 10),     (4617 / 10)],
    ![     (573 / 10),     454],
    ![     (291 / 5),     (2324 / 5)],
    ![     (302 / 5),     450]]

def listedStrikes : Fin 3 → ℚ := ![     4000,     4400,     4800]

def listedPutBid : Fin 7 → Fin 3 → ℚ := ![
    ![     (286 / 5),     (1453 / 10),     (3737 / 10)],
    ![     (293 / 5),     149,     (3811 / 10)],
    ![     (579 / 10),     (739 / 5),     (3809 / 10)],
    ![     (557 / 10),     143,     (745 / 2)],
    ![     58,     (1487 / 10),     (3811 / 10)],
    ![     (607 / 10),     (1547 / 10),     (3919 / 10)],
    ![     (629 / 10),     (802 / 5),     (2019 / 5)]]

def listedPutAsk : Fin 7 → Fin 3 → ℚ := ![
    ![     (579 / 10),     (1463 / 10),     (1884 / 5)],
    ![     (296 / 5),     (1497 / 10),     (1921 / 5)],
    ![     (293 / 5),     (746 / 5),     384],
    ![     (563 / 10),     (721 / 5),     376],
    ![     (293 / 5),     (749 / 5),     (3893 / 10)],
    ![     (123 / 2),     (1563 / 10),     (4001 / 10)],
    ![     (129 / 2),     (812 / 5),     (4073 / 10)]]

def publishedChange : Fin 7 → Fin 2 → ℚ := ![
    ![     0,     0],
    ![     (1071 / 1000),     (367 / 250)],
    ![     (-41 / 100),     (-283 / 500)],
    ![     (-3689 / 1000),     (-1861 / 1000)],
    ![     (-1443 / 1000),     (-229 / 1000)],
    ![     (1877 / 1000),     (239 / 1000)],
    ![     (247 / 50),     (1619 / 1000)]]

def parityMid (row : Fin 7) (j : Fin 9) : ℚ :=
  ((callBid row j + callAsk row j) - (putBid row j + putAsk row j)) / 2

theorem parity_fit (row : Fin 7) :
    verify strikes (parityMid row) (intercept row) (-discount row) = true := by
  fin_cases row <;> decide +kernel

theorem parity_compatible (row : Fin 7) (j : Fin 9) :
    intercept row - discount row * strikes j ∈
      Set.Icc (callBid row j - putAsk row j) (callAsk row j - putBid row j) := by
  fin_cases row <;> fin_cases j <;> decide +kernel

theorem positive_normalization (row : Fin 7) :
    0 < discount row ∧ 0 < forward row ∧ forward row = intercept row / discount row := by
  fin_cases row <;> decide +kernel

def moneyness : Fin 2 → ℚ := ![9/10, 11/10]

def interpolatedMid (row : Fin 7) (j : Fin 2) : ℚ :=
  let left := (leftBid row j + leftAsk row j) / 2
  let right := (rightBid row j + rightAsk row j) / 2
  let weight := (moneyness j * forward row - leftStrike row j) /
    (rightStrike row j - leftStrike row j)
  ((1 - weight) * left + weight * right) / intercept row

theorem interpolation_bracket (row : Fin 7) (j : Fin 2) :
    leftStrike row j ≤ moneyness j * forward row ∧
      moneyness j * forward row ≤ rightStrike row j := by
  fin_cases row <;> fin_cases j <;> decide +kernel

def replayChange (row : Fin 7) (j : Fin 2) : ℚ :=
  10000 * (interpolatedMid row j - interpolatedMid 0 j)

theorem printed_changes (row : Fin 7) (j : Fin 2) :
    (row ≠ 2 ∨ j ≠ 1) →
      |replayChange row j - publishedChange row j| ≤ 1/2000 := by
  fin_cases row <;> fin_cases j <;> decide +kernel

/-- The high-strike quote at 12:30 has a positive, approximately 0.566 bp
change in the public sample, and the V13 table prints a negative change. -/
theorem midday_high_strike_sign :
    0 < replayChange 2 1 ∧
      |replayChange 2 1 - (566:ℚ)/1000| ≤ 1/2000 ∧ publishedChange 2 1 < 0 := by
  decide +kernel

def normalizedListedStrike (row : Fin 7) (j : Fin 3) : ℚ := listedStrikes j / forward row

def normalizedListedPremium (row : Fin 7) (j : Fin 3) : ℚ :=
  (listedPutBid row j + listedPutAsk row j) / (2 * intercept row)

theorem listed_normalization (row : Fin 7) (j : Fin 3) :
    0 < normalizedListedStrike row j ∧
      normalizedListedPremium row j ∈
        Set.Icc (listedPutBid row j / intercept row) (listedPutAsk row j / intercept row) := by
  fin_cases row <;> fin_cases j <;> decide +kernel

example : verify strikes (parityMid 0) (intercept 0 + 1) (-discount 0) = false := by
  decide +kernel

end DufetelleMath.Examples.V13CboeQuoteInputs
