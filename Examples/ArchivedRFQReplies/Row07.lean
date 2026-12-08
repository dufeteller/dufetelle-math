import Examples.ArchivedRFQRanking.Row07
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 7. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row07

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (782000004618768767446520499330900006691 / 1554838709675574000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (156407916521820819141 / 2500000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (283716685783733113791 / 10000000000000000000000),
    (405309551119604448273 / 10000000000000000000000),
    (20265477556045222413 / 10000000000000000000000),
    (162123820447861779309 / 2500000000000000000000),
    (4458405062315948931 / 200000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (932211967575180231027 / 10000000000000000000000),
    (16465700514242993211 / 625000000000000000000),
    (314114902117750947411 / 2500000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (1459114384030756013781 / 10000000000000000000000),
    (101327387779826112069 / 10000000000000000000000),
    (1134866743135232455161 / 10000000000000000000000),
    (709291714459382784477 / 10000000000000000000000),
    (842030592450993991287 / 10000000000000000000000),
    (49650420012195794913 / 5000000000000000000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(59411764705887 / 50000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (23529411764707 / 50000000000000),
    (-1 / 50000000000000),
    0,
    (-3 / 100000000000000),
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (46635373391072597785489299260239142771 / 42499999999999575000000000000000000000)
  upper := (1082928235294205247 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (1935643575780021181888730254529143846 / 3848610667513835515809645435)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (3402017525741210541 / 49504950495050000000),
    (2407779511602402663 / 99009900990100000000),
    (2809076096868644691 / 99009900990100000000),
    (4012965852669350973 / 99009900990100000000),
    (200648292634111113 / 99009900990100000000),
    (4614910730570694213 / 99009900990100000000),
    (1163760097274280099 / 19801980198020000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (722333853480621789 / 4950495049505000000),
    (6220097071637642523 / 99009900990100000000),
    (802593170535454353 / 99009900990100000000),
    (12239545850643154131 / 99009900990100000000),
    (8336936558920732587 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(-2376470588234537 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    (-1 / 20000000000000),
    0,
    (1 / 50000000000000),
    (-23529411764707 / 50000000000000),
    0,
    (-3 / 100000000000000),
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-115258525296106770337458474519189263 / 105198019801980198019801980187500000)
  upper := (-21625623529404454913 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (32941176479650027 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((5406405882350762671 / 4934500000000000000), (67683014705895741 / 61681250000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5406405882350762671 / 4934500000000000000) : ℚ) : ℝ) (((67683014705895741 / 61681250000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1838383945646552297286805210858844699 / 15705441511874327794069729740)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (7445371642880626261 / 101010101010100000000),
    (946745794913350037 / 25252525252525000000),
    (3019351454047899299 / 50505050505050000000),
    (767631725605500849 / 12626262626262500000),
    (9723335191002000653 / 101010101010100000000),
    (12282107609687003483 / 50505050505050000000),
    (6141053804842996691 / 50505050505050000000),
    (2558772418683992729 / 50505050505050000000),
    (859747532678282163 / 10101010101010000000),
    (795266467727133223 / 10101010101010000000),
    (436014820143892159 / 5050505050505000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (2664910325261 / 2000000000000020000000),
    (17073665011653 / 10000000000000100000000),
    (193155334887 / 156250000000001562500),
    (7599554159491 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (4705882352941 / 20000000000000),
    (1 / 25000000000000),
    (-1 / 25000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (117814711098355585997272034216984479 / 107323232323232323232323232312500000)
  upper := (216675058823529899 / 197380000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (306397324273594658983717526835901809 / 2617573585312387965678288290)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (7445371642880626261 / 101010101010100000000),
    (4401088560137598807 / 101010101010100000000),
    (1995842486573898167 / 50505050505050000000),
    (7471615462559602203 / 50505050505050000000),
    (1637614347958199791 / 50505050505050000000),
    (22721899077921410989 / 101010101010100000000),
    (8085720843042790761 / 50505050505050000000),
    (5424597527613620141 / 101010101010100000000),
    (3318727827033933519 / 25252525252525000000),
    (436014820143892159 / 5050505050505000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (2664910325261 / 2000000000000020000000),
    (17073665011653 / 10000000000000100000000),
    (193155334887 / 156250000000001562500),
    (7599554159491 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588235207 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
    (-17647058823529 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-234902730829804846146130399370783143 / 214646464646464646464646464625000000)
  upper := (-21600682352940354103 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (66823529412635797 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((18360579999999989389 / 16777300000000000000), (135421911764706203 / 123362500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18360579999999989389 / 16777300000000000000) : ℚ) : ℝ) (((135421911764706203 / 123362500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1820000106184260374411789 / 15548387096755740)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (150692012595779858973 / 5000000000000000000000),
    (435707767453622281893 / 5000000000000000000000),
    (1488246008017539771 / 15625000000000000000),
    (25331846944981528017 / 1250000000000000000000),
    (1904954890262350906881 / 10000000000000000000000),
    (496504200121657949133 / 10000000000000000000000),
    (752039206179607863 / 39062500000000000000),
    (2512919216941707579291 / 10000000000000000000000),
    (287769781295002158273 / 2000000000000000000000),
    (1114601265553987233 / 2000000000000000000000),
    (105735129148348697943 / 1000000000000000000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (14882460229 / 31250000000000000000),
    (1975884081467 / 5000000000000000000000),
    (3850440774141 / 5000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (12361941432767 / 10000000000000000000000),
    (7599554159491 / 10000000000000000000000),
    (341979937177 / 500000000000000000000),
    (728290606951 / 1250000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(237647058823531 / 200000000000000), 0, Sum.elim ![
    (1 / 50000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (233176866955365420696117 / 212500000000000000000000)
  upper := (2165856470588248159 / 1973800000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (122558929709436638006855766264798395 / 1047029434124955186271315316)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (1522141541371513727 / 50505050505050000000),
    (4401088560137598807 / 50505050505050000000),
    (8699826223527999521 / 101010101010100000000),
    (15032787959773129 / 315656565656562500),
    (8699826223527999521 / 50505050505050000000),
    (3275228695917409683 / 101010101010100000000),
    (3438990130712118551 / 10101010101010000000),
    (3889334076402618443 / 101010101010100000000),
    (1004957867438300013 / 12626262626262500000),
    (8019192760158576647 / 101010101010100000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (14882460229 / 31250000000000000000),
    (1975884081467 / 5000000000000000000000),
    (3850440774141 / 5000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (12361941432767 / 10000000000000000000000),
    (7599554159491 / 10000000000000000000000),
    (341979937177 / 500000000000000000000),
    (728290606951 / 1250000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-4705882352941 / 10000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-470347921410370412735108989991105707 / 429292929292925000000000000000000000)
  upper := (-1838177999999996799 / 1677730000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (56000000000282723 / 33554600000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((21625623529410949539 / 19738000000000000000), (1082928235294120823 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((21625623529410949539 / 19738000000000000000) : ℚ) : ℝ) (((1082928235294120823 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (782000004618768767446520499330900006691 / 1554838709675574000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (156407916521820819141 / 2500000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (283716685783733113791 / 10000000000000000000000),
    (405309551119604448273 / 10000000000000000000000),
    (20265477556045222413 / 10000000000000000000000),
    (162123820447861779309 / 2500000000000000000000),
    (4458405062315948931 / 200000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (932211967575180231027 / 10000000000000000000000),
    (16465700514242993211 / 625000000000000000000),
    (314114902117750947411 / 2500000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (1459114384030756013781 / 10000000000000000000000),
    (101327387779826112069 / 10000000000000000000000),
    (1134866743135232455161 / 10000000000000000000000),
    (709291714459382784477 / 10000000000000000000000),
    (842030592450993991287 / 10000000000000000000000),
    (49650420012195794913 / 5000000000000000000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(59411764705887 / 50000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (23529411764707 / 50000000000000),
    (-1 / 50000000000000),
    0,
    (-3 / 100000000000000),
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (46635373391072597785489299260239142771 / 42499999999999575000000000000000000000)
  upper := (1082928235294205247 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (1935643575780021181888730254529143846 / 3848610667513835515809645435)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (3402017525741210541 / 49504950495050000000),
    (2407779511602402663 / 99009900990100000000),
    (2809076096868644691 / 99009900990100000000),
    (4012965852669350973 / 99009900990100000000),
    (200648292634111113 / 99009900990100000000),
    (4614910730570694213 / 99009900990100000000),
    (1163760097274280099 / 19801980198020000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (722333853480621789 / 4950495049505000000),
    (6220097071637642523 / 99009900990100000000),
    (802593170535454353 / 99009900990100000000),
    (12239545850643154131 / 99009900990100000000),
    (8336936558920732587 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(-2376470588234537 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    (-1 / 20000000000000),
    0,
    (1 / 50000000000000),
    (-23529411764707 / 50000000000000),
    0,
    (-3 / 100000000000000),
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-115258525296106770337458474519189263 / 105198019801980198019801980187500000)
  upper := (-21625623529404454913 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (32941176479650027 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((135160147058822779 / 123362500000000000), (4331712941177964229 / 3947600000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((135160147058822779 / 123362500000000000) : ℚ) : ℝ) (((4331712941177964229 / 3947600000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1838383945646552297286805210858844699 / 15705441511874327794069729740)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (7445371642880626261 / 101010101010100000000),
    (946745794913350037 / 25252525252525000000),
    (3019351454047899299 / 50505050505050000000),
    (767631725605500849 / 12626262626262500000),
    (9723335191002000653 / 101010101010100000000),
    (12282107609687003483 / 50505050505050000000),
    (6141053804842996691 / 50505050505050000000),
    (2558772418683992729 / 50505050505050000000),
    (859747532678282163 / 10101010101010000000),
    (795266467727133223 / 10101010101010000000),
    (436014820143892159 / 5050505050505000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (2664910325261 / 2000000000000020000000),
    (17073665011653 / 10000000000000100000000),
    (193155334887 / 156250000000001562500),
    (7599554159491 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (4705882352941 / 20000000000000),
    (1 / 25000000000000),
    (-1 / 25000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (117814711098355585997272034216984479 / 107323232323232323232323232312500000)
  upper := (216675058823529899 / 197380000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (306397324273594658983717526835901809 / 2617573585312387965678288290)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (7445371642880626261 / 101010101010100000000),
    (4401088560137598807 / 101010101010100000000),
    (1995842486573898167 / 50505050505050000000),
    (7471615462559602203 / 50505050505050000000),
    (1637614347958199791 / 50505050505050000000),
    (22721899077921410989 / 101010101010100000000),
    (8085720843042790761 / 50505050505050000000),
    (5424597527613620141 / 101010101010100000000),
    (3318727827033933519 / 25252525252525000000),
    (436014820143892159 / 5050505050505000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (2664910325261 / 2000000000000020000000),
    (17073665011653 / 10000000000000100000000),
    (193155334887 / 156250000000001562500),
    (7599554159491 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588235207 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
    (-17647058823529 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-234902730829804846146130399370783143 / 214646464646464646464646464625000000)
  upper := (-21600682352940354103 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (66823529412635797 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((18360579999999984561 / 16777300000000000000), (21667505882352997 / 19738000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18360579999999984561 / 16777300000000000000) : ℚ) : ℝ) (((21667505882352997 / 19738000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1820000106184260374411789 / 15548387096755740)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (150692012595779858973 / 5000000000000000000000),
    (435707767453622281893 / 5000000000000000000000),
    (1488246008017539771 / 15625000000000000000),
    (25331846944981528017 / 1250000000000000000000),
    (1904954890262350906881 / 10000000000000000000000),
    (496504200121657949133 / 10000000000000000000000),
    (752039206179607863 / 39062500000000000000),
    (2512919216941707579291 / 10000000000000000000000),
    (287769781295002158273 / 2000000000000000000000),
    (1114601265553987233 / 2000000000000000000000),
    (105735129148348697943 / 1000000000000000000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (14882460229 / 31250000000000000000),
    (1975884081467 / 5000000000000000000000),
    (3850440774141 / 5000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (12361941432767 / 10000000000000000000000),
    (7599554159491 / 10000000000000000000000),
    (341979937177 / 500000000000000000000),
    (728290606951 / 1250000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(237647058823531 / 200000000000000), 0, Sum.elim ![
    (1 / 50000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (233176866955365420696117 / 212500000000000000000000)
  upper := (2165856470588248159 / 1973800000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (122558929709436638006855766264798395 / 1047029434124955186271315316)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (1522141541371513727 / 50505050505050000000),
    (4401088560137598807 / 50505050505050000000),
    (8699826223527999521 / 101010101010100000000),
    (15032787959773129 / 315656565656562500),
    (8699826223527999521 / 50505050505050000000),
    (3275228695917409683 / 101010101010100000000),
    (3438990130712118551 / 10101010101010000000),
    (3889334076402618443 / 101010101010100000000),
    (1004957867438300013 / 12626262626262500000),
    (8019192760158576647 / 101010101010100000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (14882460229 / 31250000000000000000),
    (1975884081467 / 5000000000000000000000),
    (3850440774141 / 5000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (12361941432767 / 10000000000000000000000),
    (7599554159491 / 10000000000000000000000),
    (341979937177 / 500000000000000000000),
    (728290606951 / 1250000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-4705882352941 / 10000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-470347921410370412735108989991105707 / 429292929292925000000000000000000000)
  upper := (-1838177999999996799 / 1677730000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (56000000000282723 / 33554600000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((21625623529409258573 / 19738000000000000000), (21658564705883227781 / 19738000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((21625623529409258573 / 19738000000000000000) : ℚ) : ℝ) (((21658564705883227781 / 19738000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 43) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (4504950757889884788287601650046892957 / 38486106675138355158096454350)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (172972666063342629 / 3414134516900000000),
    (200648292634111113 / 99009900990100000000),
    (1605186341067938409 / 24752475247525000000),
    (44142624379365831 / 1980198019802000000),
    (702269024217903747 / 99009900990100000000),
    (721079801651578149 / 6188118811881250000),
    (2407779511602402663 / 49504950495050000000),
    (2608427804235523677 / 49504950495050000000),
    (23870227916743263 / 170706725845000000),
    (1605186341067938409 / 49504950495050000000),
    (3661831340560894149 / 24752475247525000000),
    (6019448779006501707 / 49504950495050000000),
    (401296585265251929 / 99009900990100000000),
    (601944877900353141 / 99009900990100000000),
    (6511037095957945221 / 99009900990100000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-12195121951219 / 50000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2156973681880603944013050475895491181 / 2029702970297029702970297029500000000)
  upper := (10487826829268303289 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 43) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (9100000531904437962665905919550230805643899988661 / 77741935483778700000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (156407916521820819141 / 2500000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (25331846944981528017 / 2500000000000000000000),
    (25331846944981528017 / 1250000000000000000000),
    (263451208227787891377 / 10000000000000000000000),
    (28371668578383311379 / 2000000000000000000000),
    (162123820447861779309 / 2500000000000000000000),
    (40530955111990444827 / 10000000000000000000000),
    (481305091954649032323 / 10000000000000000000000),
    (937278336964116536631 / 10000000000000000000000),
    (243185730671842668963 / 5000000000000000000000),
    (263451208227787891377 / 5000000000000000000000),
    (69915897568141017327 / 500000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (369844965396650309049 / 2500000000000000000000),
    (607964326679656672407 / 5000000000000000000000),
    (40530955111790444829 / 10000000000000000000000),
    (30398216333917833621 / 5000000000000000000000),
    (657614746691752467321 / 10000000000000000000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-8617406019467738064464203271701884689 / 8199999999999918000000000000000000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268351743 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1955000011546460313586319861181828357283 / 3887096774188857258064516221300)]
  mass := ![
    (63394570816154285499 / 9999999999999800000000),
    (737091792645181999839 / 9999999999999800000000),
    (93727833696421653663 / 1249999999999975000000),
    (4458405062315948931 / 99999999999998000000),
    (8685204666847952463 / 714285714285700000000),
    (263451208227787891377 / 4999999999999900000000),
    (72829059966809393049 / 624999999999987500000),
    (405928774045012218957 / 4999999999999900000000),
    (3399646446002635200009 / 9999999999999800000000),
    (1879285285358046958491 / 9999999999999800000000),
    (49650420012195794913 / 4999999999999900000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (2837166886209 / 5000000000000050000000),
    (40966346641 / 39062500000000390625),
    (17073665011653 / 10000000000000100000000),
    (16161718512513 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (375610934258515604193370953660170073 / 353448275862065431034482758550000000)
  upper := (10487826829268298899 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (39100000231907643961954355327692036721956100011339 / 77741935483778700000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (737091792645181999839 / 10000000000000000000000),
    (174283106981468912757 / 2000000000000000000000),
    (58263247973467514439 / 10000000000000000000000),
    (1142466297218636913567 / 10000000000000000000000),
    (937278336964116536631 / 10000000000000000000000),
    (405928774045012218957 / 5000000000000000000000),
    (3399646446002635200009 / 10000000000000000000000),
    (1879285285358046958491 / 10000000000000000000000),
    (49650420012195794913 / 5000000000000000000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (2837166886209 / 5000000000000050000000),
    (40966346641 / 39062500000000390625),
    (17073665011653 / 10000000000000100000000),
    (16161718512513 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2971519317057900487098155423554522521 / 2827586206896580000000000000000000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268342963 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 29) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (217 / 50),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2297979931999896533846417253446799097 / 19631801889842909742587162175)]
  mass := ![
    (316238027129538889 / 50505050505050000000),
    (2042425266504029959 / 25252525252525000000),
    (2661123315432200923 / 50505050505050000000),
    (1637614347958199791 / 101010101010100000000),
    (2149368831695200357 / 50505050505050000000),
    (1995842486573898167 / 50505050505050000000),
    (2661123315432200923 / 101010101010100000000),
    (735647070371812051 / 6313131313131250000),
    (18013757827542217903 / 101010101010100000000),
    (13100914783664588227 / 101010101010100000000),
    (3351991868477050677 / 25252525252525000000),
    (194466703821999609 / 101010101010100000000),
    (1333120430134452131 / 12626262626262500000),
    (3572046296484587183 / 50505050505050000000),
    (5250404227 / 83333333333335000000),
    (2576487022733 / 3333333333333400000000),
    (699158982673 / 2000000000000040000000),
    (937278346337 / 2500000000000050000000),
    (283716688621 / 1000000000000020000000),
    (1773229303881 / 3333333333333400000000),
    (341979937177 / 500000000000010000000),
    (945722295403 / 1666666666666700000000),
    (40966346641 / 39062500000000781250),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 29) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4401097815554431999506319243529647061 / 4141414141414182828282828282000000000)
  upper := (10487826829268298899 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 29) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (45049507582639076555985767888077728728773267439 / 384861066751383551580964543500000000000)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (2001981201820781841 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (4815559023203815227 / 99009900990100000000),
    (5417503901105158467 / 99009900990100000000),
    (752431097375688951 / 24752475247525000000),
    (5768638413213615291 / 99009900990100000000),
    (9279983534298183531 / 99009900990100000000),
    (17657049751749302697 / 99009900990100000000),
    (12841490728542517173 / 99009900990100000000),
    (3285615791873544723 / 24752475247525000000),
    (190615878003742191 / 99009900990100000000),
    (1306722005775354069 / 12376237623762500000),
    (3501312706455189417 / 49504950495050000000),
    (5250404227 / 83333333333335000000),
    (2576487022733 / 3333333333333400000000),
    (699158982673 / 2000000000000040000000),
    (937278346337 / 2500000000000050000000),
    (283716688621 / 1000000000000020000000),
    (1773229303881 / 3333333333333400000000),
    (341979937177 / 500000000000010000000),
    (945722295403 / 1666666666666700000000),
    (40966346641 / 39062500000000781250),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 29) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-853208516779022157093505288028168371 / 811881188118836237623762376400000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268342963 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 43) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (4504950757889884788287601650046892957 / 38486106675138355158096454350)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (172972666063342629 / 3414134516900000000),
    (200648292634111113 / 99009900990100000000),
    (1605186341067938409 / 24752475247525000000),
    (44142624379365831 / 1980198019802000000),
    (702269024217903747 / 99009900990100000000),
    (721079801651578149 / 6188118811881250000),
    (2407779511602402663 / 49504950495050000000),
    (2608427804235523677 / 49504950495050000000),
    (23870227916743263 / 170706725845000000),
    (1605186341067938409 / 49504950495050000000),
    (3661831340560894149 / 24752475247525000000),
    (6019448779006501707 / 49504950495050000000),
    (401296585265251929 / 99009900990100000000),
    (601944877900353141 / 99009900990100000000),
    (6511037095957945221 / 99009900990100000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-12195121951219 / 50000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (2156973681880603944013050475895491181 / 2029702970297029702970297029500000000)
  upper := (10487826829268303289 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 43) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (9100000531904437962665905919550230805643899988661 / 77741935483778700000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (156407916521820819141 / 2500000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (25331846944981528017 / 2500000000000000000000),
    (25331846944981528017 / 1250000000000000000000),
    (263451208227787891377 / 10000000000000000000000),
    (28371668578383311379 / 2000000000000000000000),
    (162123820447861779309 / 2500000000000000000000),
    (40530955111990444827 / 10000000000000000000000),
    (481305091954649032323 / 10000000000000000000000),
    (937278336964116536631 / 10000000000000000000000),
    (243185730671842668963 / 5000000000000000000000),
    (263451208227787891377 / 5000000000000000000000),
    (69915897568141017327 / 500000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (369844965396650309049 / 2500000000000000000000),
    (607964326679656672407 / 5000000000000000000000),
    (40530955111790444829 / 10000000000000000000000),
    (30398216333917833621 / 5000000000000000000000),
    (657614746691752467321 / 10000000000000000000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 43) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-8617406019467738064464203271701884689 / 8199999999999918000000000000000000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268351743 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1955000011546460313586319861181828357283 / 3887096774188857258064516221300)]
  mass := ![
    (63394570816154285499 / 9999999999999800000000),
    (737091792645181999839 / 9999999999999800000000),
    (93727833696421653663 / 1249999999999975000000),
    (4458405062315948931 / 99999999999998000000),
    (8685204666847952463 / 714285714285700000000),
    (263451208227787891377 / 4999999999999900000000),
    (72829059966809393049 / 624999999999987500000),
    (405928774045012218957 / 4999999999999900000000),
    (3399646446002635200009 / 9999999999999800000000),
    (1879285285358046958491 / 9999999999999800000000),
    (49650420012195794913 / 4999999999999900000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (2837166886209 / 5000000000000050000000),
    (40966346641 / 39062500000000390625),
    (17073665011653 / 10000000000000100000000),
    (16161718512513 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (375610934258515604193370953660170073 / 353448275862065431034482758550000000)
  upper := (10487826829268298899 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (39100000231907643961954355327692036721956100011339 / 77741935483778700000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (737091792645181999839 / 10000000000000000000000),
    (174283106981468912757 / 2000000000000000000000),
    (58263247973467514439 / 10000000000000000000000),
    (1142466297218636913567 / 10000000000000000000000),
    (937278336964116536631 / 10000000000000000000000),
    (405928774045012218957 / 5000000000000000000000),
    (3399646446002635200009 / 10000000000000000000000),
    (1879285285358046958491 / 10000000000000000000000),
    (49650420012195794913 / 5000000000000000000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (341979937177 / 500000000000005000000),
    (2837166886209 / 5000000000000050000000),
    (40966346641 / 39062500000000390625),
    (17073665011653 / 10000000000000100000000),
    (16161718512513 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2971519317057900487098155423554522521 / 2827586206896580000000000000000000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268342963 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 29) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (217 / 50),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2297979931999896533846417253446799097 / 19631801889842909742587162175)]
  mass := ![
    (316238027129538889 / 50505050505050000000),
    (2042425266504029959 / 25252525252525000000),
    (2661123315432200923 / 50505050505050000000),
    (1637614347958199791 / 101010101010100000000),
    (2149368831695200357 / 50505050505050000000),
    (1995842486573898167 / 50505050505050000000),
    (2661123315432200923 / 101010101010100000000),
    (735647070371812051 / 6313131313131250000),
    (18013757827542217903 / 101010101010100000000),
    (13100914783664588227 / 101010101010100000000),
    (3351991868477050677 / 25252525252525000000),
    (194466703821999609 / 101010101010100000000),
    (1333120430134452131 / 12626262626262500000),
    (3572046296484587183 / 50505050505050000000),
    (5250404227 / 83333333333335000000),
    (2576487022733 / 3333333333333400000000),
    (699158982673 / 2000000000000040000000),
    (937278346337 / 2500000000000050000000),
    (283716688621 / 1000000000000020000000),
    (1773229303881 / 3333333333333400000000),
    (341979937177 / 500000000000010000000),
    (945722295403 / 1666666666666700000000),
    (40966346641 / 39062500000000781250),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 29) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    (5 / 2),
    (24999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-149999999999999 / 50000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4401097815554431999506319243529647061 / 4141414141414182828282828282000000000)
  upper := (10487826829268298899 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 29) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (4339999999999 / 1000000000000),
    (89 / 20),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (45049507582639076555985767888077728728773267439 / 384861066751383551580964543500000000000)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (2001981201820781841 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (4815559023203815227 / 99009900990100000000),
    (5417503901105158467 / 99009900990100000000),
    (752431097375688951 / 24752475247525000000),
    (5768638413213615291 / 99009900990100000000),
    (9279983534298183531 / 99009900990100000000),
    (17657049751749302697 / 99009900990100000000),
    (12841490728542517173 / 99009900990100000000),
    (3285615791873544723 / 24752475247525000000),
    (190615878003742191 / 99009900990100000000),
    (1306722005775354069 / 12376237623762500000),
    (3501312706455189417 / 49504950495050000000),
    (5250404227 / 83333333333335000000),
    (2576487022733 / 3333333333333400000000),
    (699158982673 / 2000000000000040000000),
    (937278346337 / 2500000000000050000000),
    (283716688621 / 1000000000000020000000),
    (1773229303881 / 3333333333333400000000),
    (341979937177 / 500000000000010000000),
    (945722295403 / 1666666666666700000000),
    (40966346641 / 39062500000000781250),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 29) where
  hedge := ⟨(-439999999999999 / 400000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    0,
    0,
    (199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    0,
    (-199999999999997 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-853208516779022157093505288028168371 / 811881188118836237623762376400000000)
  upper := (-4148545365853650967 / 3947600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (232926829268342963 / 19738000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((2066606016260076311 / 1973800000000000000), (1052282682926829279 / 986900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2066606016260076311 / 1973800000000000000) : ℚ) : ℝ) (((1052282682926829279 / 986900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (38712871517992959059393733541466760728476237619 / 76972213350276710316192908700000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 6188118811881250000),
    (1605186341067938409 / 99009900990100000000),
    (840214725402803157 / 49504950495050000000),
    (10157819814571305789 / 99009900990100000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (2194590700678845249 / 9900990099010000000),
    (2319995883575288457 / 49504950495050000000),
    (456474865741191891 / 4950495049505000000),
    (6330453632585562051 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (506636942736981224670253338505829 / 6875687568756875687568756875000000)
  upper := (1454400000000034429 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (15485148606716030387644952954191525416843234323 / 30788885340110684126477163480000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 6188118811881250000),
    (1605186341067938409 / 99009900990100000000),
    (280907609686963479 / 19801980198020000000),
    (735710406323093883 / 99009900990100000000),
    (387920032424760033 / 3960396039604000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (19396001621238991749 / 99009900990100000000),
    (815969723375946249 / 19801980198020000000),
    (311004853582030641 / 9900990099010000000),
    (456474865741191891 / 4950495049505000000),
    (6330453632585562051 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-956423543569276990623287140609409 / 27502750275027502750275027500000000)
  upper := (-686399999999992991 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (384000000000020719 / 9869000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (4550000266817274050966271848108690088997185727771 / 38870967741889350000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (174140209383297888753 / 2500000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (790353624683363674131 / 10000000000000000000000),
    (264174975283350220749 / 2500000000000000000000),
    (1311465904694240821911 / 10000000000000000000000),
    (1475037259253527259961 / 10000000000000000000000),
    (2743077140613328319559 / 10000000000000000000000),
    (19252203678377961291 / 10000000000000000000000),
    (131978922583310760969 / 1250000000000000000000),
    (353632583351974131117 / 5000000000000000000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (329314012288480563886955694497284427 / 4166666666666750000000000000000000000)
  upper := (780000000000003369 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (4550000266053346065748474342856893 / 38870967741889350000000000)]
  mass := ![
    (21131523605384761833 / 3333333333333400000000),
    (58046736461099296251 / 833333333333350000000),
    (13510318370663481609 / 1666666666666700000000),
    (263451208227787891377 / 3333333333333400000000),
    (19782966185603669499 / 166666666666670000000),
    (350303254896267416007 / 3333333333333400000000),
    (46321091556555746469 / 3333333333333400000000),
    (115561473206151923049 / 833333333333350000000),
    (940897172242061516823 / 3333333333333400000000),
    (6417401226125987097 / 3333333333333400000000),
    (43992974194436920323 / 416666666666675000000),
    (117877527783991377039 / 1666666666666700000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-644152689476818707931 / 20833333333333750000000)
  upper := (-3051428571428503603 / 98690000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (4748571428571530087 / 98690000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (391000002335774955313592575328578561 / 777419354837787000000000000)]
  mass := ![
    (31307564685824350011 / 5000000000000000000000),
    (768269450423605418937 / 10000000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (25331846944981528017 / 625000000000000000000),
    (233052991893770057757 / 10000000000000000000000),
    (264174975283350220749 / 2500000000000000000000),
    (1407003156029668299003 / 10000000000000000000000),
    (649942815902671775979 / 5000000000000000000000),
    (2822691516726184550469 / 10000000000000000000000),
    (1388691849523781365893 / 10000000000000000000000),
    (78731380304986189077 / 2000000000000000000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (19758840737308738656399 / 250000000000000000000000)
  upper := (780000000000003369 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1935643575840377160054388764383787458 / 3848610667513835515809645435)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (7606628222015895237 / 99009900990100000000),
    (401296585267232127 / 49504950495050000000),
    (401296585267232127 / 49504950495050000000),
    (250810365791896317 / 6188118811881250000),
    (2307455365284852057 / 99009900990100000000),
    (587612856998128797 / 4950495049505000000),
    (10405047175136655921 / 99009900990100000000),
    (1375874006630368707 / 99009900990100000000),
    (3432519006123324447 / 24752475247525000000),
    (27947440759665193569 / 99009900990100000000),
    (13749424252710706593 / 99009900990100000000),
    (779518616881051377 / 19801980198020000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-7653299280912697519970497276701021 / 247524752475250000000000000000000000)
  upper := (-3051428571428503603 / 98690000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (4748571428571530087 / 98690000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (38712871517992959059393733541466760728476237619 / 76972213350276710316192908700000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 6188118811881250000),
    (1605186341067938409 / 99009900990100000000),
    (840214725402803157 / 49504950495050000000),
    (10157819814571305789 / 99009900990100000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (2194590700678845249 / 9900990099010000000),
    (2319995883575288457 / 49504950495050000000),
    (456474865741191891 / 4950495049505000000),
    (6330453632585562051 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (506636942736981224670253338505829 / 6875687568756875687568756875000000)
  upper := (1454400000000034429 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (15485148606716030387644952954191525416843234323 / 30788885340110684126477163480000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 6188118811881250000),
    (1605186341067938409 / 99009900990100000000),
    (280907609686963479 / 19801980198020000000),
    (735710406323093883 / 99009900990100000000),
    (387920032424760033 / 3960396039604000000),
    (601944877900353141 / 49504950495050000000),
    (9229821461140398327 / 99009900990100000000),
    (163026737764782111 / 6188118811881250000),
    (3110048535819316311 / 24752475247525000000),
    (1605186341067938409 / 49504950495050000000),
    (19396001621238991749 / 99009900990100000000),
    (815969723375946249 / 19801980198020000000),
    (311004853582030641 / 9900990099010000000),
    (456474865741191891 / 4950495049505000000),
    (6330453632585562051 / 99009900990100000000),
    (491588316952433613 / 49504950495050000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-956423543569276990623287140609409 / 27502750275027502750275027500000000)
  upper := (-686399999999992991 / 19738000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (384000000000020719 / 9869000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (4550000266817274050966271848108690088997185727771 / 38870967741889350000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (174140209383297888753 / 2500000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (790353624683363674131 / 10000000000000000000000),
    (264174975283350220749 / 2500000000000000000000),
    (1311465904694240821911 / 10000000000000000000000),
    (1475037259253527259961 / 10000000000000000000000),
    (2743077140613328319559 / 10000000000000000000000),
    (19252203678377961291 / 10000000000000000000000),
    (131978922583310760969 / 1250000000000000000000),
    (353632583351974131117 / 5000000000000000000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (329314012288480563886955694497284427 / 4166666666666750000000000000000000000)
  upper := (780000000000003369 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (4550000266053346065748474342856893 / 38870967741889350000000000)]
  mass := ![
    (21131523605384761833 / 3333333333333400000000),
    (58046736461099296251 / 833333333333350000000),
    (13510318370663481609 / 1666666666666700000000),
    (263451208227787891377 / 3333333333333400000000),
    (19782966185603669499 / 166666666666670000000),
    (350303254896267416007 / 3333333333333400000000),
    (46321091556555746469 / 3333333333333400000000),
    (115561473206151923049 / 833333333333350000000),
    (940897172242061516823 / 3333333333333400000000),
    (6417401226125987097 / 3333333333333400000000),
    (43992974194436920323 / 416666666666675000000),
    (117877527783991377039 / 1666666666666700000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-644152689476818707931 / 20833333333333750000000)
  upper := (-3051428571428503603 / 98690000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (4748571428571530087 / 98690000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (391000002335774955313592575328578561 / 777419354837787000000000000)]
  mass := ![
    (31307564685824350011 / 5000000000000000000000),
    (768269450423605418937 / 10000000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (40530955111990444827 / 5000000000000000000000),
    (25331846944981528017 / 625000000000000000000),
    (233052991893770057757 / 10000000000000000000000),
    (264174975283350220749 / 2500000000000000000000),
    (1407003156029668299003 / 10000000000000000000000),
    (649942815902671775979 / 5000000000000000000000),
    (2822691516726184550469 / 10000000000000000000000),
    (1388691849523781365893 / 10000000000000000000000),
    (78731380304986189077 / 2000000000000000000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
    0,
    0,
    0,
    (-119999999999999 / 100000000000000),
    (119999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (19758840737308738656399 / 250000000000000000000000)
  upper := (780000000000003369 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1935643575840377160054388764383787458 / 3848610667513835515809645435)]
  mass := ![
    (309975887978458911 / 49504950495050000000),
    (7606628222015895237 / 99009900990100000000),
    (401296585267232127 / 49504950495050000000),
    (401296585267232127 / 49504950495050000000),
    (250810365791896317 / 6188118811881250000),
    (2307455365284852057 / 99009900990100000000),
    (587612856998128797 / 4950495049505000000),
    (10405047175136655921 / 99009900990100000000),
    (1375874006630368707 / 99009900990100000000),
    (3432519006123324447 / 24752475247525000000),
    (27947440759665193569 / 99009900990100000000),
    (13749424252710706593 / 99009900990100000000),
    (779518616881051377 / 19801980198020000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(13 / 10000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    (-222857142857141 / 100000000000000),
    (5142857142857 / 10000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-7653299280912697519970497276701021 / 247524752475250000000000000000000000)
  upper := (-3051428571428503603 / 98690000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (4748571428571530087 / 98690000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((3051428571428503603 / 98690000000000000000), (780000000000003369 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3051428571428503603 / 98690000000000000000) : ℚ) : ℝ) (((780000000000003369 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (104 / 25),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (1820000106499516271350655898526181277105900000841 / 15548387096756206451612902672200000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000300000000),
    (156407916521820819141 / 2500000000000075000000),
    (3999765307102346529 / 131578947368425000000),
    (1333255102367448843 / 131578947368425000000),
    (40530955111990444827 / 5000000000000150000000),
    (385044073563659225859 / 10000000000000300000000),
    (344513118451768781031 / 10000000000000300000000),
    (1333255102367448843 / 131578947368425000000),
    (1013273877799161120681 / 10000000000000300000000),
    (197588406170815918533 / 2500000000000075000000),
    (16465700514242993211 / 625000000000018750000),
    (314114902117750947411 / 2000000000000060000000),
    (293849424561805724997 / 10000000000000300000000),
    (3999765307102346529 / 65789473684212500000),
    (1389165800208341859 / 8064516129032500000),
    (73462356140476431249 / 1250000000000037500000),
    (212787514337824835343 / 5000000000000150000000),
    (121592865335771334483 / 10000000000000300000000),
    (7460228925297710001 / 125000000000003750000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    (1 / 25000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    (-74000000000001 / 50000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (1128693889737489404342632932542806684715294679391 / 1818181818181854545454545454000000000000000000000)
  upper := (612649400000003529 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (104950500189947842969001657339575378140541584053 / 769722133502767103161929087000000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (172972666063342629 / 3414134516900000000),
    (902917316851024761 / 49504950495050000000),
    (280907609686963479 / 19801980198020000000),
    (192432090995481051 / 1707067258450000000),
    (1222700533235370783 / 24752475247525000000),
    (4414262437937573199 / 99009900990100000000),
    (3110048535819316311 / 19801980198020000000),
    (2909400243186195297 / 99009900990100000000),
    (6019448779004521509 / 99009900990100000000),
    (4138371035565794181 / 19801980198020000000),
    (1787023856267385021 / 24752475247525000000),
    (6360550876480629213 / 99009900990100000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (157 / 1000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-53472164029581810181651869385045978959990741203 / 90009000900090009000900090000000000000000000000)
  upper := (-586293349999999901 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (6589012500000907 / 246725000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((289786235714285253 / 493450000000000000), (123948735714285779 / 197380000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((289786235714285253 / 493450000000000000) : ℚ) : ℝ) (((123948735714285779 / 197380000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (141666668406615110813289051768192202766174747413 / 392636037796858194851743243500000000000)]
  mass := ![
    (640349200163174601 / 101010101010100000000),
    (29867443316477079 / 422636405900000000),
    (614105380484198659 / 101010101010100000000),
    (3978434187408587021 / 50505050505050000000),
    (265815331173159793 / 12626262626262500000),
    (1551712702473781911 / 10101010101010000000),
    (31920685923093137577 / 101010101010100000000),
    (9382165535175313407 / 101010101010100000000),
    (1019244346776243299 / 6313131313131250000),
    (4703023705542489747 / 50505050505050000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(600000000000003 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-25107142857143 / 20000000000000),
    0,
    (-9 / 400),
    (5517857142857 / 25000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (317156609338523184004600657485828070547838238193 / 505050505050510101010101010000000000000000000000)
  upper := (6197436785714304227 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1974747486588653551630797836843903164799134201 / 3926360377968581948517432435000000000)]
  mass := ![
    (316238027129538889 / 50505050505050000000),
    (7760297479026317363 / 101010101010100000000),
    (255877241868500283 / 3156565656565625000),
    (44778517326962297 / 6313131313131250000),
    (767631725605500849 / 25252525252525000000),
    (7164562772316997823 / 50505050505050000000),
    (14694664461589717551 / 50505050505050000000),
    (11825183963492603627 / 50505050505050000000),
    (6932080021134754651 / 101010101010100000000),
    (6341369131334792901 / 101010101010100000000),
    (5250404227 / 83333333333335000000),
    (9292674203 / 13333333333333600000),
    (253318471983 / 1666666666666700000000),
    (341979937177 / 1250000000000025000000),
    (5167696828453 / 10000000000000200000000),
    (6738271354747 / 10000000000000200000000),
    (12902354173 / 13333333333333600000),
    (2664910325261 / 2000000000000040000000),
    (5691221670551 / 3333333333333400000000),
    (5387239504171 / 3333333333333400000000),
    (1773229303881 / 1666666666666700000000),
    (728290606951 / 1250000000000025000000),
    (172877599783 / 500000000000010000000),
    (26257957741 / 3333333333333400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (2250000000001 / 25000000000000),
    (-1836428571429 / 10000000000000),
    (2397142857143 / 10000000000000),
    0,
    (-5607142857143 / 12500000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2965988139660431207492590446221814318645728261 / 5050505050505101010101010100000000000000000000)
  upper := (-5795724714285698581 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (200856035714302823 / 4934500000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((57957247142857023 / 98690000000000000), (3098718392857360097 / 4934500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((57957247142857023 / 98690000000000000) : ℚ) : ℝ) (((3098718392857360097 / 4934500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (91000005338614229428058301299993887 / 777419354837787000000000000)]
  mass := ![
    (31307564685824350011 / 5000000000000000000000),
    (768269450423605418937 / 10000000000000000000000),
    (243185730671842668963 / 10000000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (19740746440692533619 / 1000000000000000000000),
    (116707437710825611221 / 5000000000000000000000),
    (153619557544904409189 / 1000000000000000000000),
    (3160147906386220620123 / 10000000000000000000000),
    (928834387982356027293 / 10000000000000000000000),
    (100905190330848086601 / 625000000000000000000),
    (547167894011421005169 / 10000000000000000000000),
    (384030799685991964737 / 10000000000000000000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(300000000000023 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-31383928571429 / 25000000000000),
    0,
    (-9 / 400),
    (5517857142857 / 25000000000000),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (627970086490270380927364055985581107 / 1000000000000000000000000000000000000)
  upper := (3098718392857360097 / 4934500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (19 / 4),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (459595986588326950638340595354559058 / 3926360377968581948517432435)]
  mass := ![
    (316238027129538889 / 50505050505050000000),
    (7760297479026317363 / 101010101010100000000),
    (2456421521937804737 / 101010101010100000000),
    (1637614347958199791 / 50505050505050000000),
    (3172877799169201489 / 101010101010100000000),
    (767631725605500849 / 25252525252525000000),
    (7164562772316997823 / 50505050505050000000),
    (14694664461589717551 / 50505050505050000000),
    (11825183963492603627 / 50505050505050000000),
    (1379909411506966353 / 25252525252525000000),
    (1111238307535091561 / 101010101010100000000),
    (6642573198906590579 / 101010101010100000000),
    (15751212681 / 250000000000000000000),
    (27878022609 / 40000000000000000000),
    (759955415949 / 5000000000000000000000),
    (430641402371 / 2500000000000000000000),
    (253318471983 / 1250000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (5319687911643 / 5000000000000000000000),
    (5826324855607 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-299999999999999 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    (6000000000001 / 100000000000000),
    (8999999999999 / 100000000000000),
    (-3672857142857 / 20000000000000),
    (5992857142857 / 25000000000000),
    0,
    (-44857142857143 / 100000000000000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2965988139660371887729768415317864689 / 5050505050505000000000000000000000000)
  upper := (-2897862357142850101 / 4934500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (50214008928627499 / 1233625000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((5795724714285698581 / 9869000000000000000), (3098718392857360097 / 4934500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5795724714285698581 / 9869000000000000000) : ℚ) : ℝ) (((3098718392857360097 / 4934500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 42) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (104 / 25),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (19 / 4),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (1820000106499516271350655898526181277105900000841 / 15548387096756206451612902672200000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000300000000),
    (156407916521820819141 / 2500000000000075000000),
    (3999765307102346529 / 131578947368425000000),
    (1333255102367448843 / 131578947368425000000),
    (40530955111990444827 / 5000000000000150000000),
    (385044073563659225859 / 10000000000000300000000),
    (344513118451768781031 / 10000000000000300000000),
    (1333255102367448843 / 131578947368425000000),
    (1013273877799161120681 / 10000000000000300000000),
    (197588406170815918533 / 2500000000000075000000),
    (16465700514242993211 / 625000000000018750000),
    (314114902117750947411 / 2000000000000060000000),
    (293849424561805724997 / 10000000000000300000000),
    (3999765307102346529 / 65789473684212500000),
    (1389165800208341859 / 8064516129032500000),
    (73462356140476431249 / 1250000000000037500000),
    (212787514337824835343 / 5000000000000150000000),
    (121592865335771334483 / 10000000000000300000000),
    (7460228925297710001 / 125000000000003750000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    (1 / 25000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    (-74000000000001 / 50000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (1128693889737489404342632932542806684715294679391 / 1818181818181854545454545454000000000000000000000)
  upper := (612649400000003529 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (104950500189947842969001657339575378140541584053 / 769722133502767103161929087000000000000)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1548593232889315041 / 24752475247525000000),
    (752431097375688951 / 24752475247525000000),
    (250810365791896317 / 24752475247525000000),
    (401296585267232127 / 49504950495050000000),
    (172972666063342629 / 3414134516900000000),
    (902917316851024761 / 49504950495050000000),
    (280907609686963479 / 19801980198020000000),
    (192432090995481051 / 1707067258450000000),
    (1222700533235370783 / 24752475247525000000),
    (4414262437937573199 / 99009900990100000000),
    (3110048535819316311 / 19801980198020000000),
    (2909400243186195297 / 99009900990100000000),
    (6019448779004521509 / 99009900990100000000),
    (4138371035565794181 / 19801980198020000000),
    (1787023856267385021 / 24752475247525000000),
    (6360550876480629213 / 99009900990100000000),
    (5250404227 / 83333333333332500000),
    (9292674203 / 13333333333333200000),
    (84439490661 / 555555555555550000000),
    (430641402371 / 2499999999999975000000),
    (28146496887 / 138888888888887500000),
    (341979937177 / 1249999999999987500000),
    (283716688621 / 999999999999990000000),
    (44584051069 / 133333333333332000000),
    (1975884081467 / 4999999999999950000000),
    (1621238220691 / 3333333333333300000000),
    (945722295403 / 1666666666666650000000),
    (1296990576553 / 1999999999999980000000),
    (4002431857331 / 4999999999999950000000),
    (8612828047421 / 9999999999999900000000),
    (2972270071267 / 3333333333333300000000),
    (1975884081467 / 2499999999999975000000),
    (84439490661 / 111111111111110000000),
    (14882460229 / 31249999999999687500),
    (34620191171 / 83333333333332500000),
    (2938494275003 / 9999999999999900000000),
    (1621238220689 / 9999999999999900000000),
    (529386577063 / 1999999999999980000000),
    (26257957741 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (157 / 1000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-53472164029581810181651869385045978959990741203 / 90009000900090009000900090000000000000000000000)
  upper := (-586293349999999901 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (6589012500000907 / 246725000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((2889842992063486741 / 4934500000000000000), (309282723809524561 / 493450000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2889842992063486741 / 4934500000000000000) : ℚ) : ℝ) (((309282723809524561 / 493450000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (47 / 10),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (2544554471260018576929644850484363621 / 5131480890018447354412860580)]
  mass := ![
    (627669017981725599 / 99009900990100000000),
    (1308743188210587789 / 19801980198020000000),
    (1508445199977924087 / 99009900990100000000),
    (3559715691631555599 / 49504950495050000000),
    (1155519185255699121 / 49504950495050000000),
    (1520985718266380289 / 9900990099010000000),
    (1078917004570235787 / 3414134516900000000),
    (19186992983077593003 / 99009900990100000000),
    (3887560669774887963 / 99009900990100000000),
    (2106807072651731043 / 49504950495050000000),
    (7112981973857308263 / 99009900990100000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (342486574121 / 400000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (3749113385347 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-25107142857143 / 20000000000000),
    0,
    (-9 / 400),
    (22071428571429 / 100000000000000),
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (485684934239144325384714631021400453 / 773514851485156250000000000000000000)
  upper := (123933615714285947 / 197380000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (1303333341155576927347055871428633 / 2591397849459290000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (737091792645181999839 / 10000000000000000000000),
    (174283106981468912757 / 2000000000000000000000),
    (40530955111990444827 / 10000000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (709291714459382784477 / 5000000000000000000000),
    (1454771781697382037549 / 5000000000000000000000),
    (1170693212385767759073 / 5000000000000000000000),
    (686275922092340710449 / 10000000000000000000000),
    (627795544002144497199 / 10000000000000000000000),
    (15751212681 / 250000000000000000000),
    (7729461068199 / 10000000000000000000000),
    (699158982673 / 2000000000000000000000),
    (5167696828453 / 10000000000000000000000),
    (6738271354747 / 10000000000000000000000),
    (9676765629749 / 10000000000000000000000),
    (2664910325261 / 2000000000000000000000),
    (17073665011653 / 10000000000000000000000),
    (16161718512513 / 10000000000000000000000),
    (342486574121 / 400000000000000000000),
    (4154422940521 / 10000000000000000000000),
    (3749113385347 / 10000000000000000000000),
    (172877599783 / 500000000000000000000),
    (78773873223 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (2250000000001 / 25000000000000),
    (-1836428571429 / 10000000000000),
    (2397142857143 / 10000000000000),
    0,
    (-5607142857143 / 12500000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-5872656516520107136412120527097839 / 10000000000000000000000000000000000)
  upper := (-5795724714285698581 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (400956071428598769 / 9869000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((579378757142855849 / 986900000000000000), (6196680785714319017 / 9869000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((579378757142855849 / 986900000000000000) : ℚ) : ℝ) (((6196680785714319017 / 9869000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (2 / 71),
    (376 / 9869),
    (516 / 9869),
    (713 / 9869),
    (991 / 9869),
    (1380 / 9869),
    (1922 / 9869),
    (2629 / 9869),
    (3478 / 9869),
    (4407 / 9869)]
def ask : Fin 10 → ℚ := ![
    (282 / 9869),
    (381 / 9869),
    (522 / 9869),
    (722 / 9869),
    (1000 / 9869),
    (1391 / 9869),
    (1936 / 9869),
    (2655 / 9869),
    (3507 / 9869),
    (4437 / 9869)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (623333340955132190137434760255974611473344444351 / 1727598566306227885304659457200000000000)]
  mass := ![
    (21131523605384761833 / 3333333333333400000000),
    (245697264215060666613 / 3333333333333400000000),
    (7720181926098179967 / 1666666666666700000000),
    (259591117264722134727 / 3333333333333400000000),
    (57901364445686349753 / 3333333333333400000000),
    (34077365533126341261 / 208333333333337500000),
    (212787514337824835343 / 3333333333333400000000),
    (104704967372583649137 / 666666666666680000000),
    (97949808187268574999 / 3333333333333400000000),
    (25331846944981528017 / 416666666666675000000),
    (455973245009567504307 / 3333333333333400000000),
    (192522036781879612929 / 1666666666666700000000),
    (155199782282902161651 / 1666666666666700000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (4661059884487 / 5000000000000050000000),
    (4002431857331 / 5000000000000050000000),
    (8612828047421 / 10000000000000100000000),
    (307476214269 / 344827586206900000000),
    (11703313405613 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-34357142857143 / 25000000000000),
    (12842857142857 / 20000000000000),
    (13 / 8),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4149266823064011499097190209217070376793252842233 / 6666666666666866666666666668000000000000000000000)
  upper := (614236714285717069 / 986900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (13033333411480398778856498447738648855517633337657 / 25913978494592900000000000000000000000000)]
  mass := ![
    (63394570816154285499 / 10000000000000000000000),
    (737091792645181999839 / 10000000000000000000000),
    (174283106981468912757 / 2000000000000000000000),
    (40530955111990444827 / 10000000000000000000000),
    (75995540834944584051 / 2500000000000000000000),
    (709291714459382784477 / 5000000000000000000000),
    (638362543013474506029 / 10000000000000000000000),
    (1215928653359013344817 / 10000000000000000000000),
    (466105983787640115513 / 5000000000000000000000),
    (162123820447861779309 / 5000000000000000000000),
    (417975474592145212281 / 2000000000000000000000),
    (138496115933738826813 / 2000000000000000000000),
    (167973174196968241233 / 2500000000000000000000),
    (15751212681 / 250000000000002500000),
    (7729461068199 / 10000000000000100000000),
    (24108930437 / 68965517241380000000),
    (5167696828453 / 10000000000000100000000),
    (6738271354747 / 10000000000000100000000),
    (9676765629749 / 10000000000000100000000),
    (4661059884487 / 5000000000000050000000),
    (4002431857331 / 5000000000000050000000),
    (8612828047421 / 10000000000000100000000),
    (307476214269 / 344827586206900000000),
    (11703313405613 / 10000000000000100000000),
    (52670177343 / 49504950495050000000),
    (728290606951 / 1250000000000012500000),
    (172877599783 / 500000000000005000000),
    (78773873223 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (2250000000001 / 25000000000000),
    (-20000000000001 / 25000000000000),
    (21 / 10),
    0,
    (-27475000000001 / 50000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-129999999999999 / 100000000000000),
    (15700000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-59157295589290259841927208775658271005195424673231 / 100000000000001000000000000000000000000000000000000)
  upper := (-5838233499999984941 / 9869000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = (304133642857185749 / 9869000000000000000) ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((578162312698410137 / 986900000000000000), (174265083836351737 / 278000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((578162312698410137 / 986900000000000000) : ℚ) : ℝ) (((174265083836351737 / 278000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row07.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row07
