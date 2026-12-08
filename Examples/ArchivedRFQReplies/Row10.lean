import Examples.ArchivedRFQRanking.Row10
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 10. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row10

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (4930693041221942018745817314542958287 / 2650910252354917598211434440)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (2804245599837741741 / 99009900990100000000),
    (4006065142625486787 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (6610007485332597753 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (951440471373714003 / 24752475247525000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (11216982399351957063 / 99009900990100000000),
    (3845822536920982167 / 19801980198020000000),
    (3445216022657740419 / 99009900990100000000),
    (4827308496864538311 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    (1 / 25000000000000),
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (229749340497119383681893694596757591 / 210396039603966707920792079250000000)
  upper := (10795364705882388623 / 9886000000000000000)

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
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (47 / 10),
    (24 / 5),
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
    (4930693041185236573568316580434054737 / 2650910252354917598211434440)]
  mass := ![
    (168845373799665057 / 24752475247525000000),
    (376852602359196711 / 4950495049505000000),
    (1301971171353555483 / 49504950495050000000),
    (100151628565810437 / 49504950495050000000),
    (2804245599837741741 / 99009900990100000000),
    (4006065142625486787 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (5408187942544852707 / 99009900990100000000),
    (2503790714141300529 / 49504950495050000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (1942941594173554161 / 9900990099010000000),
    (5878900596804062751 / 49504950495050000000),
    (1506280493627293923 / 19801980198020000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-228868006165742016387807067049764243 / 210396039603966707920792079250000000)
  upper := (-2285214999999997279 / 2100775000000000000)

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
    upper.upper + lower.upper = (704000000000824271 / 168062000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((10753952941173711153 / 9886000000000000000), (269884117647059629 / 247150000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10753952941173711153 / 9886000000000000000) : ℚ) : ℝ) (((269884117647059629 / 247150000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (5413055413866799023571617669 / 676115998706670006516780610)]
  mass := ![
    (696885173024077493 / 101010101010100000000),
    (4096165293318144637 / 50505050505050000000),
    (4291345539146140139 / 101010101010100000000),
    (6232668521140990933 / 101010101010100000000),
    (684571788387615381 / 10101010101010000000),
    (541526937082710373 / 5050505050505000000),
    (26156772810035299587 / 101010101010100000000),
    (523646330669597247 / 6313131313131250000),
    (945117767549832331 / 25252525252525000000),
    (8582691078293290379 / 50505050505050000000),
    (882109916379910849 / 50505050505050000000),
    (6675426394226543471 / 101010101010100000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
  lower := (468996049909426494512187561846706801 / 429292929292933585858585858500000000)
  upper := (1080030588235296471 / 988600000000000000)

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
    (9 / 2),
    (91 / 20),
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
    (530454307895208079542880905 / 66272756308872939955285861)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (4015053109292042763 / 49504950495050000000),
    (600909771393872523 / 12376237623762500000),
    (513277096398912153 / 12376237623762500000),
    (8212433542383584547 / 49504950495050000000),
    (600909771393872523 / 19801980198020000000),
    (24236694112887511893 / 99009900990100000000),
    (450682328545651917 / 24752475247525000000),
    (4156292585473707393 / 24752475247525000000),
    (10943234614608246819 / 99009900990100000000),
    (8345969047137338397 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588235033 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (23529411764707 / 100000000000000),
    (-70588235294121 / 100000000000000),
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
  lower := (-457095041910616383995369063553875167 / 420792079207933415841584158500000000)
  upper := (-10738894117645807059 / 9886000000000000000)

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
    upper.upper + lower.upper = (61411764707157651 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((2282014999999998929 / 2100775000000000000), (216006117647059259 / 197720000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2282014999999998929 / 2100775000000000000) : ℚ) : ℝ) (((216006117647059259 / 197720000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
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
    (1071696171946750645213760773187 / 133870967743919322580645121560)]
  mass := ![
    (68991632129383671807 / 9999999999999800000000),
    (47945849610841499097 / 1428571428571400000000),
    (475419780801102144447 / 4999999999999900000000),
    (1031762077483279121991 / 9999999999999800000000),
    (283228805583611915841 / 9999999999999800000000),
    (60691886910781124823 / 312499999999993750000),
    (149200888655691098523 / 2499999999999950000000),
    (98624316230056827837 / 2499999999999950000000),
    (1861217865263721161241 / 9999999999999800000000),
    (1830366156084438256119 / 9999999999999800000000),
    (352265826944641695327 / 4999999999999900000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (695427877807 / 1250000000000025000000),
    (1314990896217 / 3333333333333400000000),
    (2849146941803 / 3333333333333400000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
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
    (11764705882353 / 25000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (23204683390208375251871290087820574551 / 21249999999999999999999999991500000000)
  upper := (539768235294120269 / 494300000000000000)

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
    (9 / 2),
    (91 / 20),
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
    (16744165967929180674649997941 / 2091733870998781250000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (162752816395371819771 / 5000000000000000000000),
    (60691886910781124823 / 625000000000000000000),
    (37831276174387234473 / 400000000000000000000),
    (96095487608745114303 / 2000000000000000000000),
    (424843208375467873761 / 2500000000000000000000),
    (359093664222163321869 / 5000000000000000000000),
    (758648586384614060289 / 10000000000000000000000),
    (2144446670847833077077 / 10000000000000000000000),
    (307303254058267428687 / 2000000000000000000000),
    (2193758828962411491 / 62500000000000000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (695427877807 / 1250000000000025000000),
    (1314990896217 / 3333333333333400000000),
    (2849146941803 / 3333333333333400000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-23115668622739691155168872749375541169 / 21250000000000425000000000000000000000)
  upper := (-2285214999999997279 / 2100775000000000000)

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
    upper.upper + lower.upper = (35200000000055457 / 8403100000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((10753952941176062613 / 9886000000000000000), (269884117647059629 / 247150000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10753952941176062613 / 9886000000000000000) : ℚ) : ℝ) (((269884117647059629 / 247150000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (4930693041221942018745817314542958287 / 2650910252354917598211434440)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (2804245599837741741 / 99009900990100000000),
    (4006065142625486787 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (6610007485332597753 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (951440471373714003 / 24752475247525000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (11216982399351957063 / 99009900990100000000),
    (3845822536920982167 / 19801980198020000000),
    (3445216022657740419 / 99009900990100000000),
    (4827308496864538311 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    (1 / 25000000000000),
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (229749340497119383681893694596757591 / 210396039603966707920792079250000000)
  upper := (10795364705882388623 / 9886000000000000000)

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
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (47 / 10),
    (24 / 5),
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
    (4930693041185236573568316580434054737 / 2650910252354917598211434440)]
  mass := ![
    (168845373799665057 / 24752475247525000000),
    (376852602359196711 / 4950495049505000000),
    (1301971171353555483 / 49504950495050000000),
    (100151628565810437 / 49504950495050000000),
    (2804245599837741741 / 99009900990100000000),
    (4006065142625486787 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (5408187942544852707 / 99009900990100000000),
    (2503790714141300529 / 49504950495050000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (1942941594173554161 / 9900990099010000000),
    (5878900596804062751 / 49504950495050000000),
    (1506280493627293923 / 19801980198020000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-228868006165742016387807067049764243 / 210396039603966707920792079250000000)
  upper := (-2285214999999997279 / 2100775000000000000)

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
    upper.upper + lower.upper = (704000000000824271 / 168062000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((457042999999999789 / 420155000000000000), (539768235294118863 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((457042999999999789 / 420155000000000000) : ℚ) : ℝ) (((539768235294118863 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (5413055413866799023571617669 / 676115998706670006516780610)]
  mass := ![
    (696885173024077493 / 101010101010100000000),
    (4096165293318144637 / 50505050505050000000),
    (4291345539146140139 / 101010101010100000000),
    (6232668521140990933 / 101010101010100000000),
    (684571788387615381 / 10101010101010000000),
    (541526937082710373 / 5050505050505000000),
    (26156772810035299587 / 101010101010100000000),
    (523646330669597247 / 6313131313131250000),
    (945117767549832331 / 25252525252525000000),
    (8582691078293290379 / 50505050505050000000),
    (882109916379910849 / 50505050505050000000),
    (6675426394226543471 / 101010101010100000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
  lower := (468996049909426494512187561846706801 / 429292929292933585858585858500000000)
  upper := (1080030588235296471 / 988600000000000000)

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
    (9 / 2),
    (91 / 20),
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
    (530454307895208079542880905 / 66272756308872939955285861)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (4015053109292042763 / 49504950495050000000),
    (600909771393872523 / 12376237623762500000),
    (513277096398912153 / 12376237623762500000),
    (8212433542383584547 / 49504950495050000000),
    (600909771393872523 / 19801980198020000000),
    (24236694112887511893 / 99009900990100000000),
    (450682328545651917 / 24752475247525000000),
    (4156292585473707393 / 24752475247525000000),
    (10943234614608246819 / 99009900990100000000),
    (8345969047137338397 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-2376470588235033 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (23529411764707 / 100000000000000),
    (-70588235294121 / 100000000000000),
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
  lower := (-457095041910616383995369063553875167 / 420792079207933415841584158500000000)
  upper := (-10738894117645807059 / 9886000000000000000)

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
    upper.upper + lower.upper = (61411764707157651 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((2282014999999998929 / 2100775000000000000), (216006117647059259 / 197720000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2282014999999998929 / 2100775000000000000) : ℚ) : ℝ) (((216006117647059259 / 197720000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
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
    (1071696171946750645213760773187 / 133870967743919322580645121560)]
  mass := ![
    (68991632129383671807 / 9999999999999800000000),
    (47945849610841499097 / 1428571428571400000000),
    (475419780801102144447 / 4999999999999900000000),
    (1031762077483279121991 / 9999999999999800000000),
    (283228805583611915841 / 9999999999999800000000),
    (60691886910781124823 / 312499999999993750000),
    (149200888655691098523 / 2499999999999950000000),
    (98624316230056827837 / 2499999999999950000000),
    (1861217865263721161241 / 9999999999999800000000),
    (1830366156084438256119 / 9999999999999800000000),
    (352265826944641695327 / 4999999999999900000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (695427877807 / 1250000000000025000000),
    (1314990896217 / 3333333333333400000000),
    (2849146941803 / 3333333333333400000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(23764705882353 / 20000000000000), 0, Sum.elim ![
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
    (11764705882353 / 25000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (23204683390208375251871290087820574551 / 21249999999999999999999999991500000000)
  upper := (539768235294120269 / 494300000000000000)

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
    (9 / 2),
    (91 / 20),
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
    (16744165967929180674649997941 / 2091733870998781250000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (162752816395371819771 / 5000000000000000000000),
    (60691886910781124823 / 625000000000000000000),
    (37831276174387234473 / 400000000000000000000),
    (96095487608745114303 / 2000000000000000000000),
    (424843208375467873761 / 2500000000000000000000),
    (359093664222163321869 / 5000000000000000000000),
    (758648586384614060289 / 10000000000000000000000),
    (2144446670847833077077 / 10000000000000000000000),
    (307303254058267428687 / 2000000000000000000000),
    (2193758828962411491 / 62500000000000000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (695427877807 / 1250000000000025000000),
    (1314990896217 / 3333333333333400000000),
    (2849146941803 / 3333333333333400000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (8850900262997 / 10000000000000200000000),
    (2200080922517 / 2500000000000050000000),
    (6170341897633 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-23115668622739691155168872749375541169 / 21250000000000425000000000000000000000)
  upper := (-2285214999999997279 / 2100775000000000000)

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
    upper.upper + lower.upper = (35200000000055457 / 8403100000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((1075395294117645009 / 988600000000000000), (539768235294279609 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1075395294117645009 / 988600000000000000) : ℚ) : ℝ) (((539768235294279609 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (106099181479972986372003902353 / 13254551261774587991057172200)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (250379071414031043 / 24752475247525000000),
    (600909771393872523 / 49504950495050000000),
    (600909771393872523 / 12376237623762500000),
    (801213028525493397 / 99009900990100000000),
    (6610007485332597753 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (1452198614201776089 / 99009900990100000000),
    (5883908178231214659 / 49504950495050000000),
    (8763267499496037 / 154702970297031250),
    (2503790714141300529 / 49504950495050000000),
    (14021227999190688903 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (18828506170341669087 / 99009900990100000000),
    (7271008233867144657 / 99009900990100000000),
    (6409704228200976879 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (1074241651819646357580359579352353263 / 1014851485148545297029702970500000000)
  upper := (5232269512195127313 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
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
    (1076621330897520146900003131 / 133870967743922000000000000)]
  mass := ![
    (22997210709794557269 / 3333333333333400000000),
    (233257422913525747539 / 3333333333333400000000),
    (107896687841399777463 / 3333333333333400000000),
    (8429428737605711781 / 833333333333350000000),
    (20230628970260374941 / 833333333333350000000),
    (20230628970260374941 / 833333333333350000000),
    (67435429900879027581 / 3333333333333400000000),
    (222536918672864124351 / 3333333333333400000000),
    (20230628970260374941 / 1666666666666700000000),
    (155101488772018430103 / 3333333333333400000000),
    (337177149504328471239 / 3333333333333400000000),
    (295030005816366579 / 5208333333333437500),
    (84294287376090451143 / 1666666666666700000000),
    (472048009306086526401 / 3333333333333400000000),
    (26974171960358277699 / 3333333333333400000000),
    (633893041068169525929 / 3333333333333400000000),
    (244790610540193870119 / 3333333333333400000000),
    (215793375682766221593 / 3333333333333400000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-214529941347505337742257 / 205000000000004100000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634175511 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1030557560975566653 / 988600000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1030557560975566653 / 988600000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (735000003365287879480521956031099439689 / 1338709677439220000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (405520364038496319063 / 5000000000000000000000),
    (424843208375467873761 / 5000000000000000000000),
    (384381950434880457213 / 10000000000000000000000),
    (63220715532092838357 / 5000000000000000000000),
    (359093664222163321869 / 5000000000000000000000),
    (594274726001352680559 / 5000000000000000000000),
    (52683929610060698631 / 625000000000000000000),
    (664913338822566545283 / 2000000000000000000000),
    (1685211393222785899251 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (10849840683378208213154875468231620477 / 10250000000000102500000000000000000000)
  upper := (5232269512195124903 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (7350000034148430089849680205824257941446900003131 / 13387096774392200000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (405520364038496319063 / 5000000000000000000000),
    (60691886910781124823 / 625000000000000000000),
    (809225158807748331 / 400000000000000000000),
    (25288286212817135343 / 5000000000000000000000),
    (1213837738215722496459 / 10000000000000000000000),
    (1011531448512985413717 / 10000000000000000000000),
    (52683929610060698631 / 625000000000000000000),
    (664913338822566545283 / 2000000000000000000000),
    (1685211393222785899251 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (-107264970673751601520835454377633441253 / 102500000000001025000000000000000000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634170691 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((12881969512195109757 / 12357500000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((12881969512195109757 / 12357500000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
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
    (19 / 4),
    (24 / 5),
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
    (1337506647453799662969700120303 / 167338709679902500000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (892741345072286460003 / 10000000000000000000000),
    (117337648027523507991 / 2000000000000000000000),
    (131499088306709103783 / 10000000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (217479261430307363949 / 5000000000000000000000),
    (359093664222163321869 / 10000000000000000000000),
    (594274726001352680559 / 5000000000000000000000),
    (1921909752175002286059 / 10000000000000000000000),
    (930608932631810580621 / 10000000000000000000000),
    (809225158810448330973 / 5000000000000000000000),
    (173983409144265891159 / 10000000000000000000000),
    (1207768549524614383977 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (3692089823993 / 10000000000000100000000),
    (3439206959337 / 10000000000000100000000),
    (5816305887113 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (86798725467026295705232703752152963753 / 82000000000000820000000000000000000000)
  upper := (5232269512195124903 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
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
    (19 / 4),
    (24 / 5),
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
    (6323735152427899338660839554549817647243 / 787476280846600000000000000000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (892741345072286460003 / 10000000000000000000000),
    (27817114834128848877 / 2500000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (60691886910781124823 / 1000000000000000000000),
    (182075660732343374469 / 5000000000000000000000),
    (60691886910781124823 / 1000000000000000000000),
    (1011531448512985413717 / 10000000000000000000000),
    (1921909752175002286059 / 10000000000000000000000),
    (930608932631810580621 / 10000000000000000000000),
    (809225158810448330973 / 5000000000000000000000),
    (86991704572182945579 / 5000000000000000000000),
    (603884274762257191989 / 5000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (3692089823993 / 10000000000000100000000),
    (3439206959337 / 10000000000000100000000),
    (5816305887113 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-214529941347504753041655408770766882351 / 205000000000002050000000000000000000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634170691 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1030557560975566653 / 988600000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1030557560975566653 / 988600000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (106099181479972986372003902353 / 13254551261774587991057172200)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (250379071414031043 / 24752475247525000000),
    (600909771393872523 / 49504950495050000000),
    (600909771393872523 / 12376237623762500000),
    (801213028525493397 / 99009900990100000000),
    (6610007485332597753 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (1452198614201776089 / 99009900990100000000),
    (5883908178231214659 / 49504950495050000000),
    (8763267499496037 / 154702970297031250),
    (2503790714141300529 / 49504950495050000000),
    (14021227999190688903 / 99009900990100000000),
    (801213028525493397 / 99009900990100000000),
    (18828506170341669087 / 99009900990100000000),
    (7271008233867144657 / 99009900990100000000),
    (6409704228200976879 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (1074241651819646357580359579352353263 / 1014851485148545297029702970500000000)
  upper := (5232269512195127313 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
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
    (1076621330897520146900003131 / 133870967743922000000000000)]
  mass := ![
    (22997210709794557269 / 3333333333333400000000),
    (233257422913525747539 / 3333333333333400000000),
    (107896687841399777463 / 3333333333333400000000),
    (8429428737605711781 / 833333333333350000000),
    (20230628970260374941 / 833333333333350000000),
    (20230628970260374941 / 833333333333350000000),
    (67435429900879027581 / 3333333333333400000000),
    (222536918672864124351 / 3333333333333400000000),
    (20230628970260374941 / 1666666666666700000000),
    (155101488772018430103 / 3333333333333400000000),
    (337177149504328471239 / 3333333333333400000000),
    (295030005816366579 / 5208333333333437500),
    (84294287376090451143 / 1666666666666700000000),
    (472048009306086526401 / 3333333333333400000000),
    (26974171960358277699 / 3333333333333400000000),
    (633893041068169525929 / 3333333333333400000000),
    (244790610540193870119 / 3333333333333400000000),
    (215793375682766221593 / 3333333333333400000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-214529941347505337742257 / 205000000000004100000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634175511 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((1030557560975566653 / 988600000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1030557560975566653 / 988600000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (735000003365287879480521956031099439689 / 1338709677439220000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (405520364038496319063 / 5000000000000000000000),
    (424843208375467873761 / 5000000000000000000000),
    (384381950434880457213 / 10000000000000000000000),
    (63220715532092838357 / 5000000000000000000000),
    (359093664222163321869 / 5000000000000000000000),
    (594274726001352680559 / 5000000000000000000000),
    (52683929610060698631 / 625000000000000000000),
    (664913338822566545283 / 2000000000000000000000),
    (1685211393222785899251 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (10849840683378208213154875468231620477 / 10250000000000102500000000000000000000)
  upper := (5232269512195124903 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (7350000034148430089849680205824257941446900003131 / 13387096774392200000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (405520364038496319063 / 5000000000000000000000),
    (60691886910781124823 / 625000000000000000000),
    (809225158807748331 / 400000000000000000000),
    (25288286212817135343 / 5000000000000000000000),
    (1213837738215722496459 / 10000000000000000000000),
    (1011531448512985413717 / 10000000000000000000000),
    (52683929610060698631 / 625000000000000000000),
    (664913338822566545283 / 2000000000000000000000),
    (1685211393222785899251 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (-107264970673751601520835454377633441253 / 102500000000001025000000000000000000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634170691 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((12881969512195109757 / 12357500000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((12881969512195109757 / 12357500000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 28) where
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
    (19 / 4),
    (24 / 5),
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
    (1337506647453799662969700120303 / 167338709679902500000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (892741345072286460003 / 10000000000000000000000),
    (117337648027523507991 / 2000000000000000000000),
    (131499088306709103783 / 10000000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (217479261430307363949 / 5000000000000000000000),
    (359093664222163321869 / 10000000000000000000000),
    (594274726001352680559 / 5000000000000000000000),
    (1921909752175002286059 / 10000000000000000000000),
    (930608932631810580621 / 10000000000000000000000),
    (809225158810448330973 / 5000000000000000000000),
    (173983409144265891159 / 10000000000000000000000),
    (1207768549524614383977 / 10000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (3692089823993 / 10000000000000100000000),
    (3439206959337 / 10000000000000100000000),
    (5816305887113 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (86798725467026295705232703752152963753 / 82000000000000820000000000000000000000)
  upper := (5232269512195124903 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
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
    (19 / 4),
    (24 / 5),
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
    (6323735152427899338660839554549817647243 / 787476280846600000000000000000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (892741345072286460003 / 10000000000000000000000),
    (27817114834128848877 / 2500000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (60691886910781124823 / 1000000000000000000000),
    (182075660732343374469 / 5000000000000000000000),
    (60691886910781124823 / 1000000000000000000000),
    (1011531448512985413717 / 10000000000000000000000),
    (1921909752175002286059 / 10000000000000000000000),
    (930608932631810580621 / 10000000000000000000000),
    (809225158810448330973 / 5000000000000000000000),
    (86991704572182945579 / 5000000000000000000000),
    (603884274762257191989 / 5000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (3692089823993 / 10000000000000100000000),
    (3439206959337 / 10000000000000100000000),
    (5816305887113 / 10000000000000100000000),
    (7535909366781 / 10000000000000100000000),
    (5968035605907 / 10000000000000100000000),
    (5664576168319 / 5000000000000050000000),
    (17853530244791 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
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
  lower := (-214529941347504753041655408770766882351 / 205000000000002050000000000000000000000)
  upper := (-2069115121951215823 / 1977200000000000000)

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
    upper.upper + lower.upper = (118963414634170691 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((1030557560975566653 / 988600000000000000), (525351951219512201 / 494300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1030557560975566653 / 988600000000000000) : ℚ) : ℝ) (((525351951219512201 / 494300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
    (24 / 5),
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
    (536184314921046359104941785391269535437 / 66272756308872939955285861000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (4006065142625486787 / 99009900990100000000),
    (320485211409999339 / 19801980198020000000),
    (1389603846348515853 / 49504950495050000000),
    (4819797124721830251 / 49504950495050000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (22649675998692346659 / 99009900990100000000),
    (3249535148384846211 / 49504950495050000000),
    (329995631310934743 / 3414134516900000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(3 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (18461538461539 / 50000000000000),
    0,
    (23076923076923 / 25000000000000),
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-12923076923077 / 10000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (6353657885336664675703748638199927 / 82508250825084983498349835000000000)
  upper := (761284615384621839 / 9886000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
    (24 / 5),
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
    (532634471569898467816121462434863696371 / 66272756308872939955285861000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (4006065142625486787 / 99009900990100000000),
    (320485211409999339 / 19801980198020000000),
    (2003032571313238443 / 99009900990100000000),
    (258725040461264421 / 12376237623762500000),
    (8345969047137338397 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (14688905522961438351 / 99009900990100000000),
    (10349001618449586741 / 99009900990100000000),
    (430652002833083889 / 24752475247525000000),
    (597905222536789299 / 4950495049505000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-624946172104599876212650473237121 / 16501650165016996699669967000000000)
  upper := (-374399999999996617 / 9886000000000000000)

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
    upper.upper + lower.upper = (193442307692312611 / 4943000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (54266016697644642496163782180512871435657 / 6693548387196100000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (370116763340532329583 / 5000000000000000000000),
    (885090017449099737 / 62500000000000000000),
    (51840986736290127453 / 625000000000000000000),
    (1184936839686731484639 / 10000000000000000000000),
    (1352562051154479353199 / 10000000000000000000000),
    (757564802690051897343 / 5000000000000000000000),
    (2785324095726858764199 / 10000000000000000000000),
    (777867683906623083147 / 10000000000000000000000),
    (603884274762257191989 / 10000000000000000000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (3085170948817 / 10000000000000200000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (4417020702677 / 3333333333333400000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (341897631731746885494641948173396723 / 4166666666666750000000000000000000000)
  upper := (405600000000001563 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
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
    (53362098452537113219748649463181612443 / 6627275630887293995528586100000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (3664522409312201283 / 49504950495050000000),
    (8763267499496037 / 618811881188125000),
    (513277096398912153 / 6188118811881250000),
    (1273356420334752501 / 9900990099010000000),
    (11989580676857657379 / 99009900990100000000),
    (11789277419730987 / 396039603960400000),
    (5279421562961229387 / 49504950495050000000),
    (29473193549318556609 / 99009900990100000000),
    (7701660236699238447 / 99009900990100000000),
    (5979052225368883089 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (3085170948817 / 10000000000000200000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (4417020702677 / 3333333333333400000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-637393589508831239782823130262031 / 20627062706271245874587458750000000)
  upper := (-1527428571428538391 / 49430000000000000000)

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
    upper.upper + lower.upper = (2528571428571477239 / 49430000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.chosen strikes bid ask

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
    (125757575047671331462437925429658715844787061113 / 67611599870667000651678061000000000000)]
  mass := ![
    (172256391452183543 / 25252525252525000000),
    (8506714875218708983 / 101010101010100000000),
    (255437234472900357 / 25252525252525000000),
    (255437234472900357 / 25252525252525000000),
    (4086995751567415813 / 101010101010100000000),
    (1328273619259687917 / 50505050505050000000),
    (11969058986734661461 / 101010101010100000000),
    (7852870408369274929 / 50505050505050000000),
    (2889481669003162819 / 25252525252525000000),
    (14918750861005419191 / 50505050505050000000),
    (6472779521545941511 / 50505050505050000000),
    (505765724256484121 / 50505050505050000000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (2023062917257 / 10000000000000100000000),
    (26552700789 / 125000000000001250000),
    (74992849519 / 172413793103450000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (1789146267449 / 1250000000000012500000),
    (1785353024479 / 1000000000000010000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (4299008699169 / 10000000000000100000000),
    (1559389948641 / 5000000000000050000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (10360534294901317167220443356755191 / 126262626262626262626262626250000000)
  upper := (405600000000001563 / 4943000000000000000)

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
    (2489999985861598437588849403246854824713842856743 / 1338709677439220000000000000000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (842164772646652189317 / 10000000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (404612579405174165487 / 10000000000000000000000),
    (131499088306709103783 / 5000000000000000000000),
    (128608998453810002601 / 1000000000000000000000),
    (1210947648362623395279 / 10000000000000000000000),
    (1190717019392829687 / 40000000000000000000),
    (533221577859084168087 / 5000000000000000000000),
    (2976792548481174217509 / 10000000000000000000000),
    (640805172633048209589 / 5000000000000000000000),
    (50070806701391927979 / 5000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (2023062917257 / 10000000000000100000000),
    (26552700789 / 125000000000001250000),
    (74992849519 / 172413793103450000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (1789146267449 / 1250000000000012500000),
    (1785353024479 / 1000000000000010000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (4299008699169 / 10000000000000100000000),
    (1559389948641 / 5000000000000050000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (-772521030484695737406176786997459609 / 25000000000000250000000000000000000000)
  upper := (-1527428571428538391 / 49430000000000000000)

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
    upper.upper + lower.upper = (2528571428571477239 / 49430000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
    (24 / 5),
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
    (536184314921046359104941785391269535437 / 66272756308872939955285861000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (4006065142625486787 / 99009900990100000000),
    (320485211409999339 / 19801980198020000000),
    (1389603846348515853 / 49504950495050000000),
    (4819797124721830251 / 49504950495050000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (22649675998692346659 / 99009900990100000000),
    (3249535148384846211 / 49504950495050000000),
    (329995631310934743 / 3414134516900000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(3 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (18461538461539 / 50000000000000),
    0,
    (23076923076923 / 25000000000000),
    0,
    0] ![
    0,
    0,
    (3 / 2),
    (-209999999999999 / 100000000000000),
    0,
    0,
    (-12923076923077 / 10000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (6353657885336664675703748638199927 / 82508250825084983498349835000000000)
  upper := (761284615384621839 / 9886000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (19 / 4),
    (24 / 5),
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
    (532634471569898467816121462434863696371 / 66272756308872939955285861000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6928438304362150917 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (100151628565810437 / 49504950495050000000),
    (4006065142625486787 / 99009900990100000000),
    (320485211409999339 / 19801980198020000000),
    (2003032571313238443 / 99009900990100000000),
    (258725040461264421 / 12376237623762500000),
    (8345969047137338397 / 99009900990100000000),
    (1301971171353555483 / 49504950495050000000),
    (4707126542585169747 / 49504950495050000000),
    (1502274428485176357 / 49504950495050000000),
    (13019711713534564731 / 99009900990100000000),
    (3204852114100983489 / 99009900990100000000),
    (14688905522961438351 / 99009900990100000000),
    (10349001618449586741 / 99009900990100000000),
    (430652002833083889 / 24752475247525000000),
    (597905222536789299 / 4950495049505000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-624946172104599876212650473237121 / 16501650165016996699669967000000000)
  upper := (-374399999999996617 / 9886000000000000000)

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
    upper.upper + lower.upper = (193442307692312611 / 4943000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (54266016697644642496163782180512871435657 / 6693548387196100000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (370116763340532329583 / 5000000000000000000000),
    (885090017449099737 / 62500000000000000000),
    (51840986736290127453 / 625000000000000000000),
    (1184936839686731484639 / 10000000000000000000000),
    (1352562051154479353199 / 10000000000000000000000),
    (757564802690051897343 / 5000000000000000000000),
    (2785324095726858764199 / 10000000000000000000000),
    (777867683906623083147 / 10000000000000000000000),
    (603884274762257191989 / 10000000000000000000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (3085170948817 / 10000000000000200000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (4417020702677 / 3333333333333400000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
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
  lower := (341897631731746885494641948173396723 / 4166666666666750000000000000000000000)
  upper := (405600000000001563 / 4943000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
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
    (53362098452537113219748649463181612443 / 6627275630887293995528586100000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (3664522409312201283 / 49504950495050000000),
    (8763267499496037 / 618811881188125000),
    (513277096398912153 / 6188118811881250000),
    (1273356420334752501 / 9900990099010000000),
    (11989580676857657379 / 99009900990100000000),
    (11789277419730987 / 396039603960400000),
    (5279421562961229387 / 49504950495050000000),
    (29473193549318556609 / 99009900990100000000),
    (7701660236699238447 / 99009900990100000000),
    (5979052225368883089 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (3085170948817 / 10000000000000200000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (17853530244791 / 10000000000000200000000),
    (4417020702677 / 3333333333333400000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-637393589508831239782823130262031 / 20627062706271245874587458750000000)
  upper := (-1527428571428538391 / 49430000000000000000)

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
    upper.upper + lower.upper = (2528571428571477239 / 49430000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.chosen strikes bid ask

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
    (125757575047671331462437925429658715844787061113 / 67611599870667000651678061000000000000)]
  mass := ![
    (172256391452183543 / 25252525252525000000),
    (8506714875218708983 / 101010101010100000000),
    (255437234472900357 / 25252525252525000000),
    (255437234472900357 / 25252525252525000000),
    (4086995751567415813 / 101010101010100000000),
    (1328273619259687917 / 50505050505050000000),
    (11969058986734661461 / 101010101010100000000),
    (7852870408369274929 / 50505050505050000000),
    (2889481669003162819 / 25252525252525000000),
    (14918750861005419191 / 50505050505050000000),
    (6472779521545941511 / 50505050505050000000),
    (505765724256484121 / 50505050505050000000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (2023062917257 / 10000000000000100000000),
    (26552700789 / 125000000000001250000),
    (74992849519 / 172413793103450000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (1789146267449 / 1250000000000012500000),
    (1785353024479 / 1000000000000010000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (4299008699169 / 10000000000000100000000),
    (1559389948641 / 5000000000000050000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (10360534294901317167220443356755191 / 126262626262626262626262626250000000)
  upper := (405600000000001563 / 4943000000000000000)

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
    (2489999985861598437588849403246854824713842856743 / 1338709677439220000000000000000000000000)]
  mass := ![
    (17053382753766170757 / 2500000000000000000000),
    (842164772646652189317 / 10000000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (404612579405174165487 / 10000000000000000000000),
    (131499088306709103783 / 5000000000000000000000),
    (128608998453810002601 / 1000000000000000000000),
    (1210947648362623395279 / 10000000000000000000000),
    (1190717019392829687 / 40000000000000000000),
    (533221577859084168087 / 5000000000000000000000),
    (2976792548481174217509 / 10000000000000000000000),
    (640805172633048209589 / 5000000000000000000000),
    (50070806701391927979 / 5000000000000000000000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (2023062917257 / 10000000000000100000000),
    (26552700789 / 125000000000001250000),
    (74992849519 / 172413793103450000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (1789146267449 / 1250000000000012500000),
    (1785353024479 / 1000000000000010000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (4299008699169 / 10000000000000100000000),
    (1559389948641 / 5000000000000050000000),
    (13541469527 / 5000000000000050000000)]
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
  lower := (-772521030484695737406176786997459609 / 25000000000000250000000000000000000000)
  upper := (-1527428571428538391 / 49430000000000000000)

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
    upper.upper + lower.upper = (2528571428571477239 / 49430000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((1527428571428538391 / 49430000000000000000), (405600000000001563 / 4943000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1527428571428538391 / 49430000000000000000) : ℚ) : ℝ) (((405600000000001563 / 4943000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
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
    (163999999439705216866681647299999527 / 133870967743922000000000000)]
  mass := ![
    (22997210709794557269 / 3333333333333400000000),
    (233257422913525747539 / 3333333333333400000000),
    (107896687841399777463 / 3333333333333400000000),
    (8429428737605711781 / 833333333333350000000),
    (20230628970260374941 / 1666666666666700000000),
    (60691886910781124823 / 1666666666666700000000),
    (26974171960358277699 / 3333333333333400000000),
    (84294287376090451143 / 1666666666666700000000),
    (66592487027108456403 / 666666666666680000000),
    (73546765735632335289 / 833333333333350000000),
    (50576572425667604019 / 1666666666666700000000),
    (547912867944571265763 / 3333333333333400000000),
    (85980173123631593499 / 3333333333333400000000),
    (60691886910781124823 / 1666666666666700000000),
    (278171148341055155439 / 1666666666666700000000),
    (295030005816366579 / 2604166666666718750),
    (160496323164070085643 / 3333333333333400000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    (1 / 25000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-74000000000001 / 50000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (622566356341419012830727053424175601 / 1000000000000020000000000000000000000)
  upper := (615469100000003843 / 988600000000000000)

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
    (6054545421220093264846959300572567903232700001323 / 3346774193598050000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (699772268740577242617 / 10000000000000000000000),
    (323690063524199332389 / 10000000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (60691886910781124823 / 5000000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (60691886910781124823 / 2500000000000000000000),
    (111268459336415395509 / 5000000000000000000000),
    (69542787085272122193 / 625000000000000000000),
    (146672060034379384989 / 2500000000000000000000),
    (485535095286348998583 / 10000000000000000000000),
    (1643738603833713797289 / 10000000000000000000000),
    (128970259685397390249 / 5000000000000000000000),
    (182075660732343374469 / 5000000000000000000000),
    (1188549452002805361117 / 5000000000000000000000),
    (78738527526314716863 / 1250000000000000000000),
    (55284791531452079157 / 2000000000000000000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
  lower := (-14859356669984077949000893732456224727834841047949 / 25000000000000500000000000000000000000000000000000)
  upper := (-36724899999999993 / 61787500000000000)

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
    upper.upper + lower.upper = (5574140000000791 / 197720000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1160991047618885689 / 1977200000000000000), (6224111714285723369 / 9886000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1160991047618885689 / 1977200000000000000) : ℚ) : ℝ) (((6224111714285723369 / 9886000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (248999998589694630866888107299999527 / 133870967743922000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (6670905545192924079 / 99009900990100000000),
    (1359200673391161447 / 49504950495050000000),
    (3448077497759818737 / 49504950495050000000),
    (364838075489242971 / 12376237623762500000),
    (4292212652813516607 / 24752475247525000000),
    (7010613999595839501 / 99009900990100000000),
    (16274639641917958389 / 99009900990100000000),
    (4356595842605328267 / 99009900990100000000),
    (19529567570299371849 / 99009900990100000000),
    (5007581428283591157 / 49504950495050000000),
    (681031074246124833 / 19801980198020000000),
    (170257768561778733 / 12376237623762500000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (5133522152539 / 5000000000000050000000),
    (8092251669027 / 10000000000000100000000),
    (13807404410277 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (12842857142857 / 20000000000000),
    (79 / 40),
    (-7 / 20),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (625107034331095828274232793424175601 / 1000000000000010000000000000000000000)
  upper := (6179808142857147843 / 9886000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (7323529370624389169162983135294301 / 3937381404233000000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (4015053109292042763 / 49504950495050000000),
    (600909771393872523 / 6188118811881250000),
    (100151628565810437 / 99009900990100000000),
    (2553866528424700797 / 49504950495050000000),
    (6760234928180818359 / 49504950495050000000),
    (7010613999595839501 / 99009900990100000000),
    (16274639641917958389 / 99009900990100000000),
    (4356595842605328267 / 99009900990100000000),
    (161181527222838177 / 618811881188125000),
    (2476249016286024441 / 49504950495050000000),
    (357040555836525099 / 9900990099010000000),
    (686025822583 / 10000000000000100000000),
    (1064863806367 / 1250000000000012500000),
    (3894396115719 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (5133522152539 / 5000000000000050000000),
    (8092251669027 / 10000000000000100000000),
    (13807404410277 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999999 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (2250000000001 / 25000000000000),
    (-20000000000001 / 25000000000000),
    (210000000000001 / 100000000000000),
    (7850000000001 / 100000000000000),
    (-47100000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-295604440718766377650436226156119771 / 500000000000005000000000000000000000)
  upper := (-5844690999999985647 / 9886000000000000000)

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
    upper.upper + lower.upper = (83779285714290549 / 2471500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((5804955238094812799 / 9886000000000000000), (12448223428571467 / 19772000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5804955238094812799 / 9886000000000000000) : ℚ) : ℝ) (((12448223428571467 / 19772000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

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
    (231 / 50),
    (93 / 20),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (248999998588162300881964257299999527 / 133870967743922000000000000)]
  mass := ![
    (168845373799665057 / 24752475247525000000),
    (8338265075709427617 / 99009900990100000000),
    (211749157538944047 / 19801980198020000000),
    (3448077497759818737 / 49504950495050000000),
    (364838075489242971 / 12376237623762500000),
    (4292212652813516607 / 24752475247525000000),
    (7010613999595839501 / 99009900990100000000),
    (16274639641917958389 / 99009900990100000000),
    (4356595842605328267 / 99009900990100000000),
    (19529567570299371849 / 99009900990100000000),
    (5007581428283591157 / 49504950495050000000),
    (681031074246124833 / 19801980198020000000),
    (170257768561778733 / 12376237623762500000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (3085170948817 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (5133522152539 / 5000000000000050000000),
    (8092251669027 / 10000000000000100000000),
    (13807404410277 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (12842857142857 / 20000000000000),
    (79 / 40),
    (-7 / 20),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (625107034331097688274214493424175601 / 1000000000000010000000000000000000000)
  upper := (6179808142857147843 / 9886000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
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
    (4619999999999 / 1000000000000),
    (237 / 50),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (124499999299655673885236558300003117 / 66935483871961000000000000)]
  mass := ![
    (168845373799665057 / 24752475247525000000),
    (8338265075709427617 / 99009900990100000000),
    (1802729314181617569 / 19801980198020000000),
    (400606514262251649 / 99009900990100000000),
    (2553866528424700797 / 49504950495050000000),
    (6760234928180818359 / 49504950495050000000),
    (7010613999595839501 / 99009900990100000000),
    (16274639641917958389 / 99009900990100000000),
    (4356595842605328267 / 99009900990100000000),
    (161181527222838177 / 618811881188125000),
    (2251135469351021319 / 49504950495050000000),
    (4020632652236247333 / 99009900990100000000),
    (686025822583 / 10000000000000100000000),
    (7709685284033 / 10000000000000100000000),
    (323690066761 / 2000000000000020000000),
    (3085170948817 / 10000000000000100000000),
    (2705846651831 / 5000000000000050000000),
    (7535909366781 / 10000000000000100000000),
    (2103985433947 / 2000000000000020000000),
    (5133522152539 / 5000000000000050000000),
    (8092251669027 / 10000000000000100000000),
    (13807404410277 / 10000000000000100000000),
    (456933176139 / 344827586206900000000),
    (10570503742667 / 10000000000000100000000),
    (429900869917 / 1000000000000010000000),
    (107544134389 / 344827586206900000000),
    (13541469527 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-1199999999999921 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999997 / 100000000000000),
    (1800000000001 / 20000000000000),
    (-20000000000001 / 25000000000000),
    (210000000000001 / 100000000000000),
    (7850000000001 / 100000000000000),
    (-47100000000001 / 100000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-295604440718767329650426856156119771 / 500000000000005000000000000000000000)
  upper := (-5844690999999603133 / 9886000000000000000)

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
    upper.upper + lower.upper = (33511714285754471 / 988600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((5804955238095218911 / 9886000000000000000), (12448223428571467 / 19772000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5804955238095218911 / 9886000000000000000) : ℚ) : ℝ) (((12448223428571467 / 19772000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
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
    (163999999439705216866681647299999527 / 133870967743922000000000000)]
  mass := ![
    (22997210709794557269 / 3333333333333400000000),
    (233257422913525747539 / 3333333333333400000000),
    (107896687841399777463 / 3333333333333400000000),
    (8429428737605711781 / 833333333333350000000),
    (20230628970260374941 / 1666666666666700000000),
    (60691886910781124823 / 1666666666666700000000),
    (26974171960358277699 / 3333333333333400000000),
    (84294287376090451143 / 1666666666666700000000),
    (66592487027108456403 / 666666666666680000000),
    (73546765735632335289 / 833333333333350000000),
    (50576572425667604019 / 1666666666666700000000),
    (547912867944571265763 / 3333333333333400000000),
    (85980173123631593499 / 3333333333333400000000),
    (60691886910781124823 / 1666666666666700000000),
    (278171148341055155439 / 1666666666666700000000),
    (295030005816366579 / 2604166666666718750),
    (160496323164070085643 / 3333333333333400000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    (1 / 25000000000000),
    0,
    0,
    (133000000000003 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    (-74000000000001 / 50000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (70000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (622566356341419012830727053424175601 / 1000000000000020000000000000000000000)
  upper := (615469100000003843 / 988600000000000000)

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
    (6054545421220093264846959300572567903232700001323 / 3346774193598050000000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (699772268740577242617 / 10000000000000000000000),
    (323690063524199332389 / 10000000000000000000000),
    (25288286212817135343 / 2500000000000000000000),
    (60691886910781124823 / 5000000000000000000000),
    (60691886910781124823 / 1250000000000000000000),
    (60691886910781124823 / 2500000000000000000000),
    (111268459336415395509 / 5000000000000000000000),
    (69542787085272122193 / 625000000000000000000),
    (146672060034379384989 / 2500000000000000000000),
    (485535095286348998583 / 10000000000000000000000),
    (1643738603833713797289 / 10000000000000000000000),
    (128970259685397390249 / 5000000000000000000000),
    (182075660732343374469 / 5000000000000000000000),
    (1188549452002805361117 / 5000000000000000000000),
    (78738527526314716863 / 1250000000000000000000),
    (55284791531452079157 / 2000000000000000000000),
    (686025822583 / 10000000000000200000000),
    (7709685284033 / 10000000000000200000000),
    (323690066761 / 2000000000000040000000),
    (2023062917257 / 10000000000000200000000),
    (8850900263 / 41666666666667500000),
    (2629981792433 / 10000000000000200000000),
    (1146402319779 / 3333333333333400000000),
    (960954885697 / 2500000000000050000000),
    (1314990896217 / 3333333333333400000000),
    (695427877807 / 1250000000000025000000),
    (1989345201969 / 3333333333333400000000),
    (58264212017 / 80000000000001600000),
    (2697417223009 / 3333333333333400000000),
    (2174792636051 / 2500000000000050000000),
    (3405489244049 / 3333333333333400000000),
    (1247555465641 / 3333333333333400000000),
    (2200080922517 / 2500000000000050000000),
    (2174792636051 / 5000000000000100000000),
    (606918875177 / 1666666666666700000000),
    (960954885697 / 5000000000000100000000),
    (370894868163 / 3333333333333400000000),
    (2562437595037 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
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
  lower := (-14859356669984077949000893732456224727834841047949 / 25000000000000500000000000000000000000000000000000)
  upper := (-36724899999999993 / 61787500000000000)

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
    upper.upper + lower.upper = (5574140000000791 / 197720000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((289700801785714083 / 494300000000000000), (6213931214286132281 / 9886000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((289700801785714083 / 494300000000000000) : ℚ) : ℝ) (((6213931214286132281 / 9886000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (89 / 20),
    (4459999999999 / 1000000000000),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (97 / 20),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (248999998592500254838236428900004911 / 133870967743922000000000000)]
  mass := ![
    (22997210709794557269 / 3333333333333400000000),
    (224587153354828443993 / 3333333333333400000000),
    (45759756004169102049 / 1666666666666700000000),
    (116085275757913897479 / 1666666666666700000000),
    (12282881874804513357 / 416666666666675000000),
    (144504492644721725769 / 833333333333350000000),
    (222536918672930791017 / 3333333333333400000000),
    (741789728909535970059 / 3333333333333400000000),
    (26974171960358277699 / 3333333333333400000000),
    (278171148341055155439 / 1666666666666700000000),
    (295030005816366579 / 2604166666666718750),
    (22928046166286202711 / 666666666666680000000),
    (5732011541579884011 / 416666666666675000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (4248432126239 / 3333333333333400000000),
    (3405489244049 / 3333333333333400000000),
    (4071414120979 / 5000000000000100000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (5669642857143 / 6250000000000),
    (-68714285714287 / 50000000000000),
    (15857142857143 / 50000000000000),
    (-13 / 10),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (200000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (209329123368149394913566675823730531 / 333333333333340000000000000000000000)
  upper := (620828314285715931 / 988600000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (91 / 20),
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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (3852103938738089785936704938512729890560457923 / 2071023634652279373602683156250000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (4015053109292042763 / 49504950495050000000),
    (600909771393872523 / 6188118811881250000),
    (100151628565810437 / 99009900990100000000),
    (2553866528424700797 / 49504950495050000000),
    (6760234928180818359 / 49504950495050000000),
    (1101667914221934609 / 99009900990100000000),
    (688542446388832893 / 2475247524752500000),
    (801213028525493397 / 99009900990100000000),
    (11767816356463419417 / 49504950495050000000),
    (1407130381347507927 / 24752475247525000000),
    (3345064394092920081 / 99009900990100000000),
    (686025822583 / 10000000000000200000000),
    (1064863806367 / 1250000000000025000000),
    (1298132038573 / 3333333333333400000000),
    (2705846651831 / 5000000000000100000000),
    (2511969788927 / 3333333333333400000000),
    (2103985433947 / 2000000000000040000000),
    (1789146267449 / 1250000000000025000000),
    (4248432126239 / 3333333333333400000000),
    (3405489244049 / 3333333333333400000000),
    (4071414120979 / 5000000000000100000000),
    (10570503742667 / 10000000000000200000000),
    (4830346853 / 11235955056180000000),
    (3118779897281 / 10000000000000200000000),
    (152151343 / 56179775280900000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999993 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (5999999999999 / 100000000000000),
    (1800000000001 / 20000000000000),
    (-20000000000001 / 25000000000000),
    (94166666666667 / 50000000000000),
    (-97500000000001 / 50000000000000),
    (-27475000000001 / 50000000000000),
    (30250000000001 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (102366666666669 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-3029458476175069817267259538179002271339544583 / 5156765676567811468646864687500000000000000000)
  upper := (-5807753999999967259 / 9886000000000000000)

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
    upper.upper + lower.upper = (400529142857192051 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((579679714285712987 / 988600000000000000), (31061956785714324293 / 49430000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((579679714285712987 / 988600000000000000) : ℚ) : ℝ) (((31061956785714324293 / 49430000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (152 / 4943),
    (413 / 9886),
    (565 / 9886),
    (392 / 4943),
    (1087 / 9886),
    (756 / 4943),
    (1049 / 4943),
    (1406 / 4943),
    (1844 / 4943),
    (2315 / 4943)]
def ask : Fin 10 → ℚ := ![
    (154 / 4943),
    (417 / 9886),
    (571 / 9886),
    (395 / 4943),
    (548 / 4943),
    (1525 / 9886),
    (2111 / 9886),
    (1447 / 4943),
    (3769 / 9886),
    (2356 / 4943)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (4059405926864857767592477096662752332252970297 / 3313637815443646997764293050000000000)]
  mass := ![
    (683085466627561107 / 99009900990100000000),
    (2120793277428700677 / 24752475247525000000),
    (7802288777780081739 / 99009900990100000000),
    (364838075489242971 / 12376237623762500000),
    (4292212652813516607 / 24752475247525000000),
    (1101667914221934609 / 99009900990100000000),
    (688542446388832893 / 2475247524752500000),
    (801213028525493397 / 99009900990100000000),
    (8262509356665004617 / 49504950495050000000),
    (8763267499496037 / 77351485148515625),
    (4767217519724854029 / 99009900990100000000),
    (686025822583 / 10000000000000300000000),
    (56045463493 / 65789473684212500000),
    (3894396115719 / 10000000000000300000000),
    (2705846651831 / 5000000000000150000000),
    (198313404389 / 263157894736850000000),
    (2103985433947 / 2000000000000060000000),
    (1789146267449 / 1250000000000037500000),
    (12745296378717 / 10000000000000300000000),
    (10216467732147 / 10000000000000300000000),
    (4071414120979 / 5000000000000150000000),
    (546859194821 / 625000000000018750000),
    (1820756625531 / 5000000000000150000000),
    (2478252073639 / 10000000000000300000000),
    (3118779897281 / 10000000000000300000000),
    (13541469527 / 5000000000000150000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (15857142857143 / 50000000000000),
    (-130000000000001 / 100000000000000),
    (-7 / 10),
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (200000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (15544241834252721536071449092424764003498488111 / 24752475247525742574257425750000000000000000000)
  upper := (6208283142857148923 / 9886000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
    (49 / 10),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (3407031864880079265230160472631537500669 / 418346774199756250000000000000000000000)]
  mass := ![
    (68991632129383671807 / 10000000000000000000000),
    (405520364038496319063 / 5000000000000000000000),
    (60691886910781124823 / 625000000000000000000),
    (10115314485146854137 / 10000000000000000000000),
    (257940519370894780497 / 5000000000000000000000),
    (682783727746262654259 / 5000000000000000000000),
    (111268459336415395509 / 10000000000000000000000),
    (69542787085272122193 / 250000000000000000000),
    (80922515881074833097 / 10000000000000000000000),
    (1188549452002805361117 / 5000000000000000000000),
    (323690063524199332389 / 10000000000000000000000),
    (582642114343478798301 / 10000000000000000000000),
    (686025822583 / 10000000000000300000000),
    (56045463493 / 65789473684212500000),
    (3894396115719 / 10000000000000300000000),
    (2705846651831 / 5000000000000150000000),
    (198313404389 / 263157894736850000000),
    (2103985433947 / 2000000000000060000000),
    (1789146267449 / 1250000000000037500000),
    (12745296378717 / 10000000000000300000000),
    (10216467732147 / 10000000000000300000000),
    (4071414120979 / 5000000000000150000000),
    (546859194821 / 625000000000018750000),
    (1820756625531 / 5000000000000150000000),
    (2478252073639 / 10000000000000300000000),
    (3118779897281 / 10000000000000300000000),
    (13541469527 / 5000000000000150000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    (6000000000001 / 100000000000000),
    (8999999999999 / 100000000000000),
    (-79999999999999 / 100000000000000),
    (94166666666667 / 50000000000000),
    (-97500000000001 / 50000000000000),
    (-1099 / 2000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (25591666666667 / 25000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-1835851836560043566578597270527429512381864775947 / 3125000000000093750000000000000000000000000000000)
  upper := (-36298462499999947 / 61787500000000000)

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
    upper.upper + lower.upper = (400529142857157403 / 9886000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((289637694642856549 / 494300000000000000), (1553160839285820021 / 2471500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((289637694642856549 / 494300000000000000) : ℚ) : ℝ) (((1553160839285820021 / 2471500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row10.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row10
