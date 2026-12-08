import Examples.ArchivedRFQRanking.Row09
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 9. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row09

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 33) where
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
    (91 / 20),
    (93 / 20),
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
    (47 / 10),
    (3358718335161457034366658823 / 414937500000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (170708438319015599739 / 5000000000000000000000),
    (7029170989608289401 / 250000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (66275040759149585781 / 400000000000000000000),
    (2508158834184311407341 / 10000000000000000000000),
    (2158959661110403173 / 2000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
  hedge := ⟨(-399999999999939 / 400000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (3 / 100000000000000),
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
    (-3 / 50000000000000),
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (1333028391345667307896883994327611647 / 1250000000000025000000000000000000000)
  upper := (943997385621058609 / 885200000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 33) where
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
    (91 / 20),
    (47 / 10),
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
    (47 / 10),
    (1109999989170980150123423 / 33195000000000)]
  mass := ![
    (2488961644677049971 / 1666666666666700000000),
    (44372178286044879369 / 1666666666666700000000),
    (2343056996536096467 / 166666666666670000000),
    (20083345684599874479 / 3333333333333400000000),
    (17405566259977668993 / 666666666666680000000),
    (56902812773005199913 / 1666666666666700000000),
    (2343056996536096467 / 83333333333335000000),
    (103763952703727129253 / 1666666666666700000000),
    (96373732802929329 / 1170411985018750000),
    (103763952703727129253 / 1666666666666700000000),
    (96400059286032730833 / 666666666666680000000),
    (6292781647838849559 / 66666666666668000000),
    (799986603102900555639 / 3333333333333400000000),
    (5603779975662199683 / 37453183520600000000),
    (93220196219364695151 / 3333333333333400000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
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
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-226080358491731990469701 / 212500000000004250000000)
  upper := (-882910294117646197 / 829875000000000000)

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
    upper.upper + lower.upper = (33396078433539983 / 13278000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((10592570588234864417 / 9958500000000000000), (353999019607846567 / 331950000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10592570588234864417 / 9958500000000000000) : ℚ) : ℝ) (((353999019607846567 / 331950000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (9 / 2),
    (91 / 20),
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
    (47 / 10),
    (808610799661411 / 99585000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (2929139907539293701 / 99009900990100000000),
    (795380027112536283 / 24752475247525000000),
    (795380027112536283 / 12376237623762500000),
    (362892137370088491 / 4950495049505000000),
    (37026311606964603 / 682826903380000000),
    (16603558065973328571 / 99009900990100000000),
    (18989698147311927519 / 49504950495050000000),
    (4061409263442342603 / 99009900990100000000),
    (15112220515138189377 / 99009900990100000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (2992613636001 / 10000000000000100000000),
    (6040407698419 / 10000000000000100000000),
    (950790422533 / 1250000000000012500000),
    (1741888832183 / 2500000000000025000000),
    (3599208869603 / 2500000000000025000000),
    (25600223861969 / 10000000000000100000000),
    (22931077991311 / 10000000000000100000000),
    (1933304037343 / 2500000000000025000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-1), (11764705882353 / 25000000000000), Sum.elim ![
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (45322965305707797872539 / 42500000000000425000000)
  upper := (353999019607846567 / 331950000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (9 / 2),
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
    (47 / 10),
    (220333331237661439956390272165699271727 / 13278000000000265560000000000)]
  mass := ![
    (2574787908285453993 / 1666666666666700000000),
    (98614376887156221267 / 3333333333333400000000),
    (26777794246122054861 / 833333333333350000000),
    (26777794246122054861 / 416666666666675000000),
    (40836136225338633663 / 666666666666680000000),
    (65270873474924592057 / 833333333333350000000),
    (129704940879650578233 / 833333333333350000000),
    (649361510468484830379 / 1666666666666700000000),
    (565680903449224242273 / 3333333333333400000000),
    (2389918136467485063 / 133333333333336000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (2992613636001 / 10000000000000100000000),
    (6040407698419 / 10000000000000100000000),
    (950790422533 / 1250000000000012500000),
    (1741888832183 / 2500000000000025000000),
    (3599208869603 / 2500000000000025000000),
    (25600223861969 / 10000000000000100000000),
    (22931077991311 / 10000000000000100000000),
    (1933304037343 / 2500000000000025000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-15068676675153385915672744589105398189 / 14166666666667091666666666669500000000)
  upper := (-2000818888888887009 / 1881050000000000000)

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
    upper.upper + lower.upper = (3881666666682653 / 1410787500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((375153541666666447 / 352696875000000000), (141599607843137299 / 132780000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((375153541666666447 / 352696875000000000) : ℚ) : ℝ) (((141599607843137299 / 132780000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (1601209504762602904554455929 / 197198019801982170000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (1506633320588122089 / 24752475247525000000),
    (6447166950537240741 / 49504950495050000000),
    (810675796864529079 / 99009900990100000000),
    (37026311606964603 / 682826903380000000),
    (10141095345685085133 / 99009900990100000000),
    (516997017623099079 / 3960396039604000000),
    (20210937897273787323 / 99009900990100000000),
    (15239812727820683079 / 49504950495050000000),
    (152167465631 / 10000000000000000000000),
    (785424089663 / 2500000000000000000000),
    (3052278376439 / 10000000000000000000000),
    (3010259725803 / 5000000000000000000000),
    (3862826430569 / 5000000000000000000000),
    (3364448183491 / 5000000000000000000000),
    (109849088349 / 125000000000000000000),
    (5827679125429 / 5000000000000000000000),
    (1291098232481 / 625000000000000000000),
    (20047282203499 / 10000000000000000000000),
    (5504196536803 / 5000000000000000000000),
    (115206392411 / 2500000000000000000000),
    (560431234329 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-100000000000001 / 100000000000000), (11764705882353 / 25000000000000), Sum.elim ![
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
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (89748446149990553483415405038763749 / 84158415841585000000000000000000000)
  upper := (707998039215686749 / 663900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (206562498033368881258963 / 12448125000000)]
  mass := ![
    (15126064154839356939 / 10000000000000000000000),
    (4824213475857864759 / 78125000000000000000),
    (1270271614550383727469 / 10000000000000000000000),
    (30727518897424807953 / 400000000000000000000),
    (903750555806594351559 / 10000000000000000000000),
    (1104584012652459763017 / 10000000000000000000000),
    (665260825802091675453 / 2500000000000000000000),
    (7029170989608289401 / 200000000000000000000),
    (532208660641613340363 / 2500000000000000000000),
    (7169754409402455189 / 400000000000000000000),
    (152167465631 / 10000000000000000000000),
    (785424089663 / 2500000000000000000000),
    (3052278376439 / 10000000000000000000000),
    (3010259725803 / 5000000000000000000000),
    (3862826430569 / 5000000000000000000000),
    (3364448183491 / 5000000000000000000000),
    (109849088349 / 125000000000000000000),
    (5827679125429 / 5000000000000000000000),
    (1291098232481 / 625000000000000000000),
    (20047282203499 / 10000000000000000000000),
    (5504196536803 / 5000000000000000000000),
    (115206392411 / 2500000000000000000000),
    (560431234329 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-6647945591984742253427 / 6250000000000000000000)
  upper := (-375153541666666447 / 352696875000000000)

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
    upper.upper + lower.upper = (10351111111116143 / 3762100000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((375153541666666447 / 352696875000000000), (141599607843137299 / 132780000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((375153541666666447 / 352696875000000000) : ℚ) : ℝ) (((141599607843137299 / 132780000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 33) where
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
    (91 / 20),
    (93 / 20),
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
    (47 / 10),
    (3358718335161457034366658823 / 414937500000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (170708438319015599739 / 5000000000000000000000),
    (7029170989608289401 / 250000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (66275040759149585781 / 400000000000000000000),
    (2508158834184311407341 / 10000000000000000000000),
    (2158959661110403173 / 2000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
  hedge := ⟨(-399999999999939 / 400000000000000), (11764705882353 / 25000000000000), Sum.elim ![
    (3 / 100000000000000),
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
    (-3 / 50000000000000),
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (1333028391345667307896883994327611647 / 1250000000000025000000000000000000000)
  upper := (943997385621058609 / 885200000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 33) where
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
    (91 / 20),
    (47 / 10),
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
    (47 / 10),
    (1109999989170980150123423 / 33195000000000)]
  mass := ![
    (2488961644677049971 / 1666666666666700000000),
    (44372178286044879369 / 1666666666666700000000),
    (2343056996536096467 / 166666666666670000000),
    (20083345684599874479 / 3333333333333400000000),
    (17405566259977668993 / 666666666666680000000),
    (56902812773005199913 / 1666666666666700000000),
    (2343056996536096467 / 83333333333335000000),
    (103763952703727129253 / 1666666666666700000000),
    (96373732802929329 / 1170411985018750000),
    (103763952703727129253 / 1666666666666700000000),
    (96400059286032730833 / 666666666666680000000),
    (6292781647838849559 / 66666666666668000000),
    (799986603102900555639 / 3333333333333400000000),
    (5603779975662199683 / 37453183520600000000),
    (93220196219364695151 / 3333333333333400000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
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
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-226080358491731990469701 / 212500000000004250000000)
  upper := (-882910294117646197 / 829875000000000000)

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
    upper.upper + lower.upper = (33396078433539983 / 13278000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((500315833333333041 / 470262500000000000), (236383921568627969 / 221300000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((500315833333333041 / 470262500000000000) : ℚ) : ℝ) (((236383921568627969 / 221300000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (9 / 2),
    (91 / 20),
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
    (47 / 10),
    (808610799661411 / 99585000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (2929139907539293701 / 99009900990100000000),
    (795380027112536283 / 24752475247525000000),
    (795380027112536283 / 12376237623762500000),
    (362892137370088491 / 4950495049505000000),
    (37026311606964603 / 682826903380000000),
    (16603558065973328571 / 99009900990100000000),
    (18989698147311927519 / 49504950495050000000),
    (4061409263442342603 / 99009900990100000000),
    (15112220515138189377 / 99009900990100000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (2992613636001 / 10000000000000100000000),
    (6040407698419 / 10000000000000100000000),
    (950790422533 / 1250000000000012500000),
    (1741888832183 / 2500000000000025000000),
    (3599208869603 / 2500000000000025000000),
    (25600223861969 / 10000000000000100000000),
    (22931077991311 / 10000000000000100000000),
    (1933304037343 / 2500000000000025000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-1), (11764705882353 / 25000000000000), Sum.elim ![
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (45322965305707797872539 / 42500000000000425000000)
  upper := (353999019607846567 / 331950000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (89 / 20),
    (9 / 2),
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
    (47 / 10),
    (220333331237661439956390272165699271727 / 13278000000000265560000000000)]
  mass := ![
    (2574787908285453993 / 1666666666666700000000),
    (98614376887156221267 / 3333333333333400000000),
    (26777794246122054861 / 833333333333350000000),
    (26777794246122054861 / 416666666666675000000),
    (40836136225338633663 / 666666666666680000000),
    (65270873474924592057 / 833333333333350000000),
    (129704940879650578233 / 833333333333350000000),
    (649361510468484830379 / 1666666666666700000000),
    (565680903449224242273 / 3333333333333400000000),
    (2389918136467485063 / 133333333333336000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (2992613636001 / 10000000000000100000000),
    (6040407698419 / 10000000000000100000000),
    (950790422533 / 1250000000000012500000),
    (1741888832183 / 2500000000000025000000),
    (3599208869603 / 2500000000000025000000),
    (25600223861969 / 10000000000000100000000),
    (22931077991311 / 10000000000000100000000),
    (1933304037343 / 2500000000000025000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    (11764705882353 / 50000000000000),
    (11764705882353 / 50000000000000),
    0,
    0] ![
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-15068676675153385915672744589105398189 / 14166666666667091666666666669500000000)
  upper := (-2000818888888887009 / 1881050000000000000)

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
    upper.upper + lower.upper = (3881666666682653 / 1410787500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((375153541666666447 / 352696875000000000), (141599607843137299 / 132780000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((375153541666666447 / 352696875000000000) : ℚ) : ℝ) (((141599607843137299 / 132780000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (91 / 20),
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
    (24 / 5),
    (3200447029484944422970299377 / 394396039603964340000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (1506633320588122089 / 24752475247525000000),
    (6447166950537240741 / 49504950495050000000),
    (810675796864529079 / 99009900990100000000),
    (37026311606964603 / 682826903380000000),
    (16603558065973328571 / 49504950495050000000),
    (10069842551589692289 / 99009900990100000000),
    (15239812727820683079 / 49504950495050000000),
    (152167465631 / 10000000000000000000000),
    (785424089663 / 2500000000000000000000),
    (3052278376439 / 10000000000000000000000),
    (3010259725803 / 5000000000000000000000),
    (950790422533 / 1250000000000000000000),
    (1741888832183 / 2500000000000000000000),
    (14396835478411 / 10000000000000000000000),
    (26684133313251 / 10000000000000000000000),
    (20763259088747 / 10000000000000000000000),
    (6567067899427 / 10000000000000000000000),
    (4598147706711 / 10000000000000000000000),
    (49016152129 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(-100000000000001 / 100000000000000), (11764705882353 / 25000000000000), Sum.elim ![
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
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (1752899338874257953382618402704093 / 1643719059405957031250000000000000)
  upper := (707998039215686749 / 663900000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (91 / 20),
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
    (24 / 5),
    (210166664617711718341288495573333412359 / 6639000000000132780000000000)]
  mass := ![
    (5042021384946452313 / 3333333333333400000000),
    (1608071158619288253 / 26041666666667187500),
    (423423871516794575823 / 3333333333333400000000),
    (10242506299141602651 / 133333333333336000000),
    (194139008284376564409 / 666666666666680000000),
    (146441062283489362521 / 833333333333350000000),
    (8368060701886058811 / 1666666666666700000000),
    (843500518752894728121 / 3333333333333400000000),
    (26275710604009557999 / 3333333333333400000000),
    (152167465631 / 10000000000000000000000),
    (785424089663 / 2500000000000000000000),
    (3052278376439 / 10000000000000000000000),
    (3010259725803 / 5000000000000000000000),
    (950790422533 / 1250000000000000000000),
    (1741888832183 / 2500000000000000000000),
    (14396835478411 / 10000000000000000000000),
    (26684133313251 / 10000000000000000000000),
    (20763259088747 / 10000000000000000000000),
    (6567067899427 / 10000000000000000000000),
    (4598147706711 / 10000000000000000000000),
    (49016152129 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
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
  lower := (-29437546678728557765242423724371131 / 27669270833333886718750000000000000)
  upper := (-6003789999999994367 / 5643150000000000000)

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
    upper.upper + lower.upper = (28386666666685999 / 11286300000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((14126564705881797869 / 13278000000000000000), (709151764705884161 / 663900000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((14126564705881797869 / 13278000000000000000) : ℚ) : ℝ) (((709151764705884161 / 663900000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 33) where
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
    (23 / 5),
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
    (47 / 10),
    (268730661812584613413232699201 / 33195000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (38560023714399759 / 3200000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (80333382738366164583 / 2000000000000000000000),
    (7029170989608289401 / 250000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (381583568007264281769 / 10000000000000000000000),
    (1807501111613088703119 / 10000000000000000000000),
    (1164834049706359386453 / 10000000000000000000000),
    (100416728422932705729 / 5000000000000000000000),
    (747728064019419285033 / 2500000000000000000000),
    (381583568007264281769 / 5000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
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
  lower := (7280921657859142661657653113768357019 / 6833333333333470000000000000000000000)
  upper := (21221578048780501157 / 19917000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 33) where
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
    (23 / 5),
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
    (47 / 10),
    (1609411473071963327896327564785033338033 / 165974999999996680500000000000000000000)]
  mass := ![
    (7724363724856361979 / 4999999999999900000000),
    (225551420765385769791 / 9999999999999800000000),
    (22593763895162358789 / 1249999999999975000000),
    (38560023714399759 / 3199999999999936000),
    (22593763895162358789 / 1249999999999975000000),
    (80333382738366164583 / 2499999999999950000000),
    (80333382738366164583 / 2499999999999950000000),
    (743083790329862022393 / 9999999999999800000000),
    (441833605060963905207 / 9999999999999800000000),
    (139579252507907460963 / 1999999999999960000000),
    (815885918436440734047 / 4999999999999900000000),
    (1164834049706359386453 / 9999999999999800000000),
    (100416728422932705729 / 4999999999999900000000),
    (106818294859917040719 / 357142857142850000000),
    (381583568007264281769 / 4999999999999900000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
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
  lower := (-35785371797353498404896856393928874509 / 34166666666666666666666666653000000000)
  upper := (-927137886178860227 / 885200000000000000)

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
    upper.upper + lower.upper = (721951219512292099 / 39834000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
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
    (16219441292650627 / 1991700000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (132859056067309426041 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (351458549480314470051 / 10000000000000000000000),
    (125520910528690882161 / 1250000000000000000000),
    (384930792287992038627 / 1250000000000000000000),
    (814798070545319213067 / 5000000000000000000000),
    (3011497685404322844807 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4401077972829228665289243 / 4100000000000000000000000)
  upper := (534489451219512197 / 497925000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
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
    (113559999971957573366676233 / 9958500000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (132859056067309426041 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (145604256213257423307 / 5000000000000000000000),
    (1024250629914193598433 / 10000000000000000000000),
    (1623403776171062075949 / 5000000000000000000000),
    (1395290441436995446101 / 10000000000000000000000),
    (3078442171019677981959 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-4267758029726351309650011 / 4100000000000000000000000)
  upper := (-4146387154471369711 / 3983400000000000000)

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
    upper.upper + lower.upper = (2878410117438397 / 88520000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (91 / 20),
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
    (36025498881130593825011172861 / 4426000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (80333382738366164583 / 5000000000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (2962293488477064819 / 25000000000000000000),
    (25731786658382130843 / 625000000000000000000),
    (184766780298232178541 / 500000000000000000000),
    (1013706873429831164331 / 10000000000000000000000),
    (1505748842702211422403 / 5000000000000000000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (220053898641306515431181160196967951929 / 204999999999997950000000000000000000000)
  upper := (534489451219512197 / 497925000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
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
    (1258458277709301804824736211119625924863 / 110650000000000000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (80333382738366164583 / 5000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (42576692851333067229 / 400000000000000000000),
    (492041969272480258071 / 10000000000000000000000),
    (1623403776171062075949 / 5000000000000000000000),
    (1395290441436995446101 / 10000000000000000000000),
    (1539221085509888990979 / 5000000000000000000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-13336743842885184019324300727084110723 / 12812499999999871875000000000000000000)
  upper := (-4146387154471369711 / 3983400000000000000)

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
    upper.upper + lower.upper = (2878410117438397 / 88520000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 33) where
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
    (23 / 5),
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
    (47 / 10),
    (268730661812584613413232699201 / 33195000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (38560023714399759 / 3200000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (80333382738366164583 / 2000000000000000000000),
    (7029170989608289401 / 250000000000000000000),
    (743083790329862022393 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (381583568007264281769 / 10000000000000000000000),
    (1807501111613088703119 / 10000000000000000000000),
    (1164834049706359386453 / 10000000000000000000000),
    (100416728422932705729 / 5000000000000000000000),
    (747728064019419285033 / 2500000000000000000000),
    (381583568007264281769 / 5000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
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
  lower := (7280921657859142661657653113768357019 / 6833333333333470000000000000000000000)
  upper := (21221578048780501157 / 19917000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 33) where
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
    (23 / 5),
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
    (47 / 10),
    (1609411473071963327896327564785033338033 / 165974999999996680500000000000000000000)]
  mass := ![
    (7724363724856361979 / 4999999999999900000000),
    (225551420765385769791 / 9999999999999800000000),
    (22593763895162358789 / 1249999999999975000000),
    (38560023714399759 / 3199999999999936000),
    (22593763895162358789 / 1249999999999975000000),
    (80333382738366164583 / 2499999999999950000000),
    (80333382738366164583 / 2499999999999950000000),
    (743083790329862022393 / 9999999999999800000000),
    (441833605060963905207 / 9999999999999800000000),
    (139579252507907460963 / 1999999999999960000000),
    (815885918436440734047 / 4999999999999900000000),
    (1164834049706359386453 / 9999999999999800000000),
    (100416728422932705729 / 4999999999999900000000),
    (106818294859917040719 / 357142857142850000000),
    (381583568007264281769 / 4999999999999900000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 33) where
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
  lower := (-35785371797353498404896856393928874509 / 34166666666666666666666666653000000000)
  upper := (-927137886178860227 / 885200000000000000)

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
    upper.upper + lower.upper = (721951219512292099 / 39834000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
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
    (16219441292650627 / 1991700000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (132859056067309426041 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (582417024853129693227 / 10000000000000000000000),
    (351458549480314470051 / 10000000000000000000000),
    (125520910528690882161 / 1250000000000000000000),
    (384930792287992038627 / 1250000000000000000000),
    (814798070545319213067 / 5000000000000000000000),
    (3011497685404322844807 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (4401077972829228665289243 / 4100000000000000000000000)
  upper := (534489451219512197 / 497925000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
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
    (113559999971957573366676233 / 9958500000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (132859056067309426041 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (145604256213257423307 / 5000000000000000000000),
    (1024250629914193598433 / 10000000000000000000000),
    (1623403776171062075949 / 5000000000000000000000),
    (1395290441436995446101 / 10000000000000000000000),
    (3078442171019677981959 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-4267758029726351309650011 / 4100000000000000000000000)
  upper := (-4146387154471369711 / 3983400000000000000)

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
    upper.upper + lower.upper = (2878410117438397 / 88520000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (91 / 20),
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
    (36025498881130593825011172861 / 4426000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (80333382738366164583 / 5000000000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (2962293488477064819 / 25000000000000000000),
    (25731786658382130843 / 625000000000000000000),
    (184766780298232178541 / 500000000000000000000),
    (1013706873429831164331 / 10000000000000000000000),
    (1505748842702211422403 / 5000000000000000000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(11 / 10), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    1,
    (-1),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (220053898641306515431181160196967951929 / 204999999999997950000000000000000000000)
  upper := (534489451219512197 / 497925000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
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
    (1258458277709301804824736211119625924863 / 110650000000000000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (80333382738366164583 / 5000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (42576692851333067229 / 400000000000000000000),
    (492041969272480258071 / 10000000000000000000000),
    (1623403776171062075949 / 5000000000000000000000),
    (1395290441436995446101 / 10000000000000000000000),
    (1539221085509888990979 / 5000000000000000000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-219999999999991 / 200000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (33333333333333 / 50000000000000),
    (-58333333333333 / 25000000000000),
    (33333333333333 / 20000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-13336743842885184019324300727084110723 / 12812499999999871875000000000000000000)
  upper := (-4146387154471369711 / 3983400000000000000)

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
    upper.upper + lower.upper = (2878410117438397 / 88520000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((4146387154471369711 / 3983400000000000000), (534489451219512197 / 497925000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4146387154471369711 / 3983400000000000000) : ℚ) : ℝ) (((534489451219512197 / 497925000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 31) where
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
    (91 / 20),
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
    (47 / 10),
    (35833333245206315131161442911965737547 / 33195000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (150625092634449058593 / 5000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (348948131269818652407 / 10000000000000000000000),
    (1418386288974236968419 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (66275040759149585781 / 400000000000000000000),
    (2518953632489763423207 / 10000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 31) where
  hedge := ⟨(240000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    0,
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
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (215167946694056281360296565710604007 / 2083333333333375000000000000000000000)
  upper := (4114080000000014317 / 39834000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 32) where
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
    (457 / 100),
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
    (47 / 10),
    (3146513619089326997716928911443588891653 / 331950000000000000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (150625092634449058593 / 5000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (80333382738366164583 / 2500000000000000000000),
    (18409733544202662717 / 2500000000000000000000),
    (1372361955113680311627 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (1164834049706359386453 / 10000000000000000000000),
    (35094809777751898713 / 200000000000000000000),
    (1100086180025238089739 / 5000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(-457 / 100), 1, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    1,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-62351990234219571691761026702015029 / 1041666666666687500000000000000000000)
  upper := (-2980474999999993 / 49792500000000000)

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
    upper.upper + lower.upper = (1729700000000019917 / 39834000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((211950857142796909 / 3983400000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((211950857142796909 / 3983400000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (161322634069503765196047809 / 15775841584158573600000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (2929139907539293701 / 49504950495050000000),
    (451225207688737977 / 49504950495050000000),
    (5017012478710072731 / 99009900990100000000),
    (795380027112536283 / 4950495049505000000),
    (5209739177586766119 / 19801980198020000000),
    (2883252598283315313 / 49504950495050000000),
    (18483886161320542479 / 99009900990100000000),
    (10436255902620608247 / 49504950495050000000),
    (18957188823 / 1250000000000000000000),
    (3181982807323 / 10000000000000000000000),
    (2992613636001 / 10000000000000000000000),
    (6040407698419 / 10000000000000000000000),
    (1109010104463 / 1000000000000000000000),
    (17880613142777 / 10000000000000000000000),
    (9610952568749 / 5000000000000000000000),
    (12756637448941 / 10000000000000000000000),
    (8276379633421 / 5000000000000000000000),
    (7733216149371 / 10000000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(3 / 25), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (13061880037628498802939600176955387 / 123762376237625000000000000000000000)
  upper := (875850000000001 / 8298750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (195915574590290828699996713 / 19917000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (295843130661468663801 / 5000000000000000000000),
    (45573745976562535677 / 5000000000000000000000),
    (506718260349717345831 / 10000000000000000000000),
    (1707084383190255997389 / 10000000000000000000000),
    (2289501408043285690617 / 10000000000000000000000),
    (522166987799430069789 / 5000000000000000000000),
    (48559594751304047631 / 312500000000000000000),
    (2200172360050376179479 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (3181982807323 / 10000000000000000000000),
    (2992613636001 / 10000000000000000000000),
    (6040407698419 / 10000000000000000000000),
    (1109010104463 / 1000000000000000000000),
    (17880613142777 / 10000000000000000000000),
    (9610952568749 / 5000000000000000000000),
    (12756637448941 / 10000000000000000000000),
    (8276379633421 / 5000000000000000000000),
    (7733216149371 / 10000000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(-4569999999999997 / 1000000000000000), 1, Sum.elim ![
    0,
    0,
    (25714285714287 / 50000000000000),
    (-4457142857143 / 2000000000000),
    (171428571428579 / 100000000000000),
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
    (49999999999999 / 50000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-2932645489257474210267 / 50000000000000000000000)
  upper := (-129798888888882541 / 2213000000000000000)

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
    upper.upper + lower.upper = (311283333333353177 / 6639000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((23550095238088573 / 442600000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((23550095238088573 / 442600000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (102080997772335830100005399 / 9958500000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (10041672842283270573 / 5000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (241000148215098493749 / 10000000000000000000000),
    (80333382738366164583 / 500000000000000000000),
    (2831751741527182301553 / 10000000000000000000000),
    (180750111161398870311 / 10000000000000000000000),
    (2067705959139240201837 / 10000000000000000000000),
    (1054061846164681432947 / 5000000000000000000000),
    (152167465631 / 10000000000000000000000),
    (2619724464703 / 10000000000000000000000),
    (130492973487 / 1250000000000000000000),
    (1255209117839 / 5000000000000000000000),
    (6110016562263 / 10000000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (9610952568749 / 5000000000000000000000),
    (6378318724471 / 5000000000000000000000),
    (15737341147527 / 10000000000000000000000),
    (4962241811163 / 5000000000000000000000),
    (115206392411 / 2500000000000000000000),
    (560431234329 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(3 / 25), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (26384997673712175075093 / 250000000000000000000000)
  upper := (875850000000001 / 8298750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (196214329624149728699996713 / 19917000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (10041672842283270573 / 5000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (241000148215098493749 / 10000000000000000000000),
    (1707084383190255997389 / 10000000000000000000000),
    (99613394595566044083 / 400000000000000000000),
    (642667061907029316663 / 10000000000000000000000),
    (1754740488887694935649 / 10000000000000000000000),
    (2200172360050376179479 / 10000000000000000000000),
    (152167465631 / 10000000000000000000000),
    (2619724464703 / 10000000000000000000000),
    (130492973487 / 1250000000000000000000),
    (1255209117839 / 5000000000000000000000),
    (6110016562263 / 10000000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (9610952568749 / 5000000000000000000000),
    (6378318724471 / 5000000000000000000000),
    (15737341147527 / 10000000000000000000000),
    (4962241811163 / 5000000000000000000000),
    (115206392411 / 2500000000000000000000),
    (560431234329 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-4569999999999997 / 1000000000000000), 1, Sum.elim ![
    0,
    0,
    (25714285714287 / 50000000000000),
    (-4457142857143 / 2000000000000),
    (171428571428579 / 100000000000000),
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
    (49999999999999 / 50000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-14663227443990278544489 / 250000000000000000000000)
  upper := (-129798888888882541 / 2213000000000000000)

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
    upper.upper + lower.upper = (311283333333353177 / 6639000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((211950857142796909 / 3983400000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((211950857142796909 / 3983400000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 31) where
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
    (91 / 20),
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
    (47 / 10),
    (35833333245206315131161442911965737547 / 33195000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (150625092634449058593 / 5000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (348948131269818652407 / 10000000000000000000000),
    (1418386288974236968419 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (66275040759149585781 / 400000000000000000000),
    (2518953632489763423207 / 10000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 31) where
  hedge := ⟨(240000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    0,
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
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (215167946694056281360296565710604007 / 2083333333333375000000000000000000000)
  upper := (4114080000000014317 / 39834000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 32) where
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
    (457 / 100),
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
    (47 / 10),
    (3146513619089326997716928911443588891653 / 331950000000000000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (150625092634449058593 / 5000000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (80333382738366164583 / 2500000000000000000000),
    (18409733544202662717 / 2500000000000000000000),
    (1372361955113680311627 / 10000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (1164834049706359386453 / 10000000000000000000000),
    (35094809777751898713 / 200000000000000000000),
    (1100086180025238089739 / 5000000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(-457 / 100), 1, Sum.elim ![
    0,
    0,
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    1,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-62351990234219571691761026702015029 / 1041666666666687500000000000000000000)
  upper := (-2980474999999993 / 49792500000000000)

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
    upper.upper + lower.upper = (1729700000000019917 / 39834000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((10597542857142775649 / 199170000000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10597542857142775649 / 199170000000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (61866288433043749317252797 / 6162438118811942812500000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (1315436198686231941 / 49504950495050000000),
    (596535020334649737 / 99009900990100000000),
    (3082097605061201859 / 49504950495050000000),
    (2386140081337608849 / 99009900990100000000),
    (795380027112536283 / 4950495049505000000),
    (5209739177586766119 / 19801980198020000000),
    (26653101856456107483 / 99009900990100000000),
    (18469801306671292017 / 99009900990100000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(3 / 25), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (26123760075404385577261380048582567 / 247524752475250000000000000000000000)
  upper := (875850000000001 / 8298750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (2097330473099462402483743 / 212497866165929062500000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (1315436198686231941 / 49504950495050000000),
    (596535020334649737 / 99009900990100000000),
    (3082097605061201859 / 49504950495050000000),
    (2386140081337608849 / 99009900990100000000),
    (16901825576141148489 / 99009900990100000000),
    (986271233619465783 / 3960396039604000000),
    (17143990387969005297 / 99009900990100000000),
    (525163866115688019 / 24752475247525000000),
    (13137973662126202659 / 49504950495050000000),
    (18957188823 / 1250000000000000000000),
    (2699787407 / 10000000000000000000),
    (482195400323 / 5000000000000000000000),
    (1245264994433 / 5000000000000000000000),
    (245196192363 / 400000000000000000000),
    (5485385781877 / 5000000000000000000000),
    (17930333759809 / 10000000000000000000000),
    (25600223861969 / 10000000000000000000000),
    (22931077991311 / 10000000000000000000000),
    (1933304037343 / 2500000000000000000000),
    (1198553078807 / 5000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(-97928571428571 / 12500000000000), (171428571428571 / 100000000000000), Sum.elim ![
    (1 / 25000000000000),
    (-7 / 100000000000000),
    (51428571428577 / 100000000000000),
    (-222857142857147 / 100000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-13170428205286319435161380048582567 / 247524752475250000000000000000000000)
  upper := (-23550095238088573 / 442600000000000000)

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
    upper.upper + lower.upper = (69485714285734441 / 1327800000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((529877142856366087 / 9958500000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((529877142856366087 / 9958500000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (2250914750671235473741408595947211110839 / 221300000000000000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (60250037053799623437 / 10000000000000000000000),
    (100416728422932705729 / 10000000000000000000000),
    (150625092634449058593 / 5000000000000000000000),
    (421750259376397364061 / 10000000000000000000000),
    (80333382738366164583 / 500000000000000000000),
    (2831751741527182301553 / 10000000000000000000000),
    (464753723323562720289 / 2000000000000000000000),
    (2032811146012188336597 / 10000000000000000000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(3 / 25), 0, Sum.elim ![
    0,
    0,
    (119999999999999 / 100000000000000),
    (-119999999999999 / 100000000000000),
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
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (175899984471126729751968215098493749 / 1666666666666650000000000000000000000)
  upper := (875850000000001 / 8298750000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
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
    (21803165735994506522221857 / 2213000000000000000000000)]
  mass := ![
    (75423080141728787 / 50505050505050000000),
    (1547473540835365447 / 50505050505050000000),
    (608586232866662863 / 101010101010100000000),
    (1014310388110431371 / 101010101010100000000),
    (1521465582166152107 / 50505050505050000000),
    (4260103630064619839 / 101010101010100000000),
    (17243276597881373711 / 101010101010100000000),
    (1006195905005717617 / 4040404040404000000),
    (17490333628129995303 / 101010101010100000000),
    (1071546474295646261 / 50505050505050000000),
    (26806774542925181183 / 101010101010100000000),
    (152167465631 / 9999999999999900000000),
    (332437619791 / 1249999999999987500000),
    (482195400323 / 4999999999999950000000),
    (145068004733 / 909090909090900000000),
    (129911323207 / 666666666666660000000),
    (339727009639 / 666666666666660000000),
    (10921050946723 / 9999999999999900000000),
    (2258693935937 / 1249999999999987500000),
    (207925972261 / 78124999999999218750),
    (19947840969431 / 9999999999999900000000),
    (250190751673 / 227272727272725000000),
    (76804261607 / 1666666666666650000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-97928571428571 / 12500000000000), (171428571428571 / 100000000000000), Sum.elim ![
    0,
    (3 / 50000000000000),
    (51428571428577 / 100000000000000),
    (-222857142857147 / 100000000000000),
    (171428571428573 / 100000000000000),
    0,
    (171428571428571 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    (-3 / 50000000000000),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-886808832123295100617 / 16666666666666500000000)
  upper := (-42390171428559229 / 796680000000000000)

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
    upper.upper + lower.upper = (41691428571440867 / 796680000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((529877142856366087 / 9958500000000000000), (875850000000001 / 8298750000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((529877142856366087 / 9958500000000000000) : ℚ) : ℝ) (((875850000000001 / 8298750000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 32) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (21 / 5),
    (427 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (231 / 50),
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
    (47 / 10),
    (78121959600092562410211890951685634178018593331 / 3353030303030269500000000000000000000)]
  mass := ![
    (78023876008650121 / 50505050505050000000),
    (2278297179448341109 / 101010101010100000000),
    (228219837324872311 / 12626262626262500000),
    (389495189034341 / 32323232323232000),
    (228219837324872311 / 12626262626262500000),
    (527441401817505121 / 20202020202020000000),
    (6846595119747179431 / 101010101010100000000),
    (228219837324872311 / 10101010101010000000),
    (3888189821090828673 / 25252525252525000000),
    (13524138508192957 / 20202020202020000000),
    (2921213917758567601 / 20202020202020000000),
    (190690352964813623 / 2020202020202000000),
    (30316610489085407229 / 101010101010100000000),
    (593174350024822097 / 5050505050505000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(610800000000043 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 100),
    (8 / 5),
    0,
    (8066666666667 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (-9 / 50),
    (-160000000000001 / 100000000000000),
    0,
    (-121 / 250),
    (49333333333333 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (324842463134324480682720257360231331916768665061 / 505050505050510101010101010000000000000000000000)
  upper := (12810376933334174671 / 19917000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 32) where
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
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (23 / 5),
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
    (47 / 10),
    (799853393528973426290094348189144444653 / 82987500000000000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (38560023714399759 / 3200000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (80333382738366164583 / 2000000000000000000000),
    (381583568007264281769 / 10000000000000000000000),
    (421750259376397364061 / 10000000000000000000000),
    (384930792287992038627 / 2500000000000000000000),
    (1338889712311102743 / 2000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (2667140033148299401803 / 10000000000000000000000),
    (188586202290037958241 / 1250000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(-4957999999999999 / 5000000000000000), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    (13708333333333 / 12500000000000),
    (133333333333333 / 50000000000000),
    (13 / 10),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-37333333333333 / 10000000000000),
    0,
    (-13 / 10),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-7586545959659908447880247087245531315039428347643 / 12500000000000250000000000000000000000000000000000)
  upper := (-20146831444444432561 / 33195000000000000000)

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
    upper.upper + lower.upper = (451423791667196959 / 12448125000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((19589887 / 33195000), (6465351714285725527 / 9958500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((19589887 / 33195000) : ℚ) : ℝ) (((6465351714285725527 / 9958500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 22) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (363888885388186823934249141107457787069192352029 / 10059090909090808500000000000000000000)]
  mass := ![
    (78023876008650121 / 50505050505050000000),
    (2988314451125946099 / 101010101010100000000),
    (1724327659788036361 / 25252525252525000000),
    (14490148401563161 / 5050505050505000000),
    (469480808211252477 / 10101010101010000000),
    (1666367066181783717 / 6313131313131250000),
    (28292014754086920337 / 50505050505050000000),
    (14490148401563161 / 789141414141406250),
    (391234006844225549 / 101010101010100000000),
    (491940538233119821 / 101010101010100000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (102507772041 / 344827586206900000000),
    (4026613300491 / 10000000000000100000000),
    (4206583017169 / 10000000000000100000000),
    (886748005517 / 1000000000000010000000),
    (17930333759809 / 10000000000000100000000),
    (25600223861969 / 10000000000000100000000),
    (1433192374457 / 625000000000006250000),
    (7733216149371 / 10000000000000100000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 22) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (5357142857143 / 25000000000000),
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
  lower := (327858462410982517316054036529895090196782283033 / 505050505050505050505050505000000000000000000000)
  upper := (646465742857144459 / 995850000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (9 / 2),
    (4619999999999 / 1000000000000),
    0,
    (39 / 10),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (22906388493050697199219779040311433347319 / 1991699999999960166000000000000000000000)]
  mass := ![
    (7724363724856361979 / 4999999999999900000000),
    (295843130661468663801 / 9999999999999800000000),
    (170708438319015599739 / 2499999999999950000000),
    (1434524691754752939 / 285714285714280000000),
    (81839633664703655169 / 1999999999999960000000),
    (198143723048862749697 / 714285714285700000000),
    (171246385078436132091 / 357142857142850000000),
    (170792118925978793661 / 4999999999999900000000),
    (635972613345373802949 / 9999999999999800000000),
    (18957188823 / 1250000000000012500000),
    (3181982807323 / 10000000000000100000000),
    (102507772041 / 344827586206900000000),
    (4026613300491 / 10000000000000100000000),
    (4206583017169 / 10000000000000100000000),
    (886748005517 / 1000000000000010000000),
    (17930333759809 / 10000000000000100000000),
    (25600223861969 / 10000000000000100000000),
    (1433192374457 / 625000000000006250000),
    (7733216149371 / 10000000000000100000000),
    (1198553078807 / 5000000000000050000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(-2479 / 2500), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    0,
    (-107 / 800),
    (117 / 800),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (11 / 80),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-59014759784969416079800492002561887667985070688363 / 99999999999998999999999999980000000000000000000000)
  upper := (-39179899 / 66390000)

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
    upper.upper + lower.upper = (58767257857144459 / 995850000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((23507864399998355209 / 39834000000000000000), (161633792857143149 / 248962500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((23507864399998355209 / 39834000000000000000) : ℚ) : ℝ) (((161633792857143149 / 248962500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (93 / 20),
    (47 / 10),
    (97 / 20),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (363888885388388005773555052210184808319192352029 / 10059090909090808500000000000000000000)]
  mass := ![
    (75423080141728787 / 50505050505050000000),
    (1547473540835365447 / 50505050505050000000),
    (101431038810942127 / 50505050505050000000),
    (3144362203143246341 / 50505050505050000000),
    (594096084464089601 / 101010101010100000000),
    (469480808211252477 / 10101010101010000000),
    (1666367066181783717 / 6313131313131250000),
    (28292014754086920337 / 50505050505050000000),
    (14490148401563161 / 789141414141406250),
    (391234006844225549 / 101010101010100000000),
    (491940538233119821 / 101010101010100000000),
    (152167465631 / 10000000000000100000000),
    (40933194761 / 156250000000001562500),
    (1083720281521 / 10000000000000100000000),
    (2450753495241 / 10000000000000100000000),
    (4026613300491 / 10000000000000100000000),
    (262911438573 / 625000000000006250000),
    (8797871191327 / 10000000000000100000000),
    (2258693935937 / 1250000000000012500000),
    (13307262224703 / 5000000000000050000000),
    (9973920484719 / 5000000000000050000000),
    (2752098268401 / 2500000000000025000000),
    (92165113929 / 2000000000000020000000),
    (560431234329 / 10000000000000100000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (5357142857143 / 25000000000000),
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
  lower := (327858462412542781191233596683619974776782283033 / 505050505050505050505050505000000000000000000000)
  upper := (646465742857144459 / 995850000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (91 / 20),
    (23 / 5),
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (43 / 10),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (10847324371541331875244316246955700006043 / 995850000000000000000000000000000000000)]
  mass := ![
    (7466884934031149913 / 5000000000000000000000),
    (153199880542701179253 / 5000000000000000000000),
    (10041672842283270573 / 5000000000000000000000),
    (311291858111181387759 / 5000000000000000000000),
    (80333382738366164583 / 10000000000000000000000),
    (81839633664703655169 / 2000000000000000000000),
    (1387006061342039247879 / 5000000000000000000000),
    (1198724695549052924637 / 2500000000000000000000),
    (428779430365905653463 / 10000000000000000000000),
    (548777420831525736807 / 10000000000000000000000),
    (152167465631 / 10000000000000100000000),
    (40933194761 / 156250000000001562500),
    (1083720281521 / 10000000000000100000000),
    (2450753495241 / 10000000000000100000000),
    (4026613300491 / 10000000000000100000000),
    (262911438573 / 625000000000006250000),
    (8797871191327 / 10000000000000100000000),
    (2258693935937 / 1250000000000012500000),
    (13307262224703 / 5000000000000050000000),
    (9973920484719 / 5000000000000050000000),
    (2752098268401 / 2500000000000025000000),
    (92165113929 / 2000000000000020000000),
    (560431234329 / 10000000000000100000000),
    (10 / 100000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-2479 / 2500), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    0,
    (-107 / 800),
    (117 / 800),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (11 / 80),
    0,
    0,
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-29507379892639479225867327483648996913773353230911 / 50000000000000500000000000000000000000000000000000)
  upper := (-39179899 / 66390000)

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
    upper.upper + lower.upper = (58767257857144459 / 995850000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((146924152499999873 / 248962500000000000), (64653517142857331 / 99585000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((146924152499999873 / 248962500000000000) : ℚ) : ℝ) (((64653517142857331 / 99585000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 32) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (104 / 25),
    (21 / 5),
    (427 / 100),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (231 / 50),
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
    (47 / 10),
    (78121959600092562410211890951685634178018593331 / 3353030303030269500000000000000000000)]
  mass := ![
    (78023876008650121 / 50505050505050000000),
    (2278297179448341109 / 101010101010100000000),
    (228219837324872311 / 12626262626262500000),
    (389495189034341 / 32323232323232000),
    (228219837324872311 / 12626262626262500000),
    (527441401817505121 / 20202020202020000000),
    (6846595119747179431 / 101010101010100000000),
    (228219837324872311 / 10101010101010000000),
    (3888189821090828673 / 25252525252525000000),
    (13524138508192957 / 20202020202020000000),
    (2921213917758567601 / 20202020202020000000),
    (190690352964813623 / 2020202020202000000),
    (30316610489085407229 / 101010101010100000000),
    (593174350024822097 / 5050505050505000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(610800000000043 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 100),
    (8 / 5),
    0,
    (8066666666667 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (-9 / 50),
    (-160000000000001 / 100000000000000),
    0,
    (-121 / 250),
    (49333333333333 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (324842463134324480682720257360231331916768665061 / 505050505050510101010101010000000000000000000000)
  upper := (12810376933334174671 / 19917000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 32) where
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
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (23 / 5),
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
    (47 / 10),
    (799853393528973426290094348189144444653 / 82987500000000000000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (225551420765385769791 / 10000000000000000000000),
    (22593763895162358789 / 1250000000000000000000),
    (38560023714399759 / 3200000000000000000),
    (7029170989608289401 / 500000000000000000000),
    (80333382738366164583 / 2000000000000000000000),
    (381583568007264281769 / 10000000000000000000000),
    (421750259376397364061 / 10000000000000000000000),
    (384930792287992038627 / 2500000000000000000000),
    (1338889712311102743 / 2000000000000000000000),
    (289200177858098192499 / 2000000000000000000000),
    (18878344943516548677 / 200000000000000000000),
    (2667140033148299401803 / 10000000000000000000000),
    (188586202290037958241 / 1250000000000000000000),
    (30323783963 / 2000000000000040000000),
    (67646153947 / 250000000000005000000),
    (119796330067 / 1250000000000025000000),
    (724502562119 / 5000000000000100000000),
    (2122826222881 / 10000000000000200000000),
    (115920409939 / 400000000000008000000),
    (88873438149 / 208333333333337500000),
    (5305386013249 / 10000000000000200000000),
    (6942829235383 / 10000000000000200000000),
    (9108826370521 / 10000000000000200000000),
    (343505198713 / 312500000000006250000),
    (2239699149887 / 1666666666666700000000),
    (3886026906179 / 2500000000000050000000),
    (95760699841 / 156250000000003125000),
    (623792431673 / 500000000000010000000),
    (1189089726283 / 3333333333333400000000),
    (388816910177 / 2000000000000040000000),
    (5 / 50000000000001)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 32) where
  hedge := ⟨(-4957999999999999 / 5000000000000000), (9 / 100), Sum.elim ![
    0,
    0,
    0,
    (13708333333333 / 12500000000000),
    (133333333333333 / 50000000000000),
    (13 / 10),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-37333333333333 / 10000000000000),
    0,
    (-13 / 10),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-7586545959659908447880247087245531315039428347643 / 12500000000000250000000000000000000000000000000000)
  upper := (-20146831444444432561 / 33195000000000000000)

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
    upper.upper + lower.upper = (451423791667196959 / 12448125000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((292104808432539163 / 497925000000000000), (6463008571428584497 / 9958500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((292104808432539163 / 497925000000000000) : ℚ) : ℝ) (((6463008571428584497 / 9958500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 21) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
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
    (47 / 10),
    (360249996533794968911272593900029111 / 9958500000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (295843130661468663801 / 10000000000000000000000),
    (170708438319015599739 / 2500000000000000000000),
    (7979543597904563223 / 2500000000000000000000),
    (229165319508046782003 / 5000000000000000000000),
    (165642773001272253423 / 625000000000000000000),
    (2792840259263297128083 / 5000000000000000000000),
    (1569011381609886027 / 78125000000000000000),
    (15062509263474905859 / 5000000000000000000000),
    (48702113285078862279 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (3181982807323 / 10000000000000000000000),
    (2992613636001 / 10000000000000000000000),
    (6040407698419 / 10000000000000000000000),
    (11090101044629 / 10000000000000000000000),
    (8940306571389 / 5000000000000000000000),
    (26684133313251 / 10000000000000000000000),
    (20183814119773 / 10000000000000000000000),
    (9976015538603 / 10000000000000000000000),
    (1817661188639 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 21) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-25107142857143 / 20000000000000),
    0,
    0,
    (1532142857143 / 10000000000000),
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
    (4499999999999 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (324578909484400649666952859674152747 / 500000000000000000000000000000000000)
  upper := (646463814285714881 / 995850000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 20) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (9 / 2),
    (4619999999999 / 1000000000000),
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
    (220383071011285784633338987 / 19917000000000000000000000)]
  mass := ![
    (7724363724856361979 / 5000000000000000000000),
    (295843130661468663801 / 10000000000000000000000),
    (170708438319015599739 / 2500000000000000000000),
    (52216698779933006979 / 2000000000000000000000),
    (662750407591595857809 / 10000000000000000000000),
    (1154792376863976115881 / 5000000000000000000000),
    (1198724695549052924637 / 2500000000000000000000),
    (170792118925978793661 / 5000000000000000000000),
    (635972613345373802949 / 10000000000000000000000),
    (18957188823 / 1250000000000000000000),
    (3181982807323 / 10000000000000000000000),
    (2992613636001 / 10000000000000000000000),
    (6040407698419 / 10000000000000000000000),
    (11090101044629 / 10000000000000000000000),
    (8940306571389 / 5000000000000000000000),
    (26684133313251 / 10000000000000000000000),
    (20183814119773 / 10000000000000000000000),
    (9976015538603 / 10000000000000000000000),
    (1817661188639 / 10000000000000000000000),
    (1 / 10000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 20) where
  hedge := ⟨(-495799999999979 / 500000000000000), (9 / 100), Sum.elim ![
    0,
    0,
    (3 / 50),
    (8999999999999 / 100000000000000),
    (-3 / 20),
    (3 / 20),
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
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-590019189961615567211025309934312399 / 1000000000000000000000000000000000000)
  upper := (-5875706099999584553 / 9958500000000000000)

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
    upper.upper + lower.upper = (65436893650840473 / 1106500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((39149309 / 66390000), (12929479428571445057 / 19917000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((39149309 / 66390000) : ℚ) : ℝ) (((12929479428571445057 / 19917000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (16 / 2213),
    (26 / 2213),
    (410 / 19917),
    (250 / 6639),
    (1372 / 19917),
    (2438 / 19917),
    (3928 / 19917),
    (1948 / 6639),
    (2608 / 6639),
    (9808 / 19917)]
def ask : Fin 10 → ℚ := ![
    (148 / 19917),
    (80 / 6639),
    (416 / 19917),
    (254 / 6639),
    (154 / 2213),
    (820 / 6639),
    (4136 / 19917),
    (668 / 2213),
    (888 / 2213),
    (9976 / 19917)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (231 / 50),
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
    (51049993402132444804207779357159757678568182377 / 2191089108910913000000000000000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (2929139907539293701 / 99009900990100000000),
    (1690182557614015839 / 24752475247525000000),
    (710160738493442049 / 99009900990100000000),
    (3749648699245096791 / 99009900990100000000),
    (13777118326770399513 / 49504950495050000000),
    (15808178038861782387 / 99009900990100000000),
    (29716281568509458571 / 99009900990100000000),
    (581428323291657303 / 4950495049505000000),
    (152167465631 / 9999999999999900000000),
    (785424089663 / 2499999999999975000000),
    (137835914983 / 454545454545450000000),
    (550935995021 / 909090909090900000000),
    (11070212797817 / 9999999999999900000000),
    (1625510285707 / 909090909090900000000),
    (118769590141 / 62499999999999375000),
    (5120665927127 / 3333333333333300000000),
    (8698240787503 / 9999999999999900000000),
    (7137202582481 / 9999999999999900000000),
    (7439791782367 / 9999999999999900000000),
    (10473308401 / 227272727272725000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(1221600000000003 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (39780952380953 / 100000000000000),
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
    (-121 / 250),
    (49333333333333 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (213400601904594487206999779093549416754471624287 / 330033003300330033003300330000000000000000000000)
  upper := (25756816723809561511 / 39834000000000000000)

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
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (23 / 5),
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
    (11402854924211194074861307435206490647 / 1095544554455456500000000000000000000)]
  mass := ![
    (76478848760954079 / 49504950495050000000),
    (2929139907539293701 / 99009900990100000000),
    (1690182557614015839 / 24752475247525000000),
    (516997017623099079 / 19801980198020000000),
    (6561885223679166909 / 99009900990100000000),
    (11433587889742337781 / 49504950495050000000),
    (15808178038861782387 / 99009900990100000000),
    (795380027112536283 / 9900990099010000000),
    (25834937505647652063 / 99009900990100000000),
    (3778055128784794869 / 49504950495050000000),
    (152167465631 / 9999999999999900000000),
    (785424089663 / 2499999999999975000000),
    (137835914983 / 454545454545450000000),
    (550935995021 / 909090909090900000000),
    (11070212797817 / 9999999999999900000000),
    (1625510285707 / 909090909090900000000),
    (118769590141 / 62499999999999375000),
    (5120665927127 / 3333333333333300000000),
    (8698240787503 / 9999999999999900000000),
    (7137202582481 / 9999999999999900000000),
    (7439791782367 / 9999999999999900000000),
    (10473308401 / 227272727272725000000),
    (186810411443 / 3333333333333300000000),
    (10 / 99999999999999)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-2479 / 2500), (9 / 100), Sum.elim ![
    0,
    0,
    (6000000000001 / 100000000000000),
    (9 / 100),
    (-79999999999999 / 100000000000000),
    (21 / 10),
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
    (-13 / 10),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-99075455262636312686426932439395013675772986657 / 165016501650165016501650165000000000000000000000)
  upper := (-74738201249999917 / 124481250000000000)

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
    upper.upper + lower.upper = (1840592323809588071 / 39834000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((584250998293650103 / 995850000000000000), (25844721142857181871 / 39834000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((584250998293650103 / 995850000000000000) : ℚ) : ℝ) (((25844721142857181871 / 39834000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row09.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row09
