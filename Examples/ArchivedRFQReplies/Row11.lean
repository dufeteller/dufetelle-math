import Examples.ArchivedRFQRanking.Row11
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 11. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row11

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (89 / 20),
    (91 / 20),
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
    (587600005004198296000943 / 1360000000000728)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (8647742886386926707 / 99009900990100000000),
    (385094800409447997 / 9900990099010000000),
    (526971832139192517 / 9900990099010000000),
    (101340736949958957 / 99009900990100000000),
    (1000739777379730839 / 12376237623762500000),
    (101340736949958957 / 24752475247525000000),
    (1013407369498599471 / 99009900990100000000),
    (4965696110542048299 / 49504950495050000000),
    (8411281166838672639 / 99009900990100000000),
    (13985021699077504383 / 99009900990100000000),
    (385094800409447997 / 3960396039604000000),
    (5877762743090688813 / 99009900990100000000),
    (8765973746161053741 / 49504950495050000000),
    (2533518423746993727 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(2376470588235381 / 2000000000000000), 0, Sum.elim ![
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (469769703168377013459569 / 425000000000004250000000)
  upper := (2159835294117728941 / 1954000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (89 / 20),
    (91 / 20),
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
    (14690000125090776900165379906300000937 / 34000000000018200000000000000)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (1039288234627217549799 / 10000000000000000000000),
    (28147389687826100307 / 1250000000000000000000),
    (53224155046058444217 / 1000000000000000000000),
    (10235414431945854657 / 10000000000000000000000),
    (522006136028638587513 / 10000000000000000000000),
    (522006136028638587513 / 10000000000000000000000),
    (227737971110520266121 / 2500000000000000000000),
    (849539397850705936539 / 10000000000000000000000),
    (1729785038996849437053 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1228249731832202558853 / 10000000000000000000000),
    (885363348362266427841 / 5000000000000000000000),
    (102354144319358546571 / 2000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
  hedge := ⟨(-1188235294117493 / 1000000000000000), 0, Sum.elim ![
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
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-23442425793475161251279213203720675537 / 21250000000000212500000000000000000000)
  upper := (-538899999999925351 / 488500000000000000)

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
    upper.upper + lower.upper = (4235294118027537 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((2155599999999921601 / 1954000000000000000), (2159835294117653723 / 1954000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2155599999999921601 / 1954000000000000000) : ℚ) : ℝ) (((2159835294117653723 / 1954000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (430303044316453239061337306397306359 / 2289562289563492255892255880)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (648329070709638521 / 6313131313131250000),
    (4342297031729554501 / 101010101010100000000),
    (5996505424769288587 / 101010101010100000000),
    (4549073080859773787 / 101010101010100000000),
    (7650713817809022673 / 101010101010100000000),
    (7754101842375142417 / 50505050505050000000),
    (646175153531177693 / 6313131313131250000),
    (1369891325485935093 / 25252525252525000000),
    (320502876151536863 / 5050505050505000000),
    (311887207437693551 / 5050505050505000000),
    (22814290754009615431 / 101010101010100000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (6960081883317 / 10000000000000000000000),
    (4119754350051 / 5000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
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
  lower := (11866748343093057262750165472534971 / 10732323232323125000000000000000000)
  upper := (1080270588235296549 / 977000000000000000)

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
    (1278000041619996000011417 / 6800000000003640)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (64184578000254213579 / 625000000000000000000),
    (542476964892530296827 / 10000000000000000000000),
    (117707265967227328557 / 5000000000000000000000),
    (1392016362743136233367 / 10000000000000000000000),
    (97236437103335619243 / 5000000000000000000000),
    (1269191389559985977481 / 10000000000000000000000),
    (112589558751204401229 / 5000000000000000000000),
    (1473899678198703070623 / 10000000000000000000000),
    (1252132365506576219721 / 10000000000000000000000),
    (2258614784646951927669 / 10000000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (6960081883317 / 10000000000000000000000),
    (4119754350051 / 5000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
    (-70588235294117 / 100000000000000),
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
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-13774309109856113655247 / 12500000000000000000000)
  upper := (-18302199999999989621 / 16609000000000000000)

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
    upper.upper + lower.upper = (121875000000101 / 32439453125000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((107659999999992193 / 97700000000000000), (540135294117648429 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((107659999999992193 / 97700000000000000) : ℚ) : ℝ) (((540135294117648429 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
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
    (255600008324181496001111 / 1360000000000728)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (2465957932446361023 / 49504950495050000000),
    (2094375230296841547 / 19801980198020000000),
    (156740339815764903 / 1980198019802000000),
    (101340736949958957 / 24752475247525000000),
    (9357128045035649307 / 49504950495050000000),
    (4636338715455424263 / 24752475247525000000),
    (1292938902251798967 / 9900990099010000000),
    (11945539367963417007 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (1023541453429 / 2500000000000025000000),
    (3275332650973 / 10000000000000100000000),
    (5783009211873 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (11821903787103 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (6960081883317 / 10000000000000100000000),
    (4119754350051 / 5000000000000050000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (3 / 50000000000000),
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
    (47058823529407 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (234884851584188556729783 / 212500000000002125000000)
  upper := (2159835294117653713 / 1954000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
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
    (645454566475229090911388792630403919 / 3434343434345238383838383820)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (4893699829409465863 / 101010101010100000000),
    (5479565301944750473 / 50505050505050000000),
    (6203281473899507873 / 101010101010100000000),
    (4962625179120212359 / 101010101010100000000),
    (14474323439098178303 / 101010101010100000000),
    (25847006141250138023 / 101010101010100000000),
    (3721968884338896643 / 101010101010100000000),
    (2662241632548290479 / 50505050505050000000),
    (23313999539406466921 / 101010101010100000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (1023541453429 / 2500000000000025000000),
    (3275332650973 / 10000000000000100000000),
    (5783009211873 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (11821903787103 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (6960081883317 / 10000000000000100000000),
    (4119754350051 / 5000000000000050000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-236792179732069886376557491472202837 / 214646464646464646464646464625000000)
  upper := (-4580649999999989037 / 4152250000000000000)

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
    upper.upper + lower.upper = (2880000000008033 / 1328720000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((2155599999999998899 / 1954000000000000000), (539958823529413203 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2155599999999998899 / 1954000000000000000) : ℚ) : ℝ) (((539958823529413203 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (87 / 20),
    (89 / 20),
    (91 / 20),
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
    (587600005004198296000943 / 1360000000000728)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (8647742886386926707 / 99009900990100000000),
    (385094800409447997 / 9900990099010000000),
    (526971832139192517 / 9900990099010000000),
    (101340736949958957 / 99009900990100000000),
    (1000739777379730839 / 12376237623762500000),
    (101340736949958957 / 24752475247525000000),
    (1013407369498599471 / 99009900990100000000),
    (4965696110542048299 / 49504950495050000000),
    (8411281166838672639 / 99009900990100000000),
    (13985021699077504383 / 99009900990100000000),
    (385094800409447997 / 3960396039604000000),
    (5877762743090688813 / 99009900990100000000),
    (8765973746161053741 / 49504950495050000000),
    (2533518423746993727 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(2376470588235381 / 2000000000000000), 0, Sum.elim ![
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
    (47058823529411 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (469769703168377013459569 / 425000000000004250000000)
  upper := (2159835294117728941 / 1954000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (89 / 20),
    (91 / 20),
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
    (14690000125090776900165379906300000937 / 34000000000018200000000000000)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (1039288234627217549799 / 10000000000000000000000),
    (28147389687826100307 / 1250000000000000000000),
    (53224155046058444217 / 1000000000000000000000),
    (10235414431945854657 / 10000000000000000000000),
    (522006136028638587513 / 10000000000000000000000),
    (522006136028638587513 / 10000000000000000000000),
    (227737971110520266121 / 2500000000000000000000),
    (849539397850705936539 / 10000000000000000000000),
    (1729785038996849437053 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1228249731832202558853 / 10000000000000000000000),
    (885363348362266427841 / 5000000000000000000000),
    (102354144319358546571 / 2000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
  hedge := ⟨(-1188235294117493 / 1000000000000000), 0, Sum.elim ![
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
    0,
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-23442425793475161251279213203720675537 / 21250000000000212500000000000000000000)
  upper := (-538899999999925351 / 488500000000000000)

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
    upper.upper + lower.upper = (4235294118027537 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((2155599999999921601 / 1954000000000000000), (2159835294117653723 / 1954000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2155599999999921601 / 1954000000000000000) : ℚ) : ℝ) (((2159835294117653723 / 1954000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (430303044316453239061337306397306359 / 2289562289563492255892255880)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (648329070709638521 / 6313131313131250000),
    (4342297031729554501 / 101010101010100000000),
    (5996505424769288587 / 101010101010100000000),
    (4549073080859773787 / 101010101010100000000),
    (7650713817809022673 / 101010101010100000000),
    (7754101842375142417 / 50505050505050000000),
    (646175153531177693 / 6313131313131250000),
    (1369891325485935093 / 25252525252525000000),
    (320502876151536863 / 5050505050505000000),
    (311887207437693551 / 5050505050505000000),
    (22814290754009615431 / 101010101010100000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (6960081883317 / 10000000000000000000000),
    (4119754350051 / 5000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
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
  lower := (11866748343093057262750165472534971 / 10732323232323125000000000000000000)
  upper := (1080270588235296549 / 977000000000000000)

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
    (1278000041619996000011417 / 6800000000003640)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (64184578000254213579 / 625000000000000000000),
    (542476964892530296827 / 10000000000000000000000),
    (117707265967227328557 / 5000000000000000000000),
    (1392016362743136233367 / 10000000000000000000000),
    (97236437103335619243 / 5000000000000000000000),
    (1269191389559985977481 / 10000000000000000000000),
    (112589558751204401229 / 5000000000000000000000),
    (1473899678198703070623 / 10000000000000000000000),
    (1252132365506576219721 / 10000000000000000000000),
    (2258614784646951927669 / 10000000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (6960081883317 / 10000000000000000000000),
    (4119754350051 / 5000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
    (-70588235294117 / 100000000000000),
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
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-13774309109856113655247 / 12500000000000000000000)
  upper := (-18302199999999989621 / 16609000000000000000)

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
    upper.upper + lower.upper = (121875000000101 / 32439453125000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((3660439999999996639 / 3321800000000000000), (540135294117648429 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3660439999999996639 / 3321800000000000000) : ℚ) : ℝ) (((540135294117648429 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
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
    (255600008324181496001111 / 1360000000000728)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (2465957932446361023 / 49504950495050000000),
    (2094375230296841547 / 19801980198020000000),
    (156740339815764903 / 1980198019802000000),
    (101340736949958957 / 24752475247525000000),
    (9357128045035649307 / 49504950495050000000),
    (4636338715455424263 / 24752475247525000000),
    (1292938902251798967 / 9900990099010000000),
    (11945539367963417007 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (1023541453429 / 2500000000000025000000),
    (3275332650973 / 10000000000000100000000),
    (5783009211873 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (11821903787103 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (6960081883317 / 10000000000000100000000),
    (4119754350051 / 5000000000000050000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(2376470588235301 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (3 / 50000000000000),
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
    (47058823529407 / 100000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (234884851584188556729783 / 212500000000002125000000)
  upper := (2159835294117653713 / 1954000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (83 / 20),
    (17 / 4),
    (87 / 20),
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
    (645454566475229090911388792630403919 / 3434343434345238383838383820)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (4893699829409465863 / 101010101010100000000),
    (5479565301944750473 / 50505050505050000000),
    (6203281473899507873 / 101010101010100000000),
    (4962625179120212359 / 101010101010100000000),
    (14474323439098178303 / 101010101010100000000),
    (25847006141250138023 / 101010101010100000000),
    (3721968884338896643 / 101010101010100000000),
    (2662241632548290479 / 50505050505050000000),
    (23313999539406466921 / 101010101010100000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (1023541453429 / 2500000000000025000000),
    (3275332650973 / 10000000000000100000000),
    (5783009211873 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (11821903787103 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (6960081883317 / 10000000000000100000000),
    (4119754350051 / 5000000000000050000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-236792179732069886376557491472202837 / 214646464646464646464646464625000000)
  upper := (-4580649999999989037 / 4152250000000000000)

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
    upper.upper + lower.upper = (2880000000008033 / 1328720000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((86223999999990107 / 78160000000000000), (539958823529413319 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((86223999999990107 / 78160000000000000) : ℚ) : ℝ) (((539958823529413319 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (3195000104053099150005583 / 17000000000009100)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (8647742886386926707 / 99009900990100000000),
    (4661673899693161527 / 99009900990100000000),
    (304022210849876871 / 99009900990100000000),
    (5494919959057730553 / 99009900990100000000),
    (6519587410440758907 / 99009900990100000000),
    (45304235702403183 / 386757425742578125),
    (1013407369498599471 / 49504950495050000000),
    (243217768679703477 / 19801980198020000000),
    (3014886924258061149 / 24752475247525000000),
    (668848863868937037 / 3960396039604000000),
    (1013407369498599471 / 9900990099010000000),
    (9171336693960889569 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(1100000000000043 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    0,
    (22222222222221 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (111111111111111 / 100000000000000),
    (-133333333333333 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (105379639564586369360607 / 100000000000001000000000)
  upper := (1029559078590826363 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (6390000208220845127436125152098011336139442857377 / 34000000000018200000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (10235414431945854657 / 2500000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (1074718515352814739 / 50000000000000000000),
    (198128379361016186577 / 2500000000000000000000),
    (1162450639055393493201 / 10000000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (24564994636650051177 / 2000000000000000000000),
    (1218014317400156704197 / 10000000000000000000000),
    (67553735250762640737 / 400000000000000000000),
    (102354144319358546571 / 1000000000000000000000),
    (926305006090049846469 / 5000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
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
  lower := (-213570624375467545460596745800463971371 / 205000000000002050000000000000000000000)
  upper := (-2035692682926825561 / 1954000000000000000)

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
    upper.upper + lower.upper = (4685094850965433 / 390800000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((1014779674796705651 / 977000000000000000), (515857317073170741 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1014779674796705651 / 977000000000000000) : ℚ) : ℝ) (((515857317073170741 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (91 / 20),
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
    (2908910915862058257430824356435643677 / 6732673267330403960396039640)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (635490871289645679 / 6188118811881250000),
    (8512621903787641497 / 99009900990100000000),
    (810725895598681557 / 49504950495050000000),
    (314156284544575737 / 9900990099010000000),
    (122307785973951831 / 853533629225000000),
    (385094800409447997 / 9900990099010000000),
    (2378129293756330587 / 9900990099010000000),
    (23561721340839219879 / 99009900990100000000),
    (8901094728762319149 / 99009900990100000000),
    (1285987979949 / 10000000000000000000000),
    (519119229457 / 500000000000000000000),
    (1432958034801 / 10000000000000000000000),
    (11394895087 / 39062500000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(1100000000000001 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    (100000000000001 / 100000000000000),
    (-100000000000001 / 100000000000000),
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
  lower := (2143371808853120378963728869696079127 / 2029702970297050000000000000000000000)
  upper := (206342926829268443 / 195400000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (91 / 20),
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
    (2967676792984180417172504467340075077 / 6868686868690476767676767640)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (10476653155919325979 / 101010101010100000000),
    (3618580859773787 / 505050505050500000),
    (4187214994882395087 / 50505050505050000000),
    (4342297031729554501 / 101010101010100000000),
    (8615668713749372607 / 50505050505050000000),
    (12751189696349717923 / 50505050505050000000),
    (23934327686795104577 / 101010101010100000000),
    (4557688749573617099 / 50505050505050000000),
    (1285987979949 / 10000000000000000000000),
    (519119229457 / 500000000000000000000),
    (1432958034801 / 10000000000000000000000),
    (11394895087 / 39062500000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-90199999999999669 / 82000000000000000), 0, Sum.elim ![
    0,
    0,
    (4878048780487 / 20000000000000),
    (66666666666671 / 100000000000000),
    (-46666666666667 / 20000000000000),
    (83333333333333 / 50000000000000),
    0,
    0,
    0,
    0,
    0] ![
    (9 / 100000000000000),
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
  lower := (-2150779373574488441752941254148444527 / 2070707070707050000000000000000000000)
  upper := (-83211933333332763989 / 80114000000000000000)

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
    upper.upper + lower.upper = (1388666666667297641 / 80114000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((507389837398373377 / 488500000000000000), (206342926829268443 / 195400000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((507389837398373377 / 488500000000000000) : ℚ) : ℝ) (((206342926829268443 / 195400000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (49 / 10),
    (14459259719084432815106733598670367717 / 75555555555596000000000000000)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (149102431388275671207 / 1250000000000000000000),
    (46059364943706345957 / 1250000000000000000000),
    (117707265967227328557 / 5000000000000000000000),
    (102354144319358546571 / 2000000000000000000000),
    (61412486591575127943 / 10000000000000000000000),
    (429887406141225895599 / 2500000000000000000000),
    (10235414431945854657 / 1000000000000000000000),
    (1313544852098251347663 / 5000000000000000000000),
    (866598421903915694301 / 10000000000000000000000),
    (2186966883623230945071 / 10000000000000000000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (3326509723643 / 9999999999999900000000),
    (245649948823 / 999999999999990000000),
    (4503582395087 / 9999999999999900000000),
    (824519504151 / 1111111111111100000000),
    (1202661207779 / 1249999999999987500000),
    (3940634595701 / 3333333333333300000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (54120138173540429617450668550117809637 / 51249999999999487500000000000000000000)
  upper := (515857317073170741 / 488500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (91 / 20),
    (19 / 4),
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
    (49 / 10),
    (359629641153065466581084531161225243945492592571 / 1888888888889900000000000000000000000000)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (149102431388275671207 / 1250000000000000000000),
    (214943703070662947799 / 10000000000000000000000),
    (81883315455466837257 / 5000000000000000000000),
    (46059364943706345957 / 625000000000000000000),
    (61412486591575127943 / 10000000000000000000000),
    (852951202661187888093 / 5000000000000000000000),
    (274991467737985295121 / 1000000000000000000000),
    (852951202661187888093 / 10000000000000000000000),
    (87751619729783793927 / 400000000000000000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (3326509723643 / 9999999999999900000000),
    (245649948823 / 999999999999990000000),
    (4503582395087 / 9999999999999900000000),
    (824519504151 / 1111111111111100000000),
    (1202661207779 / 1249999999999987500000),
    (3940634595701 / 3333333333333300000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-212927157983875231461954477065696656501 / 204999999999997950000000000000000000000)
  upper := (-1014779674796705651 / 977000000000000000)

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
    upper.upper + lower.upper = (16934959349635831 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1014779674796705651 / 977000000000000000), (515857317073170741 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1014779674796705651 / 977000000000000000) : ℚ) : ℝ) (((515857317073170741 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (3195000104053099150005583 / 17000000000009100)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (8647742886386926707 / 99009900990100000000),
    (4661673899693161527 / 99009900990100000000),
    (304022210849876871 / 99009900990100000000),
    (5494919959057730553 / 99009900990100000000),
    (6519587410440758907 / 99009900990100000000),
    (45304235702403183 / 386757425742578125),
    (1013407369498599471 / 49504950495050000000),
    (243217768679703477 / 19801980198020000000),
    (3014886924258061149 / 24752475247525000000),
    (668848863868937037 / 3960396039604000000),
    (1013407369498599471 / 9900990099010000000),
    (9171336693960889569 / 49504950495050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(1100000000000043 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902439 / 100000000000000),
    0,
    0,
    (22222222222221 / 100000000000000),
    0,
    0,
    0,
    0,
    0] ![
    0,
    0,
    0,
    (111111111111111 / 100000000000000),
    (-133333333333333 / 100000000000000),
    0,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (105379639564586369360607 / 100000000000001000000000)
  upper := (1029559078590826363 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (6390000208220845127436125152098011336139442857377 / 34000000000018200000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (10235414431945854657 / 2500000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (1074718515352814739 / 50000000000000000000),
    (198128379361016186577 / 2500000000000000000000),
    (1162450639055393493201 / 10000000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (24564994636650051177 / 2000000000000000000000),
    (1218014317400156704197 / 10000000000000000000000),
    (67553735250762640737 / 400000000000000000000),
    (102354144319358546571 / 1000000000000000000000),
    (926305006090049846469 / 5000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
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
  lower := (-213570624375467545460596745800463971371 / 205000000000002050000000000000000000000)
  upper := (-2035692682926825561 / 1954000000000000000)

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
    upper.upper + lower.upper = (4685094850965433 / 390800000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((1014779674796705651 / 977000000000000000), (515857317073170741 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1014779674796705651 / 977000000000000000) : ℚ) : ℝ) (((515857317073170741 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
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
    (2908910915862735386134989702970297123 / 6732673267330403960396039640)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (7026291095189563593 / 99009900990100000000),
    (6283125690890524641 / 99009900990100000000),
    (278687026612139607 / 12376237623762500000),
    (952602927328426077 / 19801980198020000000),
    (314156284544575737 / 9900990099010000000),
    (122307785973951831 / 853533629225000000),
    (1155284401228343991 / 19801980198020000000),
    (19930344933469815999 / 99009900990100000000),
    (26449932343909584807 / 99009900990100000000),
    (7938357727738204107 / 99009900990100000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (639713408393 / 2500000000000000000000),
    (2149437052201 / 10000000000000000000000),
    (1740020470829 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1100000000000159 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-4878048780489 / 20000000000000),
    1,
    (-49999999999999 / 50000000000000),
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
  lower := (6534670148942438670470225061558319 / 6188118811881250000000000000000000)
  upper := (1031714634146494691 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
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
    (19 / 4),
    (97 / 20),
    0,
    (39 / 10),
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
    (73450000626354384825025040566666861 / 170000000000091000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (709655400614145922893 / 10000000000000000000000),
    (634595694779942988741 / 10000000000000000000000),
    (450358235005117604913 / 10000000000000000000000),
    (358239505117604913 / 25000000000000000000),
    (429887406141225895599 / 10000000000000000000000),
    (852951202661187888093 / 5000000000000000000000),
    (146707606857823916751 / 10000000000000000000000),
    (2231320346161696315251 / 10000000000000000000000),
    (10358239405117604913 / 40000000000000000000),
    (414534284493357113613 / 5000000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (639713408393 / 2500000000000000000000),
    (2149437052201 / 10000000000000000000000),
    (1740020470829 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-1099999999999991 / 1000000000000000), 0, Sum.elim ![
    (9 / 100000000000000),
    (-7 / 50000000000000),
    (4878048780489 / 20000000000000),
    (16666666666667 / 25000000000000),
    (-46666666666667 / 20000000000000),
    (83333333333333 / 50000000000000),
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
  lower := (-2129271579838765607335411 / 2050000000000000000000000)
  upper := (-1014779674796740381 / 977000000000000000)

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
    upper.upper + lower.upper = (1693495934975431 / 97700000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((253694918699186219 / 244250000000000000), (12896432926829299 / 12212500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((253694918699186219 / 244250000000000000) : ℚ) : ℝ) (((12896432926829299 / 12212500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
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
    (130133337471761196669997 / 680000000000364)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (149102431388275671207 / 1250000000000000000000),
    (46059364943706345957 / 1250000000000000000000),
    (174002045342879529171 / 10000000000000000000000),
    (634595694779942988741 / 10000000000000000000000),
    (429887406141225895599 / 2500000000000000000000),
    (10235414431945854657 / 1000000000000000000000),
    (1313544852098251347663 / 5000000000000000000000),
    (866598421903915694301 / 10000000000000000000000),
    (2186966883623230945071 / 10000000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (519119229457 / 500000000000000000000),
    (3582395087 / 25000000000000000000),
    (460593654043 / 2500000000000000000000),
    (2149437052201 / 10000000000000000000000),
    (1740020470829 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (541201381735409708188321 / 512500000000000000000000)
  upper := (515857317073170741 / 488500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (83 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (91 / 20),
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
    (32366667703776215659140065566666861 / 170000000000091000000000000)]
  mass := ![
    (15943626326663735139 / 1250000000000000000000),
    (149102431388275671207 / 1250000000000000000000),
    (38894574841354247697 / 2000000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (174002045342879529171 / 2500000000000000000000),
    (81883315455466837257 / 10000000000000000000000),
    (852951202661187888093 / 5000000000000000000000),
    (274991467737985295121 / 1000000000000000000000),
    (852951202661187888093 / 10000000000000000000000),
    (87751619729783793927 / 400000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (519119229457 / 500000000000000000000),
    (3582395087 / 25000000000000000000),
    (460593654043 / 2500000000000000000000),
    (2149437052201 / 10000000000000000000000),
    (1740020470829 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1202661207779 / 1250000000000000000000),
    (11821903787103 / 10000000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-2129271579838773607335331 / 2050000000000000000000000)
  upper := (-1014779674796705651 / 977000000000000000)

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
    upper.upper + lower.upper = (16934959349635831 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((1014779674796705651 / 977000000000000000), (515857317073170741 / 488500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1014779674796705651 / 977000000000000000) : ℚ) : ℝ) (((515857317073170741 / 488500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (74191919824876092918261401177752903719504040409 / 171717171717261919191919191000000000000)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (8822444762879591893 / 101010101010100000000),
    (392874493347012603 / 10101010101010000000),
    (537617727737964083 / 10101010101010000000),
    (41355209825841837 / 20202020202020000000),
    (129235030706639579 / 50505050505050000000),
    (277855316018416509 / 2525252525252500000),
    (3205028761514358529 / 50505050505050000000),
    (3308416786080478273 / 101010101010100000000),
    (6410057523029727159 / 101010101010100000000),
    (11372682702148929417 / 50505050505050000000),
    (11786234800411388191 / 101010101010100000000),
    (3541039841350207293 / 25252525252525000000),
    (2584700614125720873 / 50505050505050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (60000000000001 / 100000000000000),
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
  lower := (3749108266376581953103364115930027 / 63131313131313131313131313125000000)
  upper := (58020000000000599 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (23 / 5),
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
    (3672500031301189883089719748198270017994866666893 / 8500000000004550000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (38894574841354247697 / 1000000000000000000000),
    (53224155046058444217 / 1000000000000000000000),
    (4094165772758341863 / 2000000000000000000000),
    (34118048106519515523 / 5000000000000000000000),
    (264414872824951245309 / 2500000000000000000000),
    (317297847389921494371 / 5000000000000000000000),
    (327533261821967349027 / 10000000000000000000000),
    (634595694779942988741 / 10000000000000000000000),
    (119413168372568304333 / 625000000000000000000),
    (545888769703012248381 / 10000000000000000000000),
    (13817809483121903787 / 250000000000000000000),
    (1811668354452016274313 / 10000000000000000000000),
    (255885360798446366427 / 5000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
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
  lower := (-47901740554759117707255414525997953 / 2500000000000025000000000000000000000)
  upper := (-37439999999999179 / 1954000000000000000)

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
    upper.upper + lower.upper = (78600000000002019 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (423 / 100),
    (17 / 4),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (64545456649881404305353025517546233901832756143 / 343434343434523838383838382000000000000)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (4893699829409465863 / 101010101010100000000),
    (5479565301944750473 / 50505050505050000000),
    (1188962282497245743 / 50505050505050000000),
    (4393991044012614373 / 101010101010100000000),
    (790918387922129173 / 10101010101010000000),
    (6026044860358742713 / 101010101010100000000),
    (9629856002340832953 / 101010101010100000000),
    (24665428717647730559 / 101010101010100000000),
    (1408661834698229997 / 25252525252525000000),
    (11605305757420678639 / 50505050505050000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (532241555783 / 1000000000000010000000),
    (2098259979529 / 5000000000000050000000),
    (74485442403 / 99009900990100000000),
    (369434493347 / 312500000000003125000),
    (639713408393 / 500000000000005000000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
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
  lower := (15787351438540791228564151232455569 / 252525252525252525252525252500000000)
  upper := (15270000000000117 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (6390000208221102984541663083247916862238728570727 / 34000000000017519999999999636000000000000)]
  mass := ![
    (12964858280451415899 / 999999999999980000000),
    (484476283111537120437 / 9999999999999800000000),
    (542476964892530296827 / 4999999999999900000000),
    (117707265967227328557 / 4999999999999900000000),
    (1184383669981063181751 / 9999999999999800000000),
    (38435025621949739937 / 714285714285700000000),
    (618511472101185217137 / 9999999999999800000000),
    (10653186449568134439 / 714285714285700000000),
    (16998098967319008627 / 62499999999998750000),
    (557830086540399078813 / 9999999999999800000000),
    (164132181426378169323 / 714285714285700000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (532241555783 / 1000000000000010000000),
    (2098259979529 / 5000000000000050000000),
    (74485442403 / 99009900990100000000),
    (369434493347 / 312500000000003125000),
    (639713408393 / 500000000000005000000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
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
  lower := (-391723940989895250767950124092455033 / 24999999999999749999999999995000000000)
  upper := (-153085714285706199 / 9770000000000000000)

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
    upper.upper + lower.upper = (457714285714298481 / 9770000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (146900001253503656308360901366667953 / 340000000000182000000000000)]
  mass := ![
    (161046730572360961 / 12626262626262500000),
    (11979755974595368349 / 101010101010100000000),
    (1568051705902311067 / 25252525252525000000),
    (627713006287516339 / 6313131313131250000),
    (11867468248281881987 / 101010101010100000000),
    (4005055142077731007 / 101010101010100000000),
    (26708573012622348011 / 101010101010100000000),
    (14215853377686919347 / 101010101010100000000),
    (7314702737973173909 / 50505050505050000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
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
  lower := (1041965194943701801433 / 16666666666666500000000)
  upper := (15270000000000117 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (14690000125206950284645774801885226138271271429273 / 34000000000017519999999999636000000000000)]
  mass := ![
    (15943626326663735139 / 1249999999999975000000),
    (1185995841484941466551 / 9999999999999800000000),
    (155237118884328795633 / 2499999999999950000000),
    (1184383669981063181751 / 9999999999999800000000),
    (38435025621949739937 / 714285714285700000000),
    (218599208224907895891 / 4999999999999900000000),
    (101501193116688058683 / 2499999999999950000000),
    (2644148728249612453089 / 9999999999999800000000),
    (1407369484391005015353 / 9999999999999800000000),
    (724155571059344216991 / 4999999999999900000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    0,
    (-129999999999999 / 100000000000000),
    (29999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-6906467882438597796949732419882049 / 416666666666654166666666666750000000)
  upper := (-16194285714285119 / 977000000000000000)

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
    upper.upper + lower.upper = (44885714285715349 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 37) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (74191919824876092918261401177752903719504040409 / 171717171717261919191919191000000000000)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (8822444762879591893 / 101010101010100000000),
    (392874493347012603 / 10101010101010000000),
    (537617727737964083 / 10101010101010000000),
    (41355209825841837 / 20202020202020000000),
    (129235030706639579 / 50505050505050000000),
    (277855316018416509 / 2525252525252500000),
    (3205028761514358529 / 50505050505050000000),
    (3308416786080478273 / 101010101010100000000),
    (6410057523029727159 / 101010101010100000000),
    (11372682702148929417 / 50505050505050000000),
    (11786234800411388191 / 101010101010100000000),
    (3541039841350207293 / 25252525252525000000),
    (2584700614125720873 / 50505050505050000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 37) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    (59999999999999 / 100000000000000),
    0,
    (60000000000001 / 100000000000000),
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
  lower := (3749108266376581953103364115930027 / 63131313131313131313131313125000000)
  upper := (58020000000000599 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (23 / 5),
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
    (3672500031301189883089719748198270017994866666893 / 8500000000004550000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (38894574841354247697 / 1000000000000000000000),
    (53224155046058444217 / 1000000000000000000000),
    (4094165772758341863 / 2000000000000000000000),
    (34118048106519515523 / 5000000000000000000000),
    (264414872824951245309 / 2500000000000000000000),
    (317297847389921494371 / 5000000000000000000000),
    (327533261821967349027 / 10000000000000000000000),
    (634595694779942988741 / 10000000000000000000000),
    (119413168372568304333 / 625000000000000000000),
    (545888769703012248381 / 10000000000000000000000),
    (13817809483121903787 / 250000000000000000000),
    (1811668354452016274313 / 10000000000000000000000),
    (255885360798446366427 / 5000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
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
  lower := (-47901740554759117707255414525997953 / 2500000000000025000000000000000000000)
  upper := (-37439999999999179 / 1954000000000000000)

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
    upper.upper + lower.upper = (78600000000002019 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (423 / 100),
    (17 / 4),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (64545456649881404305353025517546233901832756143 / 343434343434523838383838382000000000000)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (4893699829409465863 / 101010101010100000000),
    (5479565301944750473 / 50505050505050000000),
    (1188962282497245743 / 50505050505050000000),
    (4393991044012614373 / 101010101010100000000),
    (790918387922129173 / 10101010101010000000),
    (6026044860358742713 / 101010101010100000000),
    (9629856002340832953 / 101010101010100000000),
    (24665428717647730559 / 101010101010100000000),
    (1408661834698229997 / 25252525252525000000),
    (11605305757420678639 / 50505050505050000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (532241555783 / 1000000000000010000000),
    (2098259979529 / 5000000000000050000000),
    (74485442403 / 99009900990100000000),
    (369434493347 / 312500000000003125000),
    (639713408393 / 500000000000005000000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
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
  lower := (15787351438540791228564151232455569 / 252525252525252525252525252500000000)
  upper := (15270000000000117 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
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
    (6390000208221102984541663083247916862238728570727 / 34000000000017519999999999636000000000000)]
  mass := ![
    (12964858280451415899 / 999999999999980000000),
    (484476283111537120437 / 9999999999999800000000),
    (542476964892530296827 / 4999999999999900000000),
    (117707265967227328557 / 4999999999999900000000),
    (1184383669981063181751 / 9999999999999800000000),
    (38435025621949739937 / 714285714285700000000),
    (618511472101185217137 / 9999999999999800000000),
    (10653186449568134439 / 714285714285700000000),
    (16998098967319008627 / 62499999999998750000),
    (557830086540399078813 / 9999999999999800000000),
    (164132181426378169323 / 714285714285700000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (532241555783 / 1000000000000010000000),
    (2098259979529 / 5000000000000050000000),
    (74485442403 / 99009900990100000000),
    (369434493347 / 312500000000003125000),
    (639713408393 / 500000000000005000000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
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
  lower := (-391723940989895250767950124092455033 / 24999999999999749999999999995000000000)
  upper := (-153085714285706199 / 9770000000000000000)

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
    upper.upper + lower.upper = (457714285714298481 / 9770000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (146900001253503656308360901366667953 / 340000000000182000000000000)]
  mass := ![
    (161046730572360961 / 12626262626262500000),
    (11979755974595368349 / 101010101010100000000),
    (1568051705902311067 / 25252525252525000000),
    (627713006287516339 / 6313131313131250000),
    (11867468248281881987 / 101010101010100000000),
    (4005055142077731007 / 101010101010100000000),
    (26708573012622348011 / 101010101010100000000),
    (14215853377686919347 / 101010101010100000000),
    (7314702737973173909 / 50505050505050000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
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
  lower := (1041965194943701801433 / 16666666666666500000000)
  upper := (15270000000000117 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (14690000125206950284645774801885226138271271429273 / 34000000000017519999999999636000000000000)]
  mass := ![
    (15943626326663735139 / 1249999999999975000000),
    (1185995841484941466551 / 9999999999999800000000),
    (155237118884328795633 / 2499999999999950000000),
    (1184383669981063181751 / 9999999999999800000000),
    (38435025621949739937 / 714285714285700000000),
    (218599208224907895891 / 4999999999999900000000),
    (101501193116688058683 / 2499999999999950000000),
    (2644148728249612453089 / 9999999999999800000000),
    (1407369484391005015353 / 9999999999999800000000),
    (724155571059344216991 / 4999999999999900000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (12857142857143 / 25000000000000),
    (-44571428571429 / 20000000000000),
    (171428571428573 / 100000000000000),
    0,
    0,
    (-129999999999999 / 100000000000000),
    (29999999999999 / 100000000000000),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    1,
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-6906467882438597796949732419882049 / 416666666666654166666666666750000000)
  upper := (-16194285714285119 / 977000000000000000)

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
    upper.upper + lower.upper = (44885714285715349 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((153085714285706199 / 9770000000000000000), (15270000000000117 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((153085714285706199 / 9770000000000000000) : ℚ) : ℝ) (((15270000000000117 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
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
    (699000020225946869847846189398800106010300000017 / 3400000000001820000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (30706243295837563971 / 10000000000000000000000),
    (665301938075680552713 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1087512783392972057319 / 10000000000000000000000),
    (6996865334331345957 / 156250000000000000000),
    (156090070086999283521 / 1000000000000000000000),
    (1850904109774658717163 / 10000000000000000000000),
    (330945066632649300579 / 5000000000000000000000),
    (46059364943706345957 / 1250000000000000000000),
    (229017397914525997953 / 1250000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    (3 / 20),
    (3 / 4),
    0,
    (9 / 500),
    0,
    0] ![
    0,
    0,
    (66500000000001 / 100000000000000),
    (-163 / 200),
    0,
    (-9 / 10),
    0,
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (6170816784717352460623036717400871547587993551689 / 10000000000000100000000000000000000000000000000000)
  upper := (150722200000000217 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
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
    (11911428724663663053722230054010883745544185714901 / 34000000000018200000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (30706243295837563971 / 10000000000000000000000),
    (665301938075680552713 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1164278391632515967247 / 10000000000000000000000),
    (62052199993577993859 / 2500000000000000000000),
    (24564994636650051177 / 2000000000000000000000),
    (1528001154481688302383 / 10000000000000000000000),
    (1181642041115279470683 / 5000000000000000000000),
    (200687232969027650241 / 2000000000000000000000),
    (21556056956539428279 / 156250000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-1199999999999999 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (32219642857143 / 25000000000000),
    0,
    (-44857142857143 / 100000000000000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-123271428571429 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-58926693244196013295020029173039813532797674177517 / 100000000000001000000000000000000000000000000000000)
  upper := (-1151427585714284947 / 1954000000000000000)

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
    upper.upper + lower.upper = (54350014285716789 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((229225702016806397 / 390800000000000000), (3023759000000001641 / 4885000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((229225702016806397 / 390800000000000000) : ℚ) : ℝ) (((3023759000000001641 / 4885000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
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
    (14690000125255928698487826300000017 / 34000000000018200000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (849338703449912880567 / 10000000000000000000000),
    (177614544554154536697 / 5000000000000000000000),
    (36486242033837576013 / 500000000000000000000),
    (364260337136496592209 / 2500000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (156090070086999283521 / 1000000000000000000000),
    (1151484123592458648927 / 10000000000000000000000),
    (27827532986824667349 / 156250000000000000000),
    (274309106775808904811 / 2000000000000000000000),
    (409416577277534186283 / 10000000000000000000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1752814738997 / 2500000000000000000000),
    (5220061412487 / 10000000000000000000000),
    (460593654043 / 500000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    (37352941176471 / 100000000000000),
    0,
    (-17014705882353 / 25000000000000),
    (30705882352941 / 100000000000000),
    (3 / 4),
    0,
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-89999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (61804115826351424272958747993551689 / 100000000000000000000000000000000000)
  upper := (603826211764707383 / 977000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (4269999999999 / 1000000000000),
    (22 / 5),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (2908910915935736157349403064714205123 / 6732673267330403960396039640)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (8409294093563493867 / 99009900990100000000),
    (1758559847070836997 / 49504950495050000000),
    (361249921127104713 / 4950495049505000000),
    (3606537991450461309 / 24752475247525000000),
    (1013407369498599471 / 49504950495050000000),
    (15128724301798894083 / 99009900990100000000),
    (403428487919180427 / 1707067258450000000),
    (238437780717602367 / 3414134516900000000),
    (8339799754167348159 / 49504950495050000000),
    (1285987979949 / 10000000000000000000000),
    (554943180327 / 500000000000000000000),
    (3633572159673 / 10000000000000000000000),
    (2277379733879 / 5000000000000000000000),
    (2865916069601 / 5000000000000000000000),
    (7420675537359 / 10000000000000000000000),
    (1752814738997 / 2500000000000000000000),
    (5220061412487 / 10000000000000000000000),
    (460593654043 / 500000000000000000000),
    (639713408393 / 500000000000000000000),
    (11719549641761 / 10000000000000000000000),
    (4657113613101 / 5000000000000000000000),
    (2131013306039 / 2000000000000000000000),
    (174002047083 / 5000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-1199999999999753 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (4852941176469 / 50000000000000),
    0,
    (-36558823529411 / 50000000000000),
    (207290336134453 / 100000000000000),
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
    (-123271428571429 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-58204543052719155730738160109540481187 / 99009900990100000000000000000000000000)
  upper := (-229737987731045061 / 390800000000000000)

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
    upper.upper + lower.upper = (58962484874189461 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((229225702016806397 / 390800000000000000), (604751800000002033 / 977000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((229225702016806397 / 390800000000000000) : ℚ) : ℝ) (((604751800000002033 / 977000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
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
    (1469000012525578179844860474071303259288699999983 / 3400000000001820000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (64184578000254213579 / 625000000000000000000),
    (177614544554154536697 / 10000000000000000000000),
    (36486242033837576013 / 500000000000000000000),
    (364260337136496592209 / 2500000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (156090070086999283521 / 1000000000000000000000),
    (1151484123592458648927 / 10000000000000000000000),
    (27827532986824667349 / 156250000000000000000),
    (274309106775808904811 / 2000000000000000000000),
    (409416577277534186283 / 10000000000000000000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    (3735294117647 / 10000000000000),
    0,
    (-17014705882353 / 25000000000000),
    (30705882352941 / 100000000000000),
    (3 / 4),
    0,
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-89999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (6180411582635080623180059429916566361139006448311 / 9999999999999900000000000000000000000000000000000)
  upper := (60382621176470661 / 97700000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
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
    (72722772898321578191677628048266279116659564023 / 168316831683260099009900991000000000000)]
  mass := ![
    (157857686402611239 / 12376237623762500000),
    (10999367679710282499 / 99009900990100000000),
    (11847924393401943 / 1237623762376250000),
    (361249921127104713 / 4950495049505000000),
    (3606537991450461309 / 24752475247525000000),
    (1013407369498599471 / 49504950495050000000),
    (15128724301798894083 / 99009900990100000000),
    (403428487919180427 / 1707067258450000000),
    (6286086946191605157 / 99009900990100000000),
    (4327052050738389951 / 24752475247525000000),
    (428662659983 / 3333333333333300000000),
    (519119229457 / 499999999999995000000),
    (3582395087 / 24999999999999750000),
    (11394895087 / 39062499999999609375),
    (2277379733879 / 4999999999999950000000),
    (2865916069601 / 4999999999999950000000),
    (824519504151 / 1111111111111100000000),
    (1752814738997 / 2499999999999975000000),
    (1740020470829 / 3333333333333300000000),
    (460593654043 / 499999999999995000000),
    (639713408393 / 499999999999995000000),
    (11719549641761 / 9999999999999900000000),
    (1552371204367 / 1666666666666650000000),
    (2131013306039 / 1999999999999980000000),
    (19333560787 / 555555555555550000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    (9705882352941 / 100000000000000),
    0,
    (-73117647058823 / 100000000000000),
    (103645168067227 / 50000000000000),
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
    (-123271428571429 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-291022715263593313971088708248117375011985604991 / 495049504950495049504950495000000000000000000000)
  upper := (-574344969327730649 / 977000000000000000)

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
    upper.upper + lower.upper = (29481242436975961 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((114612851008403167 / 195400000000000000), (151187950000000133 / 244250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((114612851008403167 / 195400000000000000) : ℚ) : ℝ) (((151187950000000133 / 244250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (4459999999999 / 1000000000000),
    (231 / 50),
    (93 / 20),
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
    (699000020225946869847846189398800106010300000017 / 3400000000001820000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (30706243295837563971 / 10000000000000000000000),
    (665301938075680552713 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1087512783392972057319 / 10000000000000000000000),
    (6996865334331345957 / 156250000000000000000),
    (156090070086999283521 / 1000000000000000000000),
    (1850904109774658717163 / 10000000000000000000000),
    (330945066632649300579 / 5000000000000000000000),
    (46059364943706345957 / 1250000000000000000000),
    (229017397914525997953 / 1250000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    0,
    0,
    (3 / 20),
    (3 / 4),
    0,
    (9 / 500),
    0,
    0] ![
    0,
    0,
    (66500000000001 / 100000000000000),
    (-163 / 200),
    0,
    (-9 / 10),
    0,
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (6170816784717352460623036717400871547587993551689 / 10000000000000100000000000000000000000000000000000)
  upper := (150722200000000217 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 36) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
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
    (11911428724663663053722230054010883745544185714901 / 34000000000018200000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (873422031525079597407 / 10000000000000000000000),
    (470829063869009314227 / 10000000000000000000000),
    (30706243295837563971 / 10000000000000000000000),
    (665301938075680552713 / 10000000000000000000000),
    (10235414431945854657 / 5000000000000000000000),
    (1164278391632515967247 / 10000000000000000000000),
    (62052199993577993859 / 2500000000000000000000),
    (24564994636650051177 / 2000000000000000000000),
    (1528001154481688302383 / 10000000000000000000000),
    (1181642041115279470683 / 5000000000000000000000),
    (200687232969027650241 / 2000000000000000000000),
    (21556056956539428279 / 156250000000000000000),
    (1285987979949 / 10000000000000100000000),
    (519119229457 / 500000000000005000000),
    (1432958034801 / 10000000000000100000000),
    (460593654043 / 2500000000000025000000),
    (2149437052201 / 10000000000000100000000),
    (2251791197543 / 10000000000000100000000),
    (245649948823 / 1000000000000010000000),
    (2865916069601 / 10000000000000100000000),
    (818833162743 / 2500000000000025000000),
    (460593654043 / 1250000000000012500000),
    (2098259979529 / 5000000000000050000000),
    (4912998976459 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (818833162743 / 1250000000000012500000),
    (6038894575229 / 10000000000000100000000),
    (6960081883317 / 10000000000000100000000),
    (5220061412487 / 10000000000000100000000),
    (6038894575231 / 10000000000000100000000),
    (460593654043 / 1000000000000010000000),
    (3377686796313 / 10000000000000100000000),
    (8966223132039 / 10000000000000100000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 36) where
  hedge := ⟨(-1199999999999999 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (32219642857143 / 25000000000000),
    0,
    (-44857142857143 / 100000000000000),
    (121 / 400),
    0,
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-123271428571429 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-58926693244196013295020029173039813532797674177517 / 100000000000001000000000000000000000000000000000000)
  upper := (-1151427585714284947 / 1954000000000000000)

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
    upper.upper + lower.upper = (54350014285716789 / 1954000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((571477566153086041 / 977000000000000000), (604154434920636973 / 977000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((571477566153086041 / 977000000000000000) : ℚ) : ℝ) (((604154434920636973 / 977000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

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
    (93 / 20),
    (47 / 10),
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
    (73450000626675864488436161099999639 / 170000000000091000000000000)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (17007126446760417 / 213383407306250000),
    (4553094538675984851 / 99009900990100000000),
    (6189023578007783403 / 99009900990100000000),
    (1107509482381340709 / 99009900990100000000),
    (12341854035677498013 / 99009900990100000000),
    (11590846788639055707 / 49504950495050000000),
    (22903006550663991609 / 99009900990100000000),
    (481368500512057521 / 24752475247525000000),
    (2715931750255533711 / 19801980198020000000),
    (4053629477995387983 / 99009900990100000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (7420675537359 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (8546571136131 / 10000000000000100000000),
    (1310133060389 / 2000000000000020000000),
    (1189866939611 / 1250000000000012500000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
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
    (-6080357142857 / 25000000000000),
    0,
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (44142857142857 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (309434719903395996753516567901637663 / 500000000000005000000000000000000000)
  upper := (151158860714286011 / 244250000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (18547979956401824506235884614811563448205984213 / 42929292929315479797979797750000000000)]
  mass := ![
    (130958164449004201 / 10101010101010000000),
    (8579178822726392733 / 101010101010100000000),
    (1794086308627823603 / 50505050505050000000),
    (368547899331692687 / 5050505050505000000),
    (3679397344813096891 / 25252525252525000000),
    (18388298654774587371 / 101010101010100000000),
    (5690956887885380047 / 25252525252525000000),
    (738670511222385723 / 10101010101010000000),
    (16905788231100701857 / 101010101010100000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (7420675537359 / 10000000000000100000000),
    (1202661207779 / 1250000000000012500000),
    (8546571136131 / 10000000000000100000000),
    (1310133060389 / 2000000000000020000000),
    (1189866939611 / 1250000000000012500000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    (9705882352941 / 100000000000000),
    0,
    (-11481932773109 / 100000000000000),
    (22383193277311 / 100000000000000),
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
  lower := (-74066180638440149755254272055538505140893146221 / 126262626262626262626262626250000000000000000000)
  upper := (-573112255042016187 / 977000000000000000)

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
    upper.upper + lower.upper = (31523187815127857 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((1144187632533009979 / 1954000000000000000), (6046354428571438977 / 9770000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1144187632533009979 / 1954000000000000000) : ℚ) : ℝ) (((6046354428571438977 / 9770000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (543 / 9770),
    (679 / 9770),
    (428 / 4885),
    (541 / 4885),
    (1373 / 9770),
    (349 / 1954),
    (1108 / 4885),
    (2817 / 9770),
    (703 / 1954),
    (869 / 1954)]
def ask : Fin 10 → ℚ := ![
    (551 / 9770),
    (689 / 9770),
    (434 / 4885),
    (548 / 4885),
    (1387 / 9770),
    (1763 / 9770),
    (1124 / 4885),
    (1424 / 4885),
    (3597 / 9770),
    (2214 / 4885)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (489666670841869186615777095309566713570433333339 / 1133333333333940000000000000000000000000)]
  mass := ![
    (12964858280451415899 / 1000000000000000000000),
    (64184578000254213579 / 625000000000000000000),
    (177614544554154536697 / 10000000000000000000000),
    (36486242033837576013 / 500000000000000000000),
    (364260337136496592209 / 2500000000000000000000),
    (102354144319358546571 / 5000000000000000000000),
    (156090070086999283521 / 1000000000000000000000),
    (1151484123592458648927 / 10000000000000000000000),
    (27827532986824667349 / 156250000000000000000),
    (274309106775808904811 / 2000000000000000000000),
    (409416577277534186283 / 10000000000000000000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (7420675537359 / 10000000000000100000000),
    (1752814738997 / 2500000000000025000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (1310133060389 / 2000000000000020000000),
    (1189866939611 / 1250000000000012500000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    (3735294117647 / 10000000000000),
    0,
    (-17014705882353 / 25000000000000),
    (30705882352941 / 100000000000000),
    (3 / 4),
    0,
    (27 / 500),
    (9 / 250),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-89999999999999 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (213117640780524283841782057544612808236585984541 / 344827586206900000000000000000000000000000000000)
  upper := (60382621176470661 / 97700000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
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
    (24483333542459601157659647461344559 / 56666666666697000000000000)]
  mass := ![
    (128364933469815999 / 9900990099010000000),
    (635490871289645679 / 6188118811881250000),
    (1758559847070836997 / 99009900990100000000),
    (361249921127104713 / 4950495049505000000),
    (3606537991450461309 / 24752475247525000000),
    (1013407369498599471 / 49504950495050000000),
    (15128724301798894083 / 99009900990100000000),
    (403428487919180427 / 1707067258450000000),
    (6286086946191605157 / 99009900990100000000),
    (4327052050738389951 / 24752475247525000000),
    (1285987979949 / 10000000000000100000000),
    (554943180327 / 500000000000005000000),
    (3633572159673 / 10000000000000100000000),
    (78530335651 / 172413793103450000000),
    (2865916069601 / 5000000000000050000000),
    (7420675537359 / 10000000000000100000000),
    (1752814738997 / 2500000000000025000000),
    (5220061412487 / 10000000000000100000000),
    (92758444217 / 156250000000001562500),
    (1310133060389 / 2000000000000020000000),
    (1189866939611 / 1250000000000012500000),
    (11719549641761 / 10000000000000100000000),
    (4657113613101 / 5000000000000050000000),
    (2131013306039 / 2000000000000020000000),
    (174002047083 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-3 / 5), 0, Sum.elim ![
    0,
    0,
    (9705882352941 / 100000000000000),
    0,
    (-73117647058823 / 100000000000000),
    (103645168067227 / 50000000000000),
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
    (-123271428571429 / 100000000000000),
    0,
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-293932942416231736440226634453895909 / 500000000000005000000000000000000000)
  upper := (-574344969327730649 / 977000000000000000)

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
    upper.upper + lower.upper = (29481242436975961 / 977000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((571939651867411203 / 977000000000000000), (1208344869841352011 / 1954000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((571939651867411203 / 977000000000000000) : ℚ) : ℝ) (((1208344869841352011 / 1954000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row11.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row11
