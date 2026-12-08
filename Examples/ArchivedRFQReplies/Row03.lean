import Examples.ArchivedRFQRanking.Row03
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 3. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row03

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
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
    (93 / 20),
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
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (464666665133480664626993694975233383581 / 389247311822644000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (342862901830270947411 / 10000000000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (262189277870207195079 / 10000000000000000000000),
    (60505217970047814249 / 2000000000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (282357683860323133161 / 10000000000000000000000),
    (1613472479201375046639 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (87228355906816432209 / 500000000000000000000),
    (28437452445925472697 / 200000000000000000000),
    (1367922136272878500479 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (11723472243024381071257172462675676901 / 10625000000000106250000000000000000000)
  upper := (14588964705882915871 / 13222000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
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
    (6983333294669910712585563 / 3892473118226440)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (820765544605215759 / 19801980198020000000),
    (199687188019959783 / 12376237623762500000),
    (2196559068219557613 / 99009900990100000000),
    (3394682196339316311 / 99009900990100000000),
    (199687188019959783 / 99009900990100000000),
    (1797184692179638047 / 49504950495050000000),
    (199687188019959783 / 3414134516900000000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 6188118811881250000),
    (2795620632280427061 / 99009900990100000000),
    (15974975041597772739 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (23962462562396164059 / 99009900990100000000),
    (698905158069364191 / 49504950495050000000),
    (16891040016641083293 / 99009900990100000000),
    (21146873211303543 / 792079207920800000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-46728508042979329653859 / 42500000000000425000000)
  upper := (-43612541176455802801 / 39666000000000000000)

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
    upper.upper + lower.upper = (38588235298236203 / 9916500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((18535329999999987131 / 16858050000000000000), (43766894117647205279 / 39666000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((18535329999999987131 / 16858050000000000000) : ℚ) : ℝ) (((43766894117647205279 / 39666000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (1063127314653465803418622809 / 132894268290422633142068360)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (4195991040573752541 / 99009900990100000000),
    (599061564059879349 / 19801980198020000000),
    (599061564059879349 / 12376237623762500000),
    (5391554076538914141 / 99009900990100000000),
    (387393144758741781 / 3960396039604000000),
    (13578728785358255343 / 49504950495050000000),
    (6589677204658672839 / 49504950495050000000),
    (5491397670548398983 / 49504950495050000000),
    (339468219634030641 / 4950495049505000000),
    (2806021006655631237 / 24752475247525000000),
    (2319699500831717631 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (38707136103952667335160418033993079 / 35066006600661117986798679875000000)
  upper := (2189238823529416861 / 1983300000000000000)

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
    (30833964897195008364595506351 / 3853933780422256361119982440)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (4195991040573752541 / 99009900990100000000),
    (873631447587447813 / 24752475247525000000),
    (199687188019959783 / 6188118811881250000),
    (3145073211314614107 / 24752475247525000000),
    (2196559068219557613 / 49504950495050000000),
    (25559960066555842323 / 99009900990100000000),
    (748826955075096711 / 24752475247525000000),
    (2845542429284179383 / 12376237623762500000),
    (892872140183159697 / 6188118811881250000),
    (1049688985024892223 / 19801980198020000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-2656546852771304425224182252345143 / 2418345282804215033572322750000000)
  upper := (-43573011764700810529 / 39666000000000000000)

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
    upper.upper + lower.upper = (211764705887526691 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((1543210833333332703 / 1404837500000000000), (729746274509805469 / 661100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1543210833333332703 / 1404837500000000000) : ℚ) : ℝ) (((729746274509805469 / 661100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (31450572672958294472515695783 / 3931791028511516237645270440)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (15670867125109509 / 2020202020202000000),
    (6994430360173877517 / 101010101010100000000),
    (4006518361652997801 / 50505050505050000000),
    (2240933998890659787 / 101010101010100000000),
    (10389784903947604467 / 50505050505050000000),
    (3531168725525686129 / 101010101010100000000),
    (18810264172506447303 / 50505050505050000000),
    (969665510528597323 / 6313131313131250000),
    (1307317604182379383 / 25252525252525000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1294139397301 / 3333333333333400000000),
    (67228020639 / 166666666666670000000),
    (1552967276761 / 2000000000000040000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (78945941030467202397169442040496063 / 71548821548822264309764309750000000)
  upper := (729448235294121087 / 661100000000000000)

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
    (30828728461603808259866794527 / 3853933780422256361119982440)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (701465250223961289 / 99009900990100000000),
    (1397810316139718481 / 19801980198020000000),
    (237558896092727847 / 3414134516900000000),
    (93852978369390999 / 1980198019802000000),
    (8586549084858270669 / 49504950495050000000),
    (2096715474210072771 / 49504950495050000000),
    (5803408901830266837 / 12376237623762500000),
    (898592346090314073 / 99009900990100000000),
    (964114704658852857 / 24752475247525000000),
    (6891704076539394189 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1294139397301 / 3333333333333400000000),
    (67228020639 / 166666666666670000000),
    (1552967276761 / 2000000000000040000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-2409679663932564161717194124749501 / 2191625412541319874174917492187500)
  upper := (-1853532999999998521 / 1685805000000000000)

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
    upper.upper + lower.upper = (131200000000205017 / 33716100000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((43612541176468939363 / 39666000000000000000), (729448235294119603 / 661100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((43612541176468939363 / 39666000000000000000) : ℚ) : ℝ) (((729448235294119603 / 661100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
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
    (93 / 20),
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
    (93 / 20),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (97 / 20),
    (49 / 10),
    (464666665133480664626993694975233383581 / 389247311822644000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (342862901830270947411 / 10000000000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (262189277870207195079 / 10000000000000000000000),
    (60505217970047814249 / 2000000000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (282357683860323133161 / 10000000000000000000000),
    (1613472479201375046639 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (87228355906816432209 / 500000000000000000000),
    (28437452445925472697 / 200000000000000000000),
    (1367922136272878500479 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (11723472243024381071257172462675676901 / 10625000000000106250000000000000000000)
  upper := (14588964705882915871 / 13222000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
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
    (6983333294669910712585563 / 3892473118226440)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (820765544605215759 / 19801980198020000000),
    (199687188019959783 / 12376237623762500000),
    (2196559068219557613 / 99009900990100000000),
    (3394682196339316311 / 99009900990100000000),
    (199687188019959783 / 99009900990100000000),
    (1797184692179638047 / 49504950495050000000),
    (199687188019959783 / 3414134516900000000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 6188118811881250000),
    (2795620632280427061 / 99009900990100000000),
    (15974975041597772739 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (23962462562396164059 / 99009900990100000000),
    (698905158069364191 / 49504950495050000000),
    (16891040016641083293 / 99009900990100000000),
    (21146873211303543 / 792079207920800000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-46728508042979329653859 / 42500000000000425000000)
  upper := (-43612541176455802801 / 39666000000000000000)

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
    upper.upper + lower.upper = (38588235298236203 / 9916500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((14041916666666661 / 12771250000000000), (729448235294119311 / 661100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((14041916666666661 / 12771250000000000) : ℚ) : ℝ) (((729448235294119311 / 661100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (1063127314653465803418622809 / 132894268290422633142068360)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (4195991040573752541 / 99009900990100000000),
    (599061564059879349 / 19801980198020000000),
    (599061564059879349 / 12376237623762500000),
    (5391554076538914141 / 99009900990100000000),
    (387393144758741781 / 3960396039604000000),
    (13578728785358255343 / 49504950495050000000),
    (6589677204658672839 / 49504950495050000000),
    (5491397670548398983 / 49504950495050000000),
    (339468219634030641 / 4950495049505000000),
    (2806021006655631237 / 24752475247525000000),
    (2319699500831717631 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (38707136103952667335160418033993079 / 35066006600661117986798679875000000)
  upper := (2189238823529416861 / 1983300000000000000)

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
    (30833964897195008364595506351 / 3853933780422256361119982440)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (4195991040573752541 / 99009900990100000000),
    (873631447587447813 / 24752475247525000000),
    (199687188019959783 / 6188118811881250000),
    (3145073211314614107 / 24752475247525000000),
    (2196559068219557613 / 49504950495050000000),
    (25559960066555842323 / 99009900990100000000),
    (748826955075096711 / 24752475247525000000),
    (2845542429284179383 / 12376237623762500000),
    (892872140183159697 / 6188118811881250000),
    (1049688985024892223 / 19801980198020000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-2656546852771304425224182252345143 / 2418345282804215033572322750000000)
  upper := (-43573011764700810529 / 39666000000000000000)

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
    upper.upper + lower.upper = (211764705887526691 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((1543210833333332703 / 1404837500000000000), (1592173689839633 / 1442400000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1543210833333332703 / 1404837500000000000) : ℚ) : ℝ) (((1592173689839633 / 1442400000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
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
    (31450572672958294472515695783 / 3931791028511516237645270440)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (15670867125109509 / 2020202020202000000),
    (6994430360173877517 / 101010101010100000000),
    (4006518361652997801 / 50505050505050000000),
    (2240933998890659787 / 101010101010100000000),
    (10389784903947604467 / 50505050505050000000),
    (3531168725525686129 / 101010101010100000000),
    (18810264172506447303 / 50505050505050000000),
    (969665510528597323 / 6313131313131250000),
    (1307317604182379383 / 25252525252525000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1294139397301 / 3333333333333400000000),
    (67228020639 / 166666666666670000000),
    (1552967276761 / 2000000000000040000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
    (47058823529413 / 100000000000000),
    0,
    0,
    0,
    (-47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (78945941030467202397169442040496063 / 71548821548822264309764309750000000)
  upper := (729448235294121087 / 661100000000000000)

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
    (30828728461603808259866794527 / 3853933780422256361119982440)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (701465250223961289 / 99009900990100000000),
    (1397810316139718481 / 19801980198020000000),
    (237558896092727847 / 3414134516900000000),
    (93852978369390999 / 1980198019802000000),
    (8586549084858270669 / 49504950495050000000),
    (2096715474210072771 / 49504950495050000000),
    (5803408901830266837 / 12376237623762500000),
    (898592346090314073 / 99009900990100000000),
    (964114704658852857 / 24752475247525000000),
    (6891704076539394189 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1294139397301 / 3333333333333400000000),
    (67228020639 / 166666666666670000000),
    (1552967276761 / 2000000000000040000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (15630514798567 / 10000000000000200000000),
    (1573135682953 / 2000000000000040000000),
    (2218524681087 / 3333333333333400000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-2409679663932564161717194124749501 / 2191625412541319874174917492187500)
  upper := (-1853532999999998521 / 1685805000000000000)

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
    upper.upper + lower.upper = (131200000000205017 / 33716100000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((174450164705882017 / 158664000000000000), (43766894117647571 / 39666000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((174450164705882017 / 158664000000000000) : ℚ) : ℝ) (((43766894117647571 / 39666000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.chosen strikes bid ask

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
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (19 / 4),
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
    (1556760957313290597717100022829 / 194623655911322000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 2500000000000000000000),
    (60505217970047814249 / 10000000000000000000000),
    (423536525790334699743 / 10000000000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (262189277870207195079 / 10000000000000000000000),
    (60505217970047814249 / 10000000000000000000000),
    (60505217970047814249 / 500000000000000000000),
    (332778698835312978369 / 5000000000000000000000),
    (221852465890175318913 / 5000000000000000000000),
    (1815156539101534427469 / 10000000000000000000000),
    (747911722129782703911 / 2500000000000000000000),
    (74707137188028620649 / 2500000000000000000000),
    (134498057445919412091 / 2500000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (440268391046543372894650727125193460357 / 410000000000004100000000000000000000000)
  upper := (7099059349593502011 / 6611000000000000000)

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
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (19 / 4),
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
    (3126855247826580865434203345653366666713 / 389247311822644000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 2500000000000000000000),
    (20168405990015938083 / 1250000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (60505217970047814249 / 5000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (20168405990015938083 / 2000000000000000000000),
    (423536525790334699743 / 10000000000000000000000),
    (20168405990015938083 / 200000000000000000000),
    (332778698835312978369 / 5000000000000000000000),
    (221852465890175318913 / 5000000000000000000000),
    (1815156539101534427469 / 10000000000000000000000),
    (747911722129782703911 / 2500000000000000000000),
    (74707137188028620649 / 2500000000000000000000),
    (134498057445919412091 / 2500000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-217628271079012181081268170967793662051 / 205000000000002050000000000000000000000)
  upper := (-8421895609756081639 / 7933200000000000000)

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
    upper.upper + lower.upper = (484878048780603871 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (15566485703094562165932300340677 / 1946236559113220000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (517138615128613797 / 12500000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (584883773710462204407 / 10000000000000000000000),
    (191599856905101411789 / 10000000000000000000000),
    (463873337770366575909 / 10000000000000000000000),
    (1731121514143084685457 / 10000000000000000000000),
    (400006718802032771979 / 5000000000000000000000),
    (4260449712853602445419 / 10000000000000000000000),
    (47005779038842204911 / 312500000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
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
  lower := (220816391850509204624859639686512786743 / 205000000000002050000000000000000000000)
  upper := (24276338691796009 / 22537500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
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
    (78478386536791009501463989985307122222751 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (517138615128613797 / 12500000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (342862901830270947411 / 5000000000000000000000),
    (20168405990015938083 / 5000000000000000000000),
    (128573588186364105279 / 2500000000000000000000),
    (949595782029942084741 / 5000000000000000000000),
    (265550678868593184759 / 5000000000000000000000),
    (2193251125145588529219 / 5000000000000000000000),
    (1478974421755355634549 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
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
  lower := (-43379567727339735593857540316327617269 / 41000000000000410000000000000000000000)
  upper := (-279787631436302701 / 264440000000000000)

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
    upper.upper + lower.upper = (75821138211557069 / 3966600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (6172291236807143565062466481 / 770786756084451272223996488)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (18370661277679524 / 386757425742578125),
    (199687188019959783 / 49504950495050000000),
    (591745438637001 / 53345851826562500),
    (599061564059879349 / 49504950495050000000),
    (4592805324459075009 / 49504950495050000000),
    (20567780366055857649 / 99009900990100000000),
    (4492961730449590167 / 99009900990100000000),
    (42182670424293093519 / 99009900990100000000),
    (465403752859823811 / 3094059405940625000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (273287613676376432906919176697249253 / 253712871287136324257425742625000000)
  upper := (24276338691796009 / 22537500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (19 / 4),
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
    (388880922208813258893684872396976457651 / 48174172255278204513999780500000000000)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (18370661277679524 / 386757425742578125),
    (199687188019959783 / 49504950495050000000),
    (1397810316139718481 / 99009900990100000000),
    (199687188019959783 / 12376237623762500000),
    (3394682196339316311 / 49504950495050000000),
    (339468219634030641 / 19801980198020000000),
    (9401938435940020641 / 49504950495050000000),
    (2629214642263298859 / 49504950495050000000),
    (43430715349416604539 / 99009900990100000000),
    (3660827776622414937 / 24752475247525000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-1073751676419315950236060983001128691 / 1014851485148545297029702970500000000)
  upper := (-279787631436302701 / 264440000000000000)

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
    upper.upper + lower.upper = (75821138211557069 / 3966600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.chosen strikes bid ask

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
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (19 / 4),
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
    (1556760957313290597717100022829 / 194623655911322000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 2500000000000000000000),
    (60505217970047814249 / 10000000000000000000000),
    (423536525790334699743 / 10000000000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (262189277870207195079 / 10000000000000000000000),
    (60505217970047814249 / 10000000000000000000000),
    (60505217970047814249 / 500000000000000000000),
    (332778698835312978369 / 5000000000000000000000),
    (221852465890175318913 / 5000000000000000000000),
    (1815156539101534427469 / 10000000000000000000000),
    (747911722129782703911 / 2500000000000000000000),
    (74707137188028620649 / 2500000000000000000000),
    (134498057445919412091 / 2500000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (440268391046543372894650727125193460357 / 410000000000004100000000000000000000000)
  upper := (7099059349593502011 / 6611000000000000000)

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
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (19 / 4),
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
    (3126855247826580865434203345653366666713 / 389247311822644000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 2500000000000000000000),
    (20168405990015938083 / 1250000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (60505217970047814249 / 5000000000000000000000),
    (262189277870207195079 / 5000000000000000000000),
    (20168405990015938083 / 2000000000000000000000),
    (423536525790334699743 / 10000000000000000000000),
    (20168405990015938083 / 200000000000000000000),
    (332778698835312978369 / 5000000000000000000000),
    (221852465890175318913 / 5000000000000000000000),
    (1815156539101534427469 / 10000000000000000000000),
    (747911722129782703911 / 2500000000000000000000),
    (74707137188028620649 / 2500000000000000000000),
    (134498057445919412091 / 2500000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (-217628271079012181081268170967793662051 / 205000000000002050000000000000000000000)
  upper := (-8421895609756081639 / 7933200000000000000)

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
    upper.upper + lower.upper = (484878048780603871 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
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
    (15566485703094562165932300340677 / 1946236559113220000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (517138615128613797 / 12500000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (584883773710462204407 / 10000000000000000000000),
    (191599856905101411789 / 10000000000000000000000),
    (463873337770366575909 / 10000000000000000000000),
    (1731121514143084685457 / 10000000000000000000000),
    (400006718802032771979 / 5000000000000000000000),
    (4260449712853602445419 / 10000000000000000000000),
    (47005779038842204911 / 312500000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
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
  lower := (220816391850509204624859639686512786743 / 205000000000002050000000000000000000000)
  upper := (24276338691796009 / 22537500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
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
    (78478386536791009501463989985307122222751 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (517138615128613797 / 12500000000000000000),
    (20168405990015938083 / 10000000000000000000000),
    (342862901830270947411 / 5000000000000000000000),
    (20168405990015938083 / 5000000000000000000000),
    (128573588186364105279 / 2500000000000000000000),
    (949595782029942084741 / 5000000000000000000000),
    (265550678868593184759 / 5000000000000000000000),
    (2193251125145588529219 / 5000000000000000000000),
    (1478974421755355634549 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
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
  lower := (-43379567727339735593857540316327617269 / 41000000000000410000000000000000000000)
  upper := (-279787631436302701 / 264440000000000000)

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
    upper.upper + lower.upper = (75821138211557069 / 3966600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (19 / 4),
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
    (6172291236807143565062466481 / 770786756084451272223996488)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (18370661277679524 / 386757425742578125),
    (199687188019959783 / 49504950495050000000),
    (591745438637001 / 53345851826562500),
    (599061564059879349 / 49504950495050000000),
    (4592805324459075009 / 49504950495050000000),
    (20567780366055857649 / 99009900990100000000),
    (4492961730449590167 / 99009900990100000000),
    (42182670424293093519 / 99009900990100000000),
    (465403752859823811 / 3094059405940625000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (273287613676376432906919176697249253 / 253712871287136324257425742625000000)
  upper := (24276338691796009 / 22537500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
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
    (19 / 4),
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
    (388880922208813258893684872396976457651 / 48174172255278204513999780500000000000)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (18370661277679524 / 386757425742578125),
    (199687188019959783 / 49504950495050000000),
    (1397810316139718481 / 99009900990100000000),
    (199687188019959783 / 12376237623762500000),
    (3394682196339316311 / 49504950495050000000),
    (339468219634030641 / 19801980198020000000),
    (9401938435940020641 / 49504950495050000000),
    (2629214642263298859 / 49504950495050000000),
    (43430715349416604539 / 99009900990100000000),
    (3660827776622414937 / 24752475247525000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-1073751676419315950236060983001128691 / 1014851485148545297029702970500000000)
  upper := (-279787631436302701 / 264440000000000000)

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
    upper.upper + lower.upper = (75821138211557069 / 3966600000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((279787631436302701 / 264440000000000000), (24276338691796009 / 22537500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((279787631436302701 / 264440000000000000) : ℚ) : ℝ) (((24276338691796009 / 22537500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (17 / 4),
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
    (1577520063439032237366672993 / 194623655911322000000000000)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (3497085882503398251 / 99009900990100000000),
    (2196559068219557613 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 49504950495050000000),
    (4492961730449590167 / 49504950495050000000),
    (199687188019959783 / 49504950495050000000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 6188118811881250000),
    (2795620632280427061 / 99009900990100000000),
    (15974975041597772739 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (30826709650581415263 / 99009900990100000000),
    (27047473611703479 / 386757425742578125),
    (3571904575705706361 / 49504950495050000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (5541899848907166283467 / 62500000000000625000000)
  upper := (3517200000000056233 / 39666000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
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
    (78150546622063348905604530229608947619651 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (141178841930111566581 / 10000000000000000000000),
    (60505217970047814249 / 5000000000000000000000),
    (468195139053948562641 / 5000000000000000000000),
    (95439778345602207 / 6250000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (282357683860323133161 / 10000000000000000000000),
    (1613472479201375046639 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (1680700499168094840249 / 10000000000000000000000),
    (1822551621297783604767 / 10000000000000000000000),
    (1031109756239602334493 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-137142857142859 / 50000000000000),
    (171428571428573 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (20571428571429 / 20000000000000),
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-125224194214732563908621915880655617 / 3125000000000031250000000000000000000)
  upper := (-1589485714285698847 / 39666000000000000000)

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
    upper.upper + lower.upper = (321285714285726231 / 6611000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (309406133703190273131685189673169449454926941 / 24087086127639102256999890250000000000)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (701465250223961289 / 99009900990100000000),
    (1397810316139718481 / 19801980198020000000),
    (199687188019959783 / 6188118811881250000),
    (12779980033278416211 / 99009900990100000000),
    (8187174708818351103 / 99009900990100000000),
    (684641787497146413 / 49504950495050000000),
    (14833905395770845549 / 99009900990100000000),
    (10626211076776502031 / 24752475247525000000),
    (4076114725457664219 / 49504950495050000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (3579892099027 / 5000000000000100000000),
    (873964268307 / 1666666666666700000000),
    (3176523975193 / 2500000000000050000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (7967518848024848030558678432622397 / 82508250825084983498349835000000000)
  upper := (638400000000001291 / 6611000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (125000076932628300226672517316242922217080950953 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (70847990272620090189 / 10000000000000000000000),
    (141178841930111566581 / 2000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (1022826303779436859923 / 10000000000000000000000),
    (126772837651571610807 / 10000000000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (414892923223170726279 / 5000000000000000000000),
    (518616154029138407847 / 10000000000000000000000),
    (916221872117881187199 / 2000000000000000000000),
    (411687587271224086119 / 5000000000000000000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (3579892099027 / 5000000000000100000000),
    (873964268307 / 1666666666666700000000),
    (3176523975193 / 2500000000000050000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-30540729651700520452918911954124799 / 1041666666666687500000000000000000000)
  upper := (-5814857142857049571 / 198330000000000000000)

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
    upper.upper + lower.upper = (1212467532467544469 / 18030000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.chosen strikes bid ask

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
    (27970296907213784169146797580973080583996809701 / 19269668902111281805599912200000000000)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (4503202099065998361 / 99009900990100000000),
    (199687188019959783 / 3094059405940625000),
    (4492961730449590167 / 49504950495050000000),
    (199687188019959783 / 1237623762376250000),
    (2223184026622614957 / 19801980198020000000),
    (8719673876871577191 / 19801980198020000000),
    (4193430948421135641 / 99009900990100000000),
    (3958798502494192797 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (1134472848283 / 5000000000000100000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (5344627640801 / 5000000000000100000000),
    (9277466848183 / 10000000000000200000000),
    (2092472142389 / 1250000000000025000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (79675188480247490206596685296521 / 825082508250849834983498350000000)
  upper := (638400000000001291 / 6611000000000000000)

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
    (14124999937022331399164368305778225037597080950953 / 9731182795566100000000000000000000000000)]
  mass := ![
    (2921833175481667953 / 1000000000000000000000),
    (454823412005665834461 / 10000000000000000000000),
    (20168405990015938083 / 312500000000000000000),
    (1022826303779436859923 / 10000000000000000000000),
    (1221629162823808249599 / 10000000000000000000000),
    (538784560019054345931 / 10000000000000000000000),
    (751273123128168693591 / 10000000000000000000000),
    (4512680840266091146071 / 10000000000000000000000),
    (423536525790534699741 / 10000000000000000000000),
    (399838648751913472497 / 10000000000000000000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (1134472848283 / 5000000000000100000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (5344627640801 / 5000000000000100000000),
    (9277466848183 / 10000000000000200000000),
    (2092472142389 / 1250000000000025000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-125584344622962889736495971031289121 / 4166666666666750000000000000000000000)
  upper := (-597771428571422467 / 19833000000000000000)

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
    upper.upper + lower.upper = (658714285714290703 / 9916500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (423 / 100),
    (17 / 4),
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
    (1577520063439032237366672993 / 194623655911322000000000000)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (3497085882503398251 / 99009900990100000000),
    (2196559068219557613 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 49504950495050000000),
    (4492961730449590167 / 49504950495050000000),
    (199687188019959783 / 49504950495050000000),
    (1397810316139718481 / 99009900990100000000),
    (599061564059879349 / 6188118811881250000),
    (2795620632280427061 / 99009900990100000000),
    (15974975041597772739 / 99009900990100000000),
    (199687188019959783 / 6188118811881250000),
    (30826709650581415263 / 99009900990100000000),
    (27047473611703479 / 386757425742578125),
    (3571904575705706361 / 49504950495050000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    (30000000000001 / 50000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    (-210000000000001 / 100000000000000),
    (3 / 2),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (5541899848907166283467 / 62500000000000625000000)
  upper := (3517200000000056233 / 39666000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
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
    (78150546622063348905604530229608947619651 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (353205674132843223351 / 10000000000000000000000),
    (221852465890175318913 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (141178841930111566581 / 10000000000000000000000),
    (60505217970047814249 / 5000000000000000000000),
    (468195139053948562641 / 5000000000000000000000),
    (95439778345602207 / 6250000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (282357683860323133161 / 10000000000000000000000),
    (1613472479201375046639 / 10000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (1680700499168094840249 / 10000000000000000000000),
    (1822551621297783604767 / 10000000000000000000000),
    (1031109756239602334493 / 10000000000000000000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(1 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (-137142857142859 / 50000000000000),
    (171428571428573 / 100000000000000),
    0,
    (240000000000001 / 100000000000000),
    0,
    0,
    0,
    0] ![
    0,
    0,
    (20571428571429 / 20000000000000),
    0,
    0,
    0,
    (-240000000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-125224194214732563908621915880655617 / 3125000000000031250000000000000000000)
  upper := (-1589485714285698847 / 39666000000000000000)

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
    upper.upper + lower.upper = (321285714285726231 / 6611000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (4569999999999 / 1000000000000),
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
    (309406133703190273131685189673169449454926941 / 24087086127639102256999890250000000000)]
  mass := ![
    (5120184308204097 / 1707067258450000000),
    (701465250223961289 / 99009900990100000000),
    (1397810316139718481 / 19801980198020000000),
    (199687188019959783 / 6188118811881250000),
    (12779980033278416211 / 99009900990100000000),
    (8187174708818351103 / 99009900990100000000),
    (684641787497146413 / 49504950495050000000),
    (14833905395770845549 / 99009900990100000000),
    (10626211076776502031 / 24752475247525000000),
    (4076114725457664219 / 49504950495050000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (3579892099027 / 5000000000000100000000),
    (873964268307 / 1666666666666700000000),
    (3176523975193 / 2500000000000050000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (7967518848024848030558678432622397 / 82508250825084983498349835000000000)
  upper := (638400000000001291 / 6611000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (41 / 10),
    (4229999999999 / 1000000000000),
    (43 / 10),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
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
    (125000076932628300226672517316242922217080950953 / 9731182795566100000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (70847990272620090189 / 10000000000000000000000),
    (141178841930111566581 / 2000000000000000000000),
    (20168405990015938083 / 625000000000000000000),
    (1022826303779436859923 / 10000000000000000000000),
    (126772837651571610807 / 10000000000000000000000),
    (60505217970047814249 / 625000000000000000000),
    (414892923223170726279 / 5000000000000000000000),
    (518616154029138407847 / 10000000000000000000000),
    (916221872117881187199 / 2000000000000000000000),
    (411687587271224086119 / 5000000000000000000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (3579892099027 / 5000000000000100000000),
    (873964268307 / 1666666666666700000000),
    (3176523975193 / 2500000000000050000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-30540729651700520452918911954124799 / 1041666666666687500000000000000000000)
  upper := (-5814857142857049571 / 198330000000000000000)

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
    upper.upper + lower.upper = (1212467532467544469 / 18030000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.chosen strikes bid ask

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
    (27970296907213784169146797580973080583996809701 / 19269668902111281805599912200000000000)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (4503202099065998361 / 99009900990100000000),
    (199687188019959783 / 3094059405940625000),
    (4492961730449590167 / 49504950495050000000),
    (199687188019959783 / 1237623762376250000),
    (2223184026622614957 / 19801980198020000000),
    (8719673876871577191 / 19801980198020000000),
    (4193430948421135641 / 99009900990100000000),
    (3958798502494192797 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (1134472848283 / 5000000000000100000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (5344627640801 / 5000000000000100000000),
    (9277466848183 / 10000000000000200000000),
    (2092472142389 / 1250000000000025000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (79675188480247490206596685296521 / 825082508250849834983498350000000)
  upper := (638400000000001291 / 6611000000000000000)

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
    (14124999937022331399164368305778225037597080950953 / 9731182795566100000000000000000000000000)]
  mass := ![
    (2921833175481667953 / 1000000000000000000000),
    (454823412005665834461 / 10000000000000000000000),
    (20168405990015938083 / 312500000000000000000),
    (1022826303779436859923 / 10000000000000000000000),
    (1221629162823808249599 / 10000000000000000000000),
    (538784560019054345931 / 10000000000000000000000),
    (751273123128168693591 / 10000000000000000000000),
    (4512680840266091146071 / 10000000000000000000000),
    (423536525790534699741 / 10000000000000000000000),
    (399838648751913472497 / 10000000000000000000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (1134472848283 / 5000000000000100000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (5344627640801 / 5000000000000100000000),
    (9277466848183 / 10000000000000200000000),
    (2092472142389 / 1250000000000025000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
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
  lower := (-125584344622962889736495971031289121 / 4166666666666750000000000000000000000)
  upper := (-597771428571422467 / 19833000000000000000)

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
    upper.upper + lower.upper = (658714285714290703 / 9916500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((5814857142857049571 / 198330000000000000000), (638400000000001291 / 6611000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5814857142857049571 / 198330000000000000000) : ℚ) : ℝ) (((638400000000001291 / 6611000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (179536101549117102536658872952787381845330976411 / 196589551425575811882263522000000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (3567734082149931549 / 101010101010100000000),
    (2240933998890659787 / 101010101010100000000),
    (203721272626423617 / 25252525252525000000),
    (611163817879270851 / 101010101010100000000),
    (611163817879270851 / 20202020202020000000),
    (3870704179902048723 / 101010101010100000000),
    (2451021561286753839 / 25252525252525000000),
    (4265414145615555087 / 50505050505050000000),
    (2852097816770940739 / 101010101010100000000),
    (20372127262643371801 / 101010101010100000000),
    (3463261634649201489 / 101010101010100000000),
    (203721272626423617 / 12626262626262500000),
    (36273704375983154633 / 101010101010100000000),
    (905003459021682491 / 25252525252525000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-329 / 500),
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (68800000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (633309344985133507786905234009511304723790346209 / 1010101010101010101010101010000000000000000000000)
  upper := (155435250000000409 / 247912500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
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
    (35907220313445085199884244408402481893402207263 / 39317910285115162376452704400000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (3567734082149931549 / 101010101010100000000),
    (2240933998890659787 / 101010101010100000000),
    (203721272626423617 / 25252525252525000000),
    (611163817879270851 / 101010101010100000000),
    (4278146725154895957 / 101010101010100000000),
    (1426048908384965319 / 101010101010100000000),
    (611163817879270851 / 50505050505050000000),
    (716207599077317877 / 6313131313131250000),
    (4227216406997532477 / 101010101010100000000),
    (68755929511430597 / 1262626262626250000),
    (20372127262643371801 / 101010101010100000000),
    (3463261634649201489 / 101010101010100000000),
    (203721272626423617 / 12626262626262500000),
    (36273704375983154633 / 101010101010100000000),
    (905003459021682491 / 25252525252525000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-15711111111111 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (4488888888889 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-119626173761302066192755833392647704216196433197 / 202020202020202020202020202000000000000000000000)
  upper := (-11744102222222218667 / 19833000000000000000)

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
    upper.upper + lower.upper = (230239259259271351 / 6611000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((351851001443000717 / 601000000000000000), (2095041047619052061 / 3305500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((351851001443000717 / 601000000000000000) : ℚ) : ℝ) (((2095041047619052061 / 3305500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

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
    (8585858563975093519738164073339963215037085137 / 7863582057023032475290540880000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (5223622375036503 / 126262626262625000),
    (203721272626423617 / 101010101010100000000),
    (847626009320709519 / 12626262626262500000),
    (1251430674704885047 / 101010101010100000000),
    (7494032528757653761 / 50505050505050000000),
    (1623949573222120267 / 4040404040404000000),
    (3328660079520469579 / 25252525252525000000),
    (13212779681774222063 / 101010101010100000000),
    (6177847592396270933 / 101010101010100000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(300000000000001 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (21428571428571 / 100000000000000),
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
  lower := (25608265951005761450058015300220950604199082403 / 40404040404040404040404040400000000000000000000)
  upper := (2095041047619052061 / 3305500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (58563491796204746036156658906350583 / 38924731182264400000000000)]
  mass := ![
    (294410597722230627 / 99009900990100000000),
    (4298394726737834481 / 99009900990100000000),
    (3394682196339316311 / 49504950495050000000),
    (199687188019959783 / 49504950495050000000),
    (898592346090314073 / 99009900990100000000),
    (15475757071546388133 / 99009900990100000000),
    (16331559305919058773 / 49504950495050000000),
    (4317641133824578329 / 12376237623762500000),
    (3649758806750926419 / 99009900990100000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (1134472848283 / 5000000000000050000000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (15327988705693 / 10000000000000100000000),
    (21378510563203 / 10000000000000100000000),
    (19563354005949 / 10000000000000100000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-599999999999997 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-16923809523809 / 100000000000000),
    (20130158730159 / 100000000000000),
    0,
    (-12825396825397 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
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
  lower := (-117088519659179476293434865600084277 / 200000000000002000000000000000000000)
  upper := (-351851001443000717 / 601000000000000000)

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
    upper.upper + lower.upper = (63944215873019247 / 1322200000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((145138538095237693 / 247912500000000000), (2095041047619052061 / 3305500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((145138538095237693 / 247912500000000000) : ℚ) : ℝ) (((2095041047619052061 / 3305500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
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
    (208754238689725513780935554190305398037085137 / 3931791028511516237645270440000000000)]
  mass := ![
    (300358286565103973 / 101010101010100000000),
    (4385230983843649319 / 101010101010100000000),
    (2240933998890659787 / 101010101010100000000),
    (611163817879270851 / 25252525252525000000),
    (974951804712098017 / 50505050505050000000),
    (698472934719310987 / 50505050505050000000),
    (7494032528757653761 / 50505050505050000000),
    (1623949573222120267 / 4040404040404000000),
    (3328660079520469579 / 25252525252525000000),
    (6606389840886605981 / 50505050505050000000),
    (6177847592396270933 / 101010101010100000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(300000000000001 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (21428571428571 / 100000000000000),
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
  lower := (4268044325167660464207210832056688852066360801 / 6734006734006801346801346800000000000000000000)
  upper := (2095041047619052061 / 3305500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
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
    (16927549886168688914938701054064687334494122283 / 19269668902111281805599912200000000000)]
  mass := ![
    (28929041341402653 / 9900990099010000000),
    (4503202099065998361 / 99009900990100000000),
    (199687188019959783 / 9900990099010000000),
    (599061564059879349 / 24752475247525000000),
    (2595933444259477179 / 99009900990100000000),
    (898592346090314073 / 99009900990100000000),
    (15475757071546388133 / 99009900990100000000),
    (16331559305919058773 / 49504950495050000000),
    (4317641133824578329 / 12376237623762500000),
    (3649758806750926419 / 99009900990100000000),
    (148030930061 / 5000000000000100000000),
    (1035246875513 / 2500000000000050000000),
    (907578278627 / 10000000000000200000000),
    (756315232189 / 5000000000000100000000),
    (756315232189 / 5000000000000100000000),
    (869762517017 / 2500000000000050000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (21378510563203 / 10000000000000200000000),
    (6521118001983 / 3333333333333400000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-599999999999997 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-16923809523809 / 100000000000000),
    (20130158730159 / 100000000000000),
    0,
    (-12825396825397 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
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
  lower := (-19321537897554755456077186534406668783285808859 / 33003300330033993399339934000000000000000000000)
  upper := (-351851001443000717 / 601000000000000000)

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
    upper.upper + lower.upper = (63944215873019247 / 1322200000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((351851001443000717 / 601000000000000000), (2095041047619052061 / 3305500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((351851001443000717 / 601000000000000000) : ℚ) : ℝ) (((2095041047619052061 / 3305500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 38) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (179536101549117102536658872952787381845330976411 / 196589551425575811882263522000000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (3567734082149931549 / 101010101010100000000),
    (2240933998890659787 / 101010101010100000000),
    (203721272626423617 / 25252525252525000000),
    (611163817879270851 / 101010101010100000000),
    (611163817879270851 / 20202020202020000000),
    (3870704179902048723 / 101010101010100000000),
    (2451021561286753839 / 25252525252525000000),
    (4265414145615555087 / 50505050505050000000),
    (2852097816770940739 / 101010101010100000000),
    (20372127262643371801 / 101010101010100000000),
    (3463261634649201489 / 101010101010100000000),
    (203721272626423617 / 12626262626262500000),
    (36273704375983154633 / 101010101010100000000),
    (905003459021682491 / 25252525252525000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 38) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
    0,
    (32499999999999 / 100000000000000),
    (13 / 8),
    (-329 / 500),
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    (-148000000000001 / 100000000000000),
    0,
    (-194999999999999 / 100000000000000),
    (68800000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (633309344985133507786905234009511304723790346209 / 1010101010101010101010101010000000000000000000000)
  upper := (155435250000000409 / 247912500000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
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
    (35907220313445085199884244408402481893402207263 / 39317910285115162376452704400000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (3567734082149931549 / 101010101010100000000),
    (2240933998890659787 / 101010101010100000000),
    (203721272626423617 / 25252525252525000000),
    (611163817879270851 / 101010101010100000000),
    (4278146725154895957 / 101010101010100000000),
    (1426048908384965319 / 101010101010100000000),
    (611163817879270851 / 50505050505050000000),
    (716207599077317877 / 6313131313131250000),
    (4227216406997532477 / 101010101010100000000),
    (68755929511430597 / 1262626262626250000),
    (20372127262643371801 / 101010101010100000000),
    (3463261634649201489 / 101010101010100000000),
    (203721272626423617 / 12626262626262500000),
    (36273704375983154633 / 101010101010100000000),
    (905003459021682491 / 25252525252525000000),
    (148030930061 / 5000000000000050000000),
    (1035246875513 / 2500000000000025000000),
    (907578278627 / 10000000000000100000000),
    (756315232189 / 5000000000000050000000),
    (756315232189 / 5000000000000050000000),
    (2218524681087 / 10000000000000100000000),
    (2521050773963 / 10000000000000100000000),
    (2621892804921 / 10000000000000100000000),
    (201684061917 / 500000000000005000000),
    (1285735894721 / 2500000000000025000000),
    (2621892804921 / 5000000000000050000000),
    (278184912989 / 344827586206900000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (10890939343519 / 10000000000000100000000),
    (10185045126807 / 10000000000000100000000),
    (1573135682953 / 2000000000000020000000),
    (4941259516967 / 10000000000000100000000),
    (3428629052589 / 10000000000000100000000),
    (1815156557253 / 10000000000000100000000),
    (1310946402459 / 10000000000000100000000),
    (742002169731 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
  hedge := ⟨(-599999999999999 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (42999999999999 / 100000000000000),
    0,
    (13 / 10),
    0,
    (-15711111111111 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
    0] ![
    0,
    0,
    (3 / 25),
    (-139999999999999 / 100000000000000),
    1,
    (-13 / 10),
    (4488888888889 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-119626173761302066192755833392647704216196433197 / 202020202020202020202020202000000000000000000000)
  upper := (-11744102222222218667 / 19833000000000000000)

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
    upper.upper + lower.upper = (230239259259271351 / 6611000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((1544509265608462997 / 2644400000000000000), (8356447322751326771 / 13222000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1544509265608462997 / 2644400000000000000) : ℚ) : ℝ) (((8356447322751326771 / 13222000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (4459999999999 / 1000000000000),
    (231 / 50),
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
    (209195542552055039984814378813770660995128367 / 153585587051231103033018376562500000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (4084313023452828953 / 101010101010100000000),
    (98222756445045153 / 25252525252525000000),
    (6737353516144645983 / 101010101010100000000),
    (1004054843659451463 / 101010101010100000000),
    (15642883433814598441 / 101010101010100000000),
    (55307142373191197 / 157828282828281250),
    (32878349832209427683 / 101010101010100000000),
    (457071310834337351 / 10101010101010000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (3983260222861 / 2500000000000050000000),
    (1815156557253 / 1666666666666700000000),
    (470596144473 / 333333333333340000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-31383928571429 / 25000000000000),
    0,
    (-7130357142857 / 25000000000000),
    0,
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    0,
    0,
    0,
    (51342857142857 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (166365128798972642669401572999941408228948591 / 263047138047140677609427609375000000000000000)
  upper := (25086907428571449793 / 39666000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (223 / 50),
    (4619999999999 / 1000000000000),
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
    (2928174589794522815489169436753107251378906350583 / 1946236559113220000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (423795095097949006641 / 10000000000000000000000),
    (141178841930111566581 / 2000000000000000000000),
    (242020871879791257 / 80000000000000000000),
    (90757826955121721373 / 10000000000000000000000),
    (1563051464226185201433 / 10000000000000000000000),
    (1649487489897824936073 / 5000000000000000000000),
    (436081754516282411229 / 1250000000000000000000),
    (368625639481843568319 / 10000000000000000000000),
    (148030930061 / 5000000000000100000000),
    (2297388320683 / 5000000000000100000000),
    (68068370897 / 250000000000005000000),
    (1411788433419 / 3333333333333400000000),
    (1966419603691 / 3333333333333400000000),
    (391267080119 / 400000000000008000000),
    (15327988705693 / 10000000000000200000000),
    (3983260222861 / 2500000000000050000000),
    (1815156557253 / 1666666666666700000000),
    (470596144473 / 333333333333340000000),
    (882367770887 / 833333333333350000000),
    (1394981428259 / 3333333333333400000000),
    (1397475370961 / 10000000000000200000000),
    (14719683551 / 5000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
  hedge := ⟨(-599999999999997 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-16923809523809 / 100000000000000),
    (20130158730159 / 100000000000000),
    0,
    (-12825396825397 / 50000000000000),
    0,
    (3361111111111 / 25000000000000),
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
  lower := (-1951475327653014447730417526472911331821866694759 / 3333333333333400000000000000000000000000000000000)
  upper := (-351851001443000717 / 601000000000000000)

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
    upper.upper + lower.upper = (1864741333333402471 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((579898632098764399 / 991650000000000000), (156818915079365219 / 247912500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((579898632098764399 / 991650000000000000) : ℚ) : ℝ) (((156818915079365219 / 247912500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (90 / 6611),
    (130 / 6611),
    (192 / 6611),
    (860 / 19833),
    (118 / 1803),
    (1970 / 19833),
    (3022 / 19833),
    (1484 / 6611),
    (2080 / 6611),
    (2720 / 6611)]
def ask : Fin 10 → ℚ := ![
    (92 / 6611),
    (398 / 19833),
    (196 / 6611),
    (292 / 6611),
    (1324 / 19833),
    (2008 / 19833),
    (3064 / 19833),
    (4600 / 19833),
    (2130 / 6611),
    (8318 / 19833)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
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
    (29620370231216433450793495948791630141907766664689 / 19462365591132200000000000000000000000000)]
  mass := ![
    (14997019838729800113 / 5000000000000000000000),
    (423795095097949006641 / 10000000000000000000000),
    (141178841930111566581 / 2000000000000000000000),
    (1080450320895496683 / 2500000000000000000000),
    (10372323080576768157 / 2000000000000000000000),
    (1627878483479915002413 / 10000000000000000000000),
    (685725803660641894821 / 10000000000000000000000),
    (2016840599001693808299 / 10000000000000000000000),
    (342862901830270947411 / 10000000000000000000000),
    (20168405990015938083 / 1250000000000000000000),
    (3591096733222332308667 / 10000000000000000000000),
    (89595342443146566609 / 2500000000000000000000),
    (148030930061 / 5000000000000050000000),
    (2297388320683 / 5000000000000050000000),
    (68068370897 / 250000000000002500000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (5344627640801 / 5000000000000050000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (5445469671759 / 5000000000000050000000),
    (1411788433419 / 1000000000000010000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-137428571428573 / 100000000000000),
    (32107142857143 / 50000000000000),
    (13 / 8),
    (-329 / 500),
    0,
    (3 / 50),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    (68800000000001 / 100000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (62857531801244182251536397412644108258545244274691 / 100000000000001000000000000000000000000000000000000)
  upper := (103887785714286111 / 165275000000000000)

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
    (2991956589219688232755666130667221863410026189 / 1965895514255758118822635220000000000)]
  mass := ![
    (151485048876058587 / 50505050505050000000),
    (4280758536342919259 / 101010101010100000000),
    (1426048908384965319 / 20202020202020000000),
    (2444655271513043 / 808080808080800000),
    (916745726819411327 / 101010101010100000000),
    (15788398628547325267 / 101010101010100000000),
    (6926523269299413079 / 101010101010100000000),
    (18334914536379135631 / 101010101010100000000),
    (1426048908384965319 / 20202020202020000000),
    (36273704375983154633 / 101010101010100000000),
    (905003459021682491 / 25252525252525000000),
    (148030930061 / 5000000000000050000000),
    (2297388320683 / 5000000000000050000000),
    (68068370897 / 250000000000002500000),
    (4235365300257 / 10000000000000100000000),
    (5899258811073 / 10000000000000100000000),
    (391267080119 / 400000000000004000000),
    (5344627640801 / 5000000000000050000000),
    (4638733424091 / 5000000000000050000000),
    (1411788433419 / 1250000000000012500000),
    (5445469671759 / 5000000000000050000000),
    (1411788433419 / 1000000000000010000000),
    (2647103312661 / 2500000000000025000000),
    (144308423613 / 344827586206900000000),
    (1397475370961 / 10000000000000100000000),
    (14719683551 / 5000000000000050000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999903 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (9 / 100),
    (-79999999999999 / 100000000000000),
    (21 / 10),
    0,
    (-31422222222223 / 100000000000000),
    0,
    (3361111111111 / 25000000000000),
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-130000000000001 / 100000000000000),
    (4488888888889 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-5958165951517316889990330583797208959607743191 / 10101010101010101010101010100000000000000000000)
  upper := (-23397324444442647599 / 39666000000000000000)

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
    upper.upper + lower.upper = (1535744126986019041 / 39666000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((772030840211636561 / 1322200000000000000), (25058343746031763 / 39666000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((772030840211636561 / 1322200000000000000) : ℚ) : ℝ) (((25058343746031763 / 39666000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row03.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row03
