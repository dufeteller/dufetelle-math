import Examples.ArchivedRFQRanking.Row05
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 5. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row05

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (43133333880936467182800735161290324637 / 122365591397814447311827956240)]
  mass := ![
    (9544525644454742601 / 666666666666680000000),
    (274471027510389697449 / 3333333333333400000000),
    (25706940616963924593 / 833333333333350000000),
    (27420736658092630677 / 833333333333350000000),
    (17137960411320394173 / 1666666666666700000000),
    (891173941388260497 / 16666666666667000000),
    (27420736658092630677 / 3333333333333400000000),
    (20565552493577806341 / 1666666666666700000000),
    (24850042596399571551 / 416666666666675000000),
    (6855184164548157669 / 3333333333333400000000),
    (260496998251929991431 / 3333333333333400000000),
    (20565552493577806341 / 3333333333333400000000),
    (274207366580959640103 / 3333333333333400000000),
    (335904024061726392459 / 3333333333333400000000),
    (257069406169672579263 / 3333333333333400000000),
    (162810623907460411311 / 1666666666666700000000),
    (174807196195361353899 / 833333333333350000000),
    (27763495866331705227 / 666666666666680000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117733 / 1000000000000000), 0, Sum.elim ![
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
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (7948457583474021769494421550985432733 / 7083333333333475000000000000000000000)
  upper := (2182552941176632833 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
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
    (2562376270152866882163744113701692811 / 7269243053335439029064196720)]
  mass := ![
    (700920391536340569 / 49504950495050000000),
    (9389983792762537371 / 99009900990100000000),
    (1832573984576240169 / 99009900990100000000),
    (814477326477998931 / 24752475247525000000),
    (509048329049120619 / 49504950495050000000),
    (3665147969151490239 / 99009900990100000000),
    (3868767300770742447 / 99009900990100000000),
    (24574746919599063 / 426766814612500000),
    (203619331620242307 / 99009900990100000000),
    (7737534601542474993 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (8959250591259968439 / 99009900990100000000),
    (5497721953726740309 / 99009900990100000000),
    (9570108586119705261 / 99009900990100000000),
    (24574746919599063 / 213383407306250000),
    (5192292956297861997 / 24752475247525000000),
    (824658293059357581 / 19801980198020000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    (-3 / 100000000000000),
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
    (-9411764705881 / 20000000000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-471310035892290439435969452009468299 / 420792079207925000000000000000000000)
  upper := (-272313235294115987 / 243125000000000000)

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
    upper.upper + lower.upper = (4047058823704937 / 1945000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4357011764705447529 / 3890000000000000000), (4365105882352955071 / 3890000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4357011764705447529 / 3890000000000000000) : ℚ) : ℝ) (((4365105882352955071 / 3890000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (59250000875903636774271440307099996929 / 183548387096718000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (473403198746267965197 / 5000000000000000000000),
    (329048839897211568123 / 10000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (71979433727505655527 / 2000000000000000000000),
    (108997428215925706941 / 2000000000000000000000),
    (616966574807234190231 / 5000000000000000000000),
    (135732646457573521851 / 2000000000000000000000),
    (257069406169605912597 / 10000000000000000000000),
    (205655524935744730077 / 2500000000000000000000),
    (771208218509017737789 / 10000000000000000000000),
    (3491002535784074293059 / 10000000000000000000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (2185089974293 / 5000000000000100000000),
    (458440445587 / 833333333333350000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (795051413874394911311038624683890317 / 708333333333347500000000000000000000)
  upper := (4366235294117657 / 3890000000000000)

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
    (227920795615481098115773145685377189 / 726924305333543902906419672)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (4687160383626415497 / 49504950495050000000),
    (79411539331627173 / 1980198019802000000),
    (1934383650385866273 / 99009900990100000000),
    (2036193316195492377 / 19801980198020000000),
    (1119906323906877243 / 99009900990100000000),
    (26470513110542391 / 247524752475250000),
    (10995443907454470717 / 99009900990100000000),
    (890834575835218509 / 24752475247525000000),
    (9570108586119705261 / 99009900990100000000),
    (290361166889457609 / 792079207920800000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (2185089974293 / 5000000000000100000000),
    (458440445587 / 833333333333350000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
    (-14117647058823 / 20000000000000),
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
  lower := (-156974386387814602195693710397935809 / 140264026402644471947194719500000000)
  upper := (-272089705882352409 / 243125000000000000)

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
    upper.upper + lower.upper = (1600000000002307 / 486250000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((37004199999999983 / 33065000000000000), (1091558823529414639 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((37004199999999983 / 33065000000000000) : ℚ) : ℝ) (((1091558823529414639 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.chosen strikes bid ask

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
    (28375000450452570887133057669099998309 / 91774193548359000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (556060900114690943247 / 10000000000000000000000),
    (781490994755789974293 / 10000000000000000000000),
    (74550127789198714653 / 1250000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (74550127789198714653 / 625000000000000000000),
    (34961439239085604113 / 2000000000000000000000),
    (10282776246872236503 / 10000000000000000000000),
    (688946008534639845759 / 5000000000000000000000),
    (2673521824164781491 / 20000000000000000000),
    (468508992744210025707 / 1250000000000000000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (3136246786633 / 10000000000000200000000),
    (822622107969 / 3333333333333400000000),
    (426735218509 / 1000000000000020000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (11922686375211043607968871889624935731 / 10625000000000212500000000000000000000)
  upper := (545638235294120133 / 486250000000000000)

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
    (47 / 10),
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
    (440000007230968651677103321209170219 / 1453848610667087805812839344)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (5403743800672462443 / 99009900990100000000),
    (7941153933161727201 / 99009900990100000000),
    (4835959125964170633 / 99009900990100000000),
    (3410623804627424979 / 99009900990100000000),
    (172023228437193441 / 1707067258450000000),
    (305428997429868411 / 99009900990100000000),
    (4143653398457525007 / 19801980198020000000),
    (3207004473008172771 / 99009900990100000000),
    (3461528637532238031 / 99009900990100000000),
    (19165669588688846751 / 49504950495050000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (3136246786633 / 10000000000000200000000),
    (822622107969 / 3333333333333400000000),
    (426735218509 / 1000000000000020000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (-94262007178459854315456213410953193 / 84158415841586683168316831700000000)
  upper := (-18517299999999976361 / 16532500000000000000)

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
    upper.upper + lower.upper = (34400000000108161 / 16532500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((9258649999999979179 / 8266250000000000000), (272819117647108009 / 243125000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((9258649999999979179 / 8266250000000000000) : ℚ) : ℝ) (((272819117647108009 / 243125000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 41) where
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
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (93 / 20),
    (47 / 10),
    (24 / 5),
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
    (43133333880936467182800735161290324637 / 122365591397814447311827956240)]
  mass := ![
    (9544525644454742601 / 666666666666680000000),
    (274471027510389697449 / 3333333333333400000000),
    (25706940616963924593 / 833333333333350000000),
    (27420736658092630677 / 833333333333350000000),
    (17137960411320394173 / 1666666666666700000000),
    (891173941388260497 / 16666666666667000000),
    (27420736658092630677 / 3333333333333400000000),
    (20565552493577806341 / 1666666666666700000000),
    (24850042596399571551 / 416666666666675000000),
    (6855184164548157669 / 3333333333333400000000),
    (260496998251929991431 / 3333333333333400000000),
    (20565552493577806341 / 3333333333333400000000),
    (274207366580959640103 / 3333333333333400000000),
    (335904024061726392459 / 3333333333333400000000),
    (257069406169672579263 / 3333333333333400000000),
    (162810623907460411311 / 1666666666666700000000),
    (174807196195361353899 / 833333333333350000000),
    (27763495866331705227 / 666666666666680000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
  hedge := ⟨(1188235294117733 / 1000000000000000), 0, Sum.elim ![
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
    (4705882352941 / 10000000000000),
    0,
    0,
    0,
    (-11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := upperLaw
  lower := (7948457583474021769494421550985432733 / 7083333333333475000000000000000000000)
  upper := (2182552941176632833 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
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
    (2562376270152866882163744113701692811 / 7269243053335439029064196720)]
  mass := ![
    (700920391536340569 / 49504950495050000000),
    (9389983792762537371 / 99009900990100000000),
    (1832573984576240169 / 99009900990100000000),
    (814477326477998931 / 24752475247525000000),
    (509048329049120619 / 49504950495050000000),
    (3665147969151490239 / 99009900990100000000),
    (3868767300770742447 / 99009900990100000000),
    (24574746919599063 / 426766814612500000),
    (203619331620242307 / 99009900990100000000),
    (7737534601542474993 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (8959250591259968439 / 99009900990100000000),
    (5497721953726740309 / 99009900990100000000),
    (9570108586119705261 / 99009900990100000000),
    (24574746919599063 / 213383407306250000),
    (5192292956297861997 / 24752475247525000000),
    (824658293059357581 / 19801980198020000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    (-3 / 100000000000000),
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
    (-9411764705881 / 20000000000000),
    0,
    0,
    0,
    (47058823529411 / 100000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-471310035892290439435969452009468299 / 420792079207925000000000000000000000)
  upper := (-272313235294115987 / 243125000000000000)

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
    upper.upper + lower.upper = (4047058823704937 / 1945000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((4357011764705726681 / 3890000000000000000), (4365105882352955071 / 3890000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4357011764705726681 / 3890000000000000000) : ℚ) : ℝ) (((4365105882352955071 / 3890000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (59250000875903636774271440307099996929 / 183548387096718000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (473403198746267965197 / 5000000000000000000000),
    (329048839897211568123 / 10000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (71979433727505655527 / 2000000000000000000000),
    (108997428215925706941 / 2000000000000000000000),
    (616966574807234190231 / 5000000000000000000000),
    (135732646457573521851 / 2000000000000000000000),
    (257069406169605912597 / 10000000000000000000000),
    (205655524935744730077 / 2500000000000000000000),
    (771208218509017737789 / 10000000000000000000000),
    (3491002535784074293059 / 10000000000000000000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (2185089974293 / 5000000000000100000000),
    (458440445587 / 833333333333350000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (795051413874394911311038624683890317 / 708333333333347500000000000000000000)
  upper := (4366235294117657 / 3890000000000000)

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
    (227920795615481098115773145685377189 / 726924305333543902906419672)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (4687160383626415497 / 49504950495050000000),
    (79411539331627173 / 1980198019802000000),
    (1934383650385866273 / 99009900990100000000),
    (2036193316195492377 / 19801980198020000000),
    (1119906323906877243 / 99009900990100000000),
    (26470513110542391 / 247524752475250000),
    (10995443907454470717 / 99009900990100000000),
    (890834575835218509 / 24752475247525000000),
    (9570108586119705261 / 99009900990100000000),
    (290361166889457609 / 792079207920800000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (2185089974293 / 5000000000000100000000),
    (458440445587 / 833333333333350000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-297058823529411 / 250000000000000), 0, Sum.elim ![
    0,
    0,
    (735294117647 / 3125000000000),
    (-14117647058823 / 20000000000000),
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
  lower := (-156974386387814602195693710397935809 / 140264026402644471947194719500000000)
  upper := (-272089705882352409 / 243125000000000000)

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
    upper.upper + lower.upper = (1600000000002307 / 486250000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((1850209999999998079 / 1653250000000000000), (272889705882353631 / 243125000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1850209999999998079 / 1653250000000000000) : ℚ) : ℝ) (((272889705882353631 / 243125000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.chosen strikes bid ask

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
    (28375000450452570887133057669099998309 / 91774193548359000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (556060900114690943247 / 10000000000000000000000),
    (781490994755789974293 / 10000000000000000000000),
    (74550127789198714653 / 1250000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (74550127789198714653 / 625000000000000000000),
    (34961439239085604113 / 2000000000000000000000),
    (10282776246872236503 / 10000000000000000000000),
    (688946008534639845759 / 5000000000000000000000),
    (2673521824164781491 / 20000000000000000000),
    (468508992744210025707 / 1250000000000000000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (3136246786633 / 10000000000000200000000),
    (822622107969 / 3333333333333400000000),
    (426735218509 / 1000000000000020000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (11922686375211043607968871889624935731 / 10625000000000212500000000000000000000)
  upper := (545638235294120133 / 486250000000000000)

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
    (47 / 10),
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
    (440000007230968651677103321209170219 / 1453848610667087805812839344)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (5403743800672462443 / 99009900990100000000),
    (7941153933161727201 / 99009900990100000000),
    (4835959125964170633 / 99009900990100000000),
    (3410623804627424979 / 99009900990100000000),
    (172023228437193441 / 1707067258450000000),
    (305428997429868411 / 99009900990100000000),
    (4143653398457525007 / 19801980198020000000),
    (3207004473008172771 / 99009900990100000000),
    (3461528637532238031 / 99009900990100000000),
    (19165669588688846751 / 49504950495050000000),
    (22246391141 / 156250000000003125000),
    (2018588095709 / 2000000000000040000000),
    (340616966581 / 1250000000000025000000),
    (3393316195373 / 10000000000000200000000),
    (3136246786633 / 10000000000000200000000),
    (822622107969 / 3333333333333400000000),
    (426735218509 / 1000000000000020000000),
    (694087403599 / 1000000000000020000000),
    (1789203084833 / 2000000000000040000000),
    (4010282776349 / 5000000000000100000000),
    (616966580977 / 1000000000000020000000),
    (9100257069409 / 10000000000000200000000),
    (11156812339331 / 10000000000000200000000),
    (4243137905299 / 2000000000000040000000),
    (78641125577 / 833333333333350000000)]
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
  lower := (-94262007178459854315456213410953193 / 84158415841586683168316831700000000)
  upper := (-18517299999999976361 / 16532500000000000000)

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
    upper.upper + lower.upper = (34400000000108161 / 16532500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((2178505882352937241 / 1945000000000000000), (545638235294275841 / 486250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2178505882352937241 / 1945000000000000000) : ℚ) : ℝ) (((545638235294275841 / 486250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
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
    (2455000048870064813710289 / 9177419354835900)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (370179944884300514139 / 10000000000000000000000),
    (1285347030846529563 / 625000000000000000000),
    (401028273624617223651 / 10000000000000000000000),
    (483290483598995115681 / 10000000000000000000000),
    (35418451516715481291 / 5000000000000000000000),
    (731219644215903484719 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (71979433727505655527 / 5000000000000000000000),
    (210796913059130848329 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (1275064254601457326479 / 10000000000000000000000),
    (1089974282159557069407 / 10000000000000000000000),
    (64438731146512682091 / 2000000000000000000000),
    (369108822358611739503 / 1250000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (4334262781935930179891321 / 4100000000000000000000000)
  upper := (2056131978319863963 / 1945000000000000000)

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
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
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
    (661279474444907586166466757293366337 / 2472032149450722754425980240)]
  mass := ![
    (289228049831961897 / 20202020202020000000),
    (8317303863951202953 / 101010101010100000000),
    (3739191362467681961 / 101010101010100000000),
    (12983303341884137 / 6313131313131250000),
    (727064987146521773 / 50505050505050000000),
    (830931413881594869 / 50505050505050000000),
    (83093141388260497 / 20202020202020000000),
    (27005270951159409 / 505050505050500000),
    (160992961439565319 / 10101010101010000000),
    (1622912917737537327 / 25252525252525000000),
    (623198560411448677 / 25252525252525000000),
    (727064987146521773 / 50505050505050000000),
    (2129261748072028771 / 25252525252525000000),
    (830931413881594869 / 101010101010100000000),
    (12879436915166235621 / 101010101010100000000),
    (11009841233934919893 / 101010101010100000000),
    (406810171379372993 / 12626262626262500000),
    (3728371943016280197 / 12626262626262500000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-4347033315339149475214738219210095819 / 4141414141414100000000000000000000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29127371273882139 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.chosen strikes bid ask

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
    (17253333552373421673139880033566666331 / 48946236559124800000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (473403198746267965197 / 5000000000000000000000),
    (658097679794323136247 / 10000000000000000000000),
    (18508997244210025707 / 1000000000000000000000),
    (169665808072041902313 / 10000000000000000000000),
    (195372748688972493573 / 10000000000000000000000),
    (74550127789198714653 / 1000000000000000000000),
    (318766063650439331619 / 10000000000000000000000),
    (2106683783560461953727 / 10000000000000000000000),
    (800128526703014652957 / 5000000000000000000000),
    (1465295615167143701799 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (433484832891669395850882900352409511643 / 410000000000004100000000000000000000000)
  upper := (2056409756097562367 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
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
    (43133333881009268515425882766666739 / 122365591397812000000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (2455288019576822529 / 24752475247525000000),
    (6153828688945870911 / 99009900990100000000),
    (3699084524422025673 / 49504950495050000000),
    (5345007455012301153 / 99009900990100000000),
    (3156099640103359719 / 99009900990100000000),
    (20858255282776851027 / 99009900990100000000),
    (7922064620821927257 / 49504950495050000000),
    (14507877377892511899 / 49504950495050000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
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
  lower := (-1075890745546461020115643 / 1025000000000010250000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29682926829278947 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.chosen strikes bid ask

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
    (47 / 10),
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
    (14813333576764406339901938008173464015 / 48946236559125778924731182496)]
  mass := ![
    (23597653181723465823 / 1666666666666700000000),
    (357260559343494370839 / 3333333333333400000000),
    (23993144575835218509 / 833333333333350000000),
    (27420736658092630677 / 1666666666666700000000),
    (116538130796918680377 / 3333333333333400000000),
    (61696657480733419023 / 3333333333333400000000),
    (16281062390756041131 / 1666666666666700000000),
    (24850042596399571551 / 333333333333340000000),
    (274207366581026306769 / 3333333333333400000000),
    (239931445758318851757 / 3333333333333400000000),
    (9340188424164781491 / 83333333333335000000),
    (140531275372787232219 / 3333333333333400000000),
    (645244209485857840617 / 1666666666666700000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (2416452442159 / 10000000000000100000000),
    (1953727506427 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (28898988859445330390057582203627369283 / 27333333333334153333333333338800000000)
  upper := (2056409756097562367 / 1945000000000000000)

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
    (47 / 10),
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
    (11110000182593962754713997994323020056748300000217 / 36709677419343600000000000000000000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (61696657480733419023 / 5000000000000000000000),
    (18508997244210025707 / 1000000000000000000000),
    (98714651969153470437 / 2000000000000000000000),
    (102827762467822365039 / 10000000000000000000000),
    (192802054627279434447 / 5000000000000000000000),
    (539845752956242416453 / 10000000000000000000000),
    (822622099743078920307 / 10000000000000000000000),
    (719794337274956555271 / 10000000000000000000000),
    (28020565272494344473 / 250000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (2416452442159 / 10000000000000100000000),
    (1953727506427 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (-13448634319330833175288020922668123389 / 12812500000000128125000000000000000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29682926829278947 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (21 / 5),
    (17 / 4),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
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
    (2455000048870064813710289 / 9177419354835900)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (370179944884300514139 / 10000000000000000000000),
    (1285347030846529563 / 625000000000000000000),
    (401028273624617223651 / 10000000000000000000000),
    (483290483598995115681 / 10000000000000000000000),
    (35418451516715481291 / 5000000000000000000000),
    (731219644215903484719 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (71979433727505655527 / 5000000000000000000000),
    (210796913059130848329 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (1275064254601457326479 / 10000000000000000000000),
    (1089974282159557069407 / 10000000000000000000000),
    (64438731146512682091 / 2000000000000000000000),
    (369108822358611739503 / 1250000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (4334262781935930179891321 / 4100000000000000000000000)
  upper := (2056131978319863963 / 1945000000000000000)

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
    (43 / 10),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (91 / 20),
    (23 / 5),
    (47 / 10),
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
    (661279474444907586166466757293366337 / 2472032149450722754425980240)]
  mass := ![
    (289228049831961897 / 20202020202020000000),
    (8317303863951202953 / 101010101010100000000),
    (3739191362467681961 / 101010101010100000000),
    (12983303341884137 / 6313131313131250000),
    (727064987146521773 / 50505050505050000000),
    (830931413881594869 / 50505050505050000000),
    (83093141388260497 / 20202020202020000000),
    (27005270951159409 / 505050505050500000),
    (160992961439565319 / 10101010101010000000),
    (1622912917737537327 / 25252525252525000000),
    (623198560411448677 / 25252525252525000000),
    (727064987146521773 / 50505050505050000000),
    (2129261748072028771 / 25252525252525000000),
    (830931413881594869 / 101010101010100000000),
    (12879436915166235621 / 101010101010100000000),
    (11009841233934919893 / 101010101010100000000),
    (406810171379372993 / 12626262626262500000),
    (3728371943016280197 / 12626262626262500000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-4347033315339149475214738219210095819 / 4141414141414100000000000000000000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29127371273882139 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.chosen strikes bid ask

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
    (17253333552373421673139880033566666331 / 48946236559124800000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (473403198746267965197 / 5000000000000000000000),
    (658097679794323136247 / 10000000000000000000000),
    (18508997244210025707 / 1000000000000000000000),
    (169665808072041902313 / 10000000000000000000000),
    (195372748688972493573 / 10000000000000000000000),
    (74550127789198714653 / 1000000000000000000000),
    (318766063650439331619 / 10000000000000000000000),
    (2106683783560461953727 / 10000000000000000000000),
    (800128526703014652957 / 5000000000000000000000),
    (1465295615167143701799 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (433484832891669395850882900352409511643 / 410000000000004100000000000000000000000)
  upper := (2056409756097562367 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 23) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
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
    (43133333881009268515425882766666739 / 122365591397812000000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (2455288019576822529 / 24752475247525000000),
    (6153828688945870911 / 99009900990100000000),
    (3699084524422025673 / 49504950495050000000),
    (5345007455012301153 / 99009900990100000000),
    (3156099640103359719 / 99009900990100000000),
    (20858255282776851027 / 99009900990100000000),
    (7922064620821927257 / 49504950495050000000),
    (14507877377892511899 / 49504950495050000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 23) where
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
  lower := (-1075890745546461020115643 / 1025000000000010250000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29682926829278947 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.chosen strikes bid ask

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
    (47 / 10),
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
    (14813333576764406339901938008173464015 / 48946236559125778924731182496)]
  mass := ![
    (23597653181723465823 / 1666666666666700000000),
    (357260559343494370839 / 3333333333333400000000),
    (23993144575835218509 / 833333333333350000000),
    (27420736658092630677 / 1666666666666700000000),
    (116538130796918680377 / 3333333333333400000000),
    (61696657480733419023 / 3333333333333400000000),
    (16281062390756041131 / 1666666666666700000000),
    (24850042596399571551 / 333333333333340000000),
    (274207366581026306769 / 3333333333333400000000),
    (239931445758318851757 / 3333333333333400000000),
    (9340188424164781491 / 83333333333335000000),
    (140531275372787232219 / 3333333333333400000000),
    (645244209485857840617 / 1666666666666700000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (2416452442159 / 10000000000000100000000),
    (1953727506427 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (28898988859445330390057582203627369283 / 27333333333334153333333333338800000000)
  upper := (2056409756097562367 / 1945000000000000000)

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
    (47 / 10),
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
    (11110000182593962754713997994323020056748300000217 / 36709677419343600000000000000000000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (61696657480733419023 / 5000000000000000000000),
    (18508997244210025707 / 1000000000000000000000),
    (98714651969153470437 / 2000000000000000000000),
    (102827762467822365039 / 10000000000000000000000),
    (192802054627279434447 / 5000000000000000000000),
    (539845752956242416453 / 10000000000000000000000),
    (822622099743078920307 / 10000000000000000000000),
    (719794337274956555271 / 10000000000000000000000),
    (28020565272494344473 / 250000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (2416452442159 / 10000000000000100000000),
    (1953727506427 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2056555269923 / 5000000000000050000000),
    (555269922879 / 2000000000000020000000),
    (694087403599 / 1250000000000012500000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (-13448634319330833175288020922668123389 / 12812500000000128125000000000000000000)
  upper := (-4083136585365845787 / 3890000000000000000)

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
    upper.upper + lower.upper = (29682926829278947 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((2036568292682842329 / 1945000000000000000), (1029954878048780507 / 972500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2036568292682842329 / 1945000000000000000) : ℚ) : ℝ) (((1029954878048780507 / 972500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.chosen strikes bid ask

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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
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
    (129400001643379895542579767516129296089 / 367096774193428658064516131280)]
  mass := ![
    (28633576933364227803 / 1999999999999960000000),
    (117630440361595584621 / 1428571428571400000000),
    (77120821850891773779 / 2499999999999950000000),
    (370179944884300514139 / 9999999999999800000000),
    (1285347030846529563 / 624999999999987500000),
    (77120821850891773779 / 9999999999999800000000),
    (10650018255599816379 / 142857142857140000000),
    (514138812339311825193 / 9999999999999800000000),
    (61696657480733419023 / 9999999999999800000000),
    (781490994755789974293 / 9999999999999800000000),
    (61696657480733419023 / 9999999999999800000000),
    (147814908547550899743 / 999999999999980000000),
    (208226218997437789203 / 9999999999999800000000),
    (1254498702107912853471 / 9999999999999800000000),
    (637532127300778663239 / 9999999999999800000000),
    (524421588586084061697 / 2499999999999950000000),
    (83290487598995115681 / 1999999999999960000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (546401026577105861182574730077120823 / 12499999999999750000000000000000000000)
  upper := (170040000000007833 / 3890000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (19 / 4),
    (24 / 5),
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
    (2562376270159872875493023910401364811 / 7269243053335439029064196720)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (763572493573185879 / 24752475247525000000),
    (3665147969151490239 / 99009900990100000000),
    (12726208226203263 / 6188118811881250000),
    (81447732647898903 / 19801980198020000000),
    (950223547558160469 / 99009900990100000000),
    (1696827763496078631 / 24752475247525000000),
    (5090483290488235893 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (7737534601542474993 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (10520332133676875631 / 99009900990100000000),
    (6583691722364072217 / 99009900990100000000),
    (11199063239077683321 / 99009900990100000000),
    (890834575835218509 / 12376237623762500000),
    (5192292956297861997 / 24752475247525000000),
    (824658293059357581 / 19801980198020000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-4214920239049137417597774949731477 / 247524752475250000000000000000000000)
  upper := (-66239999999998331 / 3890000000000000000)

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
    upper.upper + lower.upper = (133419023136259 / 5000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((24582857142779709 / 1945000000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((24582857142779709 / 1945000000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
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
    (2222000036532028362239012440937008733476757142961 / 7341935483868720000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (390745497377844987147 / 10000000000000000000000),
    (29379360705106390011 / 400000000000000000000),
    (174256333182136650753 / 2500000000000000000000),
    (75743664317863349247 / 1250000000000000000000),
    (396621369518886265149 / 2000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (75385603760282990359896092539588689 / 1562500000000015625000000000000000000)
  upper := (93840000000001163 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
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
    (11110000182615947311637013902739976686905185714091 / 36709677419343600000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (390745497377844987147 / 10000000000000000000000),
    (852001460448085310319 / 10000000000000000000000),
    (103562246485477524789 / 2500000000000000000000),
    (365773040778569555637 / 10000000000000000000000),
    (136614027278759713551 / 5000000000000000000000),
    (1057656985383730040397 / 5000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (-63195006159971065295628766799449137 / 5000000000000050000000000000000000000)
  upper := (-1966628571428427 / 155600000000000000)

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
    upper.upper + lower.upper = (138514285714291651 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((1966628571428427 / 155600000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1966628571428427 / 155600000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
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
    (1155357157531462966566306200510207 / 3277649769584250000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (215938301182516966581 / 5000000000000000000000),
    (1285347030846529563 / 312500000000000000000),
    (29379360705106390011 / 400000000000000000000),
    (406904145765658501653 / 5000000000000000000000),
    (391847223404427726771 / 10000000000000000000000),
    (130026623745633749541 / 625000000000000000000),
    (551413876233961182519 / 5000000000000000000000),
    (3190231330565586375321 / 10000000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (2622107969151 / 10000000000000000000000),
    (2185089974293 / 5000000000000000000000),
    (5501285347043 / 10000000000000000000000),
    (694087403599 / 1000000000000000000000),
    (1789203084833 / 2000000000000000000000),
    (11105398457583 / 10000000000000000000000),
    (6092544987147 / 5000000000000000000000),
    (11156812339331 / 10000000000000000000000),
    (4243137905299 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (6030848300822578920309 / 125000000000000000000000)
  upper := (93840000000001163 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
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
    (129400001643047162117336105185714091 / 367096774193436000000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (215938301182516966581 / 5000000000000000000000),
    (1285347030846529563 / 312500000000000000000),
    (852001460448085310319 / 10000000000000000000000),
    (103562246485477524789 / 2500000000000000000000),
    (365773040778569555637 / 10000000000000000000000),
    (136614027278759713551 / 5000000000000000000000),
    (1057656985383730040397 / 5000000000000000000000),
    (551413876233961182519 / 5000000000000000000000),
    (3190231330565586375321 / 10000000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (2622107969151 / 10000000000000000000000),
    (2185089974293 / 5000000000000000000000),
    (5501285347043 / 10000000000000000000000),
    (694087403599 / 1000000000000000000000),
    (1789203084833 / 2000000000000000000000),
    (11105398457583 / 10000000000000000000000),
    (6092544987147 / 5000000000000000000000),
    (11156812339331 / 10000000000000000000000),
    (4243137905299 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-3159750307998521667279 / 250000000000000000000000)
  upper := (-1966628571428427 / 155600000000000000)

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
    upper.upper + lower.upper = (138514285714291651 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1966628571428427 / 155600000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1966628571428427 / 155600000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.chosen strikes bid ask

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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (4569999999999 / 1000000000000),
    (93 / 20),
    (19 / 4),
    (24 / 5),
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
    (129400001643379895542579767516129296089 / 367096774193428658064516131280)]
  mass := ![
    (28633576933364227803 / 1999999999999960000000),
    (117630440361595584621 / 1428571428571400000000),
    (77120821850891773779 / 2499999999999950000000),
    (370179944884300514139 / 9999999999999800000000),
    (1285347030846529563 / 624999999999987500000),
    (77120821850891773779 / 9999999999999800000000),
    (10650018255599816379 / 142857142857140000000),
    (514138812339311825193 / 9999999999999800000000),
    (61696657480733419023 / 9999999999999800000000),
    (781490994755789974293 / 9999999999999800000000),
    (61696657480733419023 / 9999999999999800000000),
    (147814908547550899743 / 999999999999980000000),
    (208226218997437789203 / 9999999999999800000000),
    (1254498702107912853471 / 9999999999999800000000),
    (637532127300778663239 / 9999999999999800000000),
    (524421588586084061697 / 2499999999999950000000),
    (83290487598995115681 / 1999999999999960000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (546401026577105861182574730077120823 / 12499999999999750000000000000000000000)
  upper := (170040000000007833 / 3890000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 41) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (21 / 5),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (9 / 2),
    (457 / 100),
    (23 / 5),
    (19 / 4),
    (24 / 5),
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
    (2562376270159872875493023910401364811 / 7269243053335439029064196720)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (763572493573185879 / 24752475247525000000),
    (3665147969151490239 / 99009900990100000000),
    (12726208226203263 / 6188118811881250000),
    (81447732647898903 / 19801980198020000000),
    (950223547558160469 / 99009900990100000000),
    (1696827763496078631 / 24752475247525000000),
    (5090483290488235893 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (7737534601542474993 / 99009900990100000000),
    (610857994858746723 / 99009900990100000000),
    (10520332133676875631 / 99009900990100000000),
    (6583691722364072217 / 99009900990100000000),
    (11199063239077683321 / 99009900990100000000),
    (890834575835218509 / 12376237623762500000),
    (5192292956297861997 / 24752475247525000000),
    (824658293059357581 / 19801980198020000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-4214920239049137417597774949731477 / 247524752475250000000000000000000000)
  upper := (-66239999999998331 / 3890000000000000000)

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
    upper.upper + lower.upper = (133419023136259 / 5000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((1966628571428427 / 155600000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1966628571428427 / 155600000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (423 / 100),
    (87 / 20),
    (89 / 20),
    (4569999999999 / 1000000000000),
    (47 / 10),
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
    (2222000036532028362239012440937008733476757142961 / 7341935483868720000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (390745497377844987147 / 10000000000000000000000),
    (29379360705106390011 / 400000000000000000000),
    (174256333182136650753 / 2500000000000000000000),
    (75743664317863349247 / 1250000000000000000000),
    (396621369518886265149 / 2000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (75385603760282990359896092539588689 / 1562500000000015625000000000000000000)
  upper := (93840000000001163 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (81 / 20),
    (4229999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (47 / 10),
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
    (11110000182615947311637013902739976686905185714091 / 36709677419343600000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (61696657480733419023 / 2500000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (390745497377844987147 / 10000000000000000000000),
    (852001460448085310319 / 10000000000000000000000),
    (103562246485477524789 / 2500000000000000000000),
    (365773040778569555637 / 10000000000000000000000),
    (136614027278759713551 / 5000000000000000000000),
    (1057656985383730040397 / 5000000000000000000000),
    (210796913059130848329 / 5000000000000000000000),
    (1935732628457573521851 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (-63195006159971065295628766799449137 / 5000000000000050000000000000000000000)
  upper := (-1966628571428427 / 155600000000000000)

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
    upper.upper + lower.upper = (138514285714291651 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((1966628571428427 / 155600000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1966628571428427 / 155600000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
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
    (1155357157531462966566306200510207 / 3277649769584250000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (215938301182516966581 / 5000000000000000000000),
    (1285347030846529563 / 312500000000000000000),
    (29379360705106390011 / 400000000000000000000),
    (406904145765658501653 / 5000000000000000000000),
    (391847223404427726771 / 10000000000000000000000),
    (130026623745633749541 / 625000000000000000000),
    (551413876233961182519 / 5000000000000000000000),
    (3190231330565586375321 / 10000000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (2622107969151 / 10000000000000000000000),
    (2185089974293 / 5000000000000000000000),
    (5501285347043 / 10000000000000000000000),
    (694087403599 / 1000000000000000000000),
    (1789203084833 / 2000000000000000000000),
    (11105398457583 / 10000000000000000000000),
    (6092544987147 / 5000000000000000000000),
    (11156812339331 / 10000000000000000000000),
    (4243137905299 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (6030848300822578920309 / 125000000000000000000000)
  upper := (93840000000001163 / 1945000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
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
    (129400001643047162117336105185714091 / 367096774193436000000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (1071781678030483112517 / 10000000000000000000000),
    (215938301182516966581 / 5000000000000000000000),
    (1285347030846529563 / 312500000000000000000),
    (852001460448085310319 / 10000000000000000000000),
    (103562246485477524789 / 2500000000000000000000),
    (365773040778569555637 / 10000000000000000000000),
    (136614027278759713551 / 5000000000000000000000),
    (1057656985383730040397 / 5000000000000000000000),
    (551413876233961182519 / 5000000000000000000000),
    (3190231330565586375321 / 10000000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (2622107969151 / 10000000000000000000000),
    (2185089974293 / 5000000000000000000000),
    (5501285347043 / 10000000000000000000000),
    (694087403599 / 1000000000000000000000),
    (1789203084833 / 2000000000000000000000),
    (11105398457583 / 10000000000000000000000),
    (6092544987147 / 5000000000000000000000),
    (11156812339331 / 10000000000000000000000),
    (4243137905299 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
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
  lower := (-3159750307998521667279 / 250000000000000000000000)
  upper := (-1966628571428427 / 155600000000000000)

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
    upper.upper + lower.upper = (138514285714291651 / 3890000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((1966628571428427 / 155600000000000000), (93840000000001163 / 1945000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1966628571428427 / 155600000000000000) : ℚ) : ℝ) (((93840000000001163 / 1945000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (47 / 10),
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
    (7014285853942197253180705899999991 / 26221198156674000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (370179944884300514139 / 10000000000000000000000),
    (1285347030846529563 / 625000000000000000000),
    (82262209974277892031 / 2000000000000000000000),
    (71979433727505655527 / 5000000000000000000000),
    (69408739665812596401 / 1000000000000000000000),
    (218508995244210025707 / 5000000000000000000000),
    (20565552493644473007 / 10000000000000000000000),
    (488431871722381233933 / 5000000000000000000000),
    (51413881233961182519 / 10000000000000000000000),
    (2673521824164781491 / 100000000000000000000),
    (231362465552675321337 / 2500000000000000000000),
    (606683798560461953727 / 5000000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (466152523187574721509 / 10000000000000000000000),
    (369108822358611739503 / 1250000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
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
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (7 / 10),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (304882262166567420724886071431105397 / 500000000000000000000000000000000000)
  upper := (118599200000000223 / 194500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (2188778914173790360502363551325460811 / 7269243053335439029064196720)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (3665147969151490239 / 99009900990100000000),
    (12726208226203263 / 6188118811881250000),
    (447962529562948917 / 9900990099010000000),
    (610857994858746723 / 99009900990100000000),
    (81447732647898903 / 19801980198020000000),
    (7890249100256914149 / 99009900990100000000),
    (839929742930405457 / 49504950495050000000),
    (1832573984576240169 / 99009900990100000000),
    (4835959125964170633 / 49504950495050000000),
    (509048329049120619 / 99009900990100000000),
    (26470513110542391 / 990099009901000000),
    (16671332776349046807 / 99009900990100000000),
    (12938311696659455997 / 99009900990100000000),
    (26232957223649633061 / 99009900990100000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (-5850774008981399874237345708834533903 / 9900990099010000000000000000000000000)
  upper := (-574677649999999907 / 972500000000000000)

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
    upper.upper + lower.upper = (2289793750000151 / 121562500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((457679228571365523 / 778000000000000000), (2383263885714289927 / 3890000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((457679228571365523 / 778000000000000000) : ℚ) : ℝ) (((2383263885714289927 / 3890000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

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
    (6470000082159247077237261334726991652736299999937 / 18354838709671800000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (777875073438149187831 / 10000000000000000000000),
    (168931324054386742563 / 5000000000000000000000),
    (18567755965622438487 / 400000000000000000000),
    (45538009092919904517 / 5000000000000000000000),
    (50679397216306022769 / 500000000000000000000),
    (59125963419040359897 / 2500000000000000000000),
    (488431871722381233933 / 5000000000000000000000),
    (185089972442200257069 / 10000000000000000000000),
    (29991430719785689803 / 500000000000000000000),
    (250214222005157754927 / 1250000000000000000000),
    (2015424144370058354757 / 10000000000000000000000),
    (1156812327763576606683 / 10000000000000000000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (1375321336761 / 2500000000000025000000),
    (4987146529563 / 10000000000000100000000),
    (3907455012853 / 10000000000000100000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (30552477409528246798401119562111964922031431105397 / 50000000000000500000000000000000000000000000000000)
  upper := (2376982742857144653 / 3890000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (129400001643897530537619261300000587 / 367096774193436000000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (610857994858746723 / 24752475247525000000),
    (5497721953726740309 / 99009900990100000000),
    (1578049820052174909 / 99009900990100000000),
    (1113543219794270661 / 12376237623762500000),
    (585405578406340197 / 24752475247525000000),
    (4835959125964170633 / 49504950495050000000),
    (1832573984576240169 / 99009900990100000000),
    (3665147969151490239 / 19801980198020000000),
    (542136470437051083 / 9900990099010000000),
    (33419022802056303291 / 99009900990100000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (1375321336761 / 2500000000000025000000),
    (4987146529563 / 10000000000000100000000),
    (3907455012853 / 10000000000000100000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999759 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999997 / 50000000000000),
    (4500000000003 / 50000000000000),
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
  lower := (-589815527102884163483032097459383047 / 1000000000000010000000000000000000000)
  upper := (-2294382399999537123 / 3890000000000000000)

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
    upper.upper + lower.upper = (8260034285760753 / 389000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((2288396142857137041 / 3890000000000000000), (59581597142857323 / 97250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((2288396142857137041 / 3890000000000000000) : ℚ) : ℝ) (((59581597142857323 / 97250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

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
    (6470000082159149827235316333754491662461299999937 / 18354838709671800000000000000000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (473403198746267965197 / 5000000000000000000000),
    (168931324054386742563 / 10000000000000000000000),
    (18567755965622438487 / 400000000000000000000),
    (45538009092919904517 / 5000000000000000000000),
    (50679397216306022769 / 500000000000000000000),
    (59125963419040359897 / 2500000000000000000000),
    (488431871722381233933 / 5000000000000000000000),
    (185089972442200257069 / 10000000000000000000000),
    (29991430719785689803 / 500000000000000000000),
    (250214222005157754927 / 1250000000000000000000),
    (1007712072184979177379 / 5000000000000000000000),
    (578406163881838303341 / 5000000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (4987146529563 / 10000000000000100000000),
    (1953727506427 / 5000000000000050000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (30552477409528246798401052062111964922031431105397 / 50000000000000500000000000000000000000000000000000)
  upper := (2376982742857144653 / 3890000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    4,
    (81 / 20),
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
    (12940000164379480753858815149320048506741300000587 / 36709677419343600000000000000000000000000)]
  mass := ![
    (70792959545170397469 / 5000000000000000000000),
    (505042510274874846747 / 5000000000000000000000),
    (61696657480733419023 / 10000000000000000000000),
    (555269917326400771209 / 10000000000000000000000),
    (159383031825269665809 / 10000000000000000000000),
    (112467865199221336761 / 1250000000000000000000),
    (59125963419040359897 / 2500000000000000000000),
    (488431871722381233933 / 5000000000000000000000),
    (185089972442200257069 / 10000000000000000000000),
    (370179944884300514139 / 2000000000000000000000),
    (497779850128501448937 / 10000000000000000000000),
    (856274822005151694321 / 2500000000000000000000),
    (22246391141 / 156250000000001562500),
    (296124184299 / 312500000000003125000),
    (616966580977 / 5000000000000050000000),
    (2107969151671 / 10000000000000100000000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (4987146529563 / 10000000000000100000000),
    (1953727506427 / 5000000000000050000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (6092544987147 / 5000000000000050000000),
    (11156812339331 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
  lower := (-58981552710288539563828834904613165622247459383047 / 100000000000001000000000000000000000000000000000000)
  upper := (-2294382399999846549 / 3890000000000000000)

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
    upper.upper + lower.upper = (10325042857162263 / 486250000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((91535845714285421 / 155600000000000000), (59581597142857323 / 97250000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((91535845714285421 / 155600000000000000) : ℚ) : ℝ) (((59581597142857323 / 97250000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
    (41 / 10),
    (83 / 20),
    (427 / 100),
    (87 / 20),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (91 / 20),
    (231 / 50),
    (93 / 20),
    (47 / 10),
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
    (7014285853942197253180705899999991 / 26221198156674000000000000)]
  mass := ![
    (28633576933364227803 / 2000000000000000000000),
    (823413082531169092347 / 10000000000000000000000),
    (370179944884300514139 / 10000000000000000000000),
    (1285347030846529563 / 625000000000000000000),
    (82262209974277892031 / 2000000000000000000000),
    (71979433727505655527 / 5000000000000000000000),
    (69408739665812596401 / 1000000000000000000000),
    (218508995244210025707 / 5000000000000000000000),
    (20565552493644473007 / 10000000000000000000000),
    (488431871722381233933 / 5000000000000000000000),
    (51413881233961182519 / 10000000000000000000000),
    (2673521824164781491 / 100000000000000000000),
    (231362465552675321337 / 2500000000000000000000),
    (606683798560461953727 / 5000000000000000000000),
    (82262209974277892031 / 10000000000000000000000),
    (466152523187574721509 / 10000000000000000000000),
    (369108822358611739503 / 1250000000000000000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
  hedge := ⟨(3 / 5), 0, Sum.elim ![
    0,
    0,
    0,
    (133000000000001 / 100000000000000),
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
    (-37 / 25),
    0,
    (-194999999999999 / 100000000000000),
    (7 / 10),
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (304882262166567420724886071431105397 / 500000000000000000000000000000000000)
  upper := (118599200000000223 / 194500000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 39) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    4,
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
    (2188778914173790360502363551325460811 / 7269243053335439029064196720)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (3665147969151490239 / 99009900990100000000),
    (12726208226203263 / 6188118811881250000),
    (447962529562948917 / 9900990099010000000),
    (610857994858746723 / 99009900990100000000),
    (81447732647898903 / 19801980198020000000),
    (7890249100256914149 / 99009900990100000000),
    (839929742930405457 / 49504950495050000000),
    (1832573984576240169 / 99009900990100000000),
    (4835959125964170633 / 49504950495050000000),
    (509048329049120619 / 99009900990100000000),
    (26470513110542391 / 990099009901000000),
    (16671332776349046807 / 99009900990100000000),
    (12938311696659455997 / 99009900990100000000),
    (26232957223649633061 / 99009900990100000000),
    (22246391141 / 156250000000000000000),
    (296124184299 / 312500000000000000000),
    (616966580977 / 5000000000000000000000),
    (26735218509 / 200000000000000000000),
    (771208226221 / 5000000000000000000000),
    (822622107969 / 5000000000000000000000),
    (1953727506427 / 10000000000000000000000),
    (2159383033419 / 10000000000000000000000),
    (2467866323907 / 10000000000000000000000),
    (719794344473 / 2500000000000000000000),
    (555269922879 / 2000000000000000000000),
    (1799485861183 / 5000000000000000000000),
    (3907455012853 / 10000000000000000000000),
    (4524421593831 / 10000000000000000000000),
    (987146529563 / 2000000000000000000000),
    (555269922879 / 1000000000000000000000),
    (616966580977 / 1000000000000000000000),
    (6169665809769 / 10000000000000000000000),
    (5861182519279 / 10000000000000000000000),
    (5861182519281 / 10000000000000000000000),
    (4730077120821 / 10000000000000000000000),
    (3770130193217 / 2000000000000000000000),
    (235923376731 / 2500000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 39) where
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
  lower := (-5850774008981399874237345708834533903 / 9900990099010000000000000000000000000)
  upper := (-574677649999999907 / 972500000000000000)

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
    upper.upper + lower.upper = (2289793750000151 / 121562500000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((571056454761862137 / 972500000000000000), (148791718253968711 / 243125000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((571056454761862137 / 972500000000000000) : ℚ) : ℝ) (((148791718253968711 / 243125000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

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
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (1361532003824400373966717264449751120626010101 / 3862550233516754303790594125000000000)]
  mass := ![
    (289228049831961897 / 20202020202020000000),
    (7545724693917499781 / 101010101010100000000),
    (4035952581712190951 / 101010101010100000000),
    (254101793977163853 / 6313131313131250000),
    (1543158340066396243 / 101010101010100000000),
    (4599798898273727729 / 50505050505050000000),
    (535561262853478227 / 3156565656565625000),
    (14151800642672901249 / 101010101010100000000),
    (7348549691517532653 / 101010101010100000000),
    (3791124575835218509 / 12626262626262500000),
    (841318056555506219 / 20202020202020000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (4627249357327 / 5000000000000050000000),
    (73264781491 / 125000000000001250000),
    (8226221079691 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(300000000000001 / 500000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-12457142857143 / 10000000000000),
    (-642857142857 / 25000000000000),
    0,
    (21428571428571 / 100000000000000),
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
  lower := (19337568668261408195218372607084706901931304043 / 31565656565656565656565656562500000000000000000)
  upper := (1163607979910717 / 1899414062500000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 24) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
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
    (3697142904110406688837784508163279 / 10488479262669600000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (8152604777536327647 / 99009900990100000000),
    (610857994858746723 / 24752475247525000000),
    (5497721953726740309 / 99009900990100000000),
    (1578049820052174909 / 99009900990100000000),
    (1113543219794270661 / 12376237623762500000),
    (7163037201616161921 / 49504950495050000000),
    (611234138944094193 / 3414134516900000000),
    (5601349649284522749 / 99009900990100000000),
    (33359027820418629351 / 99009900990100000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (694087403599 / 1000000000000010000000),
    (1789203084833 / 2000000000000020000000),
    (11105398457583 / 10000000000000100000000),
    (4627249357327 / 5000000000000050000000),
    (73264781491 / 125000000000001250000),
    (8226221079691 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999879 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999997 / 50000000000000),
    (4500000000003 / 50000000000000),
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
  lower := (-117663261131437520990548323840653693 / 200000000000002000000000000000000000)
  upper := (-228855042857096461 / 389000000000000000)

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
    upper.upper + lower.upper = (47259357143091903 / 1945000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((571818835714284211 / 972500000000000000), (1163607979910717 / 1899414062500000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((571818835714284211 / 972500000000000000) : ℚ) : ℝ) (((1163607979910717 / 1899414062500000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (118 / 1945),
    (714 / 9725),
    (868 / 9725),
    (1059 / 9725),
    (1299 / 9725),
    (1596 / 9725),
    (1973 / 9725),
    (2433 / 9725),
    (3012 / 9725),
    (3709 / 9725)]
def ask : Fin 10 → ℚ := ![
    (596 / 9725),
    (721 / 9725),
    (35 / 389),
    (1067 / 9725),
    (1307 / 9725),
    (1607 / 9725),
    (1982 / 9725),
    (2468 / 9725),
    (3069 / 9725),
    (3783 / 9725)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (83 / 20),
    (427 / 100),
    (22 / 5),
    (4459999999999 / 1000000000000),
    (9 / 2),
    (231 / 50),
    (93 / 20),
    (19 / 4),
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
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (49100000977602654272241601299999937 / 183548387096718000000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (620740618096554153 / 6188118811881250000),
    (5711037443995565583 / 99009900990100000000),
    (450871377157622817 / 49504950495050000000),
    (501776210062435869 / 4950495049505000000),
    (585405578406340197 / 24752475247525000000),
    (4835959125964170633 / 49504950495050000000),
    (1832573984576240169 / 99009900990100000000),
    (172608341459065083 / 1707067258450000000),
    (13303129665811276269 / 99009900990100000000),
    (4615371516708660609 / 99009900990100000000),
    (3654542795629819203 / 12376237623762500000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (4987146529563 / 10000000000000100000000),
    (1953727506427 / 5000000000000050000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (4627249357327 / 5000000000000050000000),
    (73264781491 / 125000000000001250000),
    (8226221079691 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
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
    (9 / 500),
    0,
    0] ![
    0,
    0,
    0,
    0,
    0,
    (-194999999999999 / 100000000000000),
    0,
    0,
    (9 / 125),
    0], Empty.elim⟩
  law := upperLaw
  lower := (305480352501368772747837906431105397 / 500000000000005000000000000000000000)
  upper := (2376637142857144653 / 3890000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (17 / 4),
    (4269999999999 / 1000000000000),
    (22 / 5),
    (223 / 50),
    (9 / 2),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (19 / 4),
    (24 / 5),
    (49 / 10),
    (98200001955892585537610361300000587 / 367096774193436000000000000)]
  mass := ![
    (283500761716477503 / 19801980198020000000),
    (9781559430492325509 / 99009900990100000000),
    (6312199280205729339 / 99009900990100000000),
    (1578049820052174909 / 99009900990100000000),
    (1113543219794270661 / 12376237623762500000),
    (585405578406340197 / 24752475247525000000),
    (4835959125964170633 / 49504950495050000000),
    (1832573984576240169 / 99009900990100000000),
    (3665147969151490239 / 19801980198020000000),
    (422510113110542391 / 3960396039604000000),
    (14138817339331627173 / 49504950495050000000),
    (22246391141 / 156250000000001562500),
    (2018588095709 / 2000000000000020000000),
    (340616966581 / 1250000000000012500000),
    (3393316195373 / 10000000000000100000000),
    (2185089974293 / 5000000000000050000000),
    (5501285347043 / 10000000000000100000000),
    (4987146529563 / 10000000000000100000000),
    (1953727506427 / 5000000000000050000000),
    (3496143958869 / 5000000000000050000000),
    (11105398457583 / 10000000000000100000000),
    (4627249357327 / 5000000000000050000000),
    (73264781491 / 125000000000001250000),
    (8226221079691 / 10000000000000100000000),
    (4243137905299 / 2000000000000020000000),
    (235923376731 / 2500000000000025000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
  hedge := ⟨(-1199999999999913 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (3 / 50),
    (8999999999999 / 100000000000000),
    (-79999999999999 / 100000000000000),
    (21 / 10),
    (157 / 2000),
    (-471 / 1000),
    (121 / 400),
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
  lower := (-589815527101829210629559747459383047 / 1000000000000010000000000000000000000)
  upper := (-458876479999967269 / 778000000000000000)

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
    upper.upper + lower.upper = (20563685714327077 / 972500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((71472533035709293 / 121562500000000000), (148932392857143253 / 243125000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((71472533035709293 / 121562500000000000) : ℚ) : ℝ) (((148932392857143253 / 243125000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row05.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row05
