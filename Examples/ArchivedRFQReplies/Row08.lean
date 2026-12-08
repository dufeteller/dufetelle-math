import Examples.ArchivedRFQRanking.Row08
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row 8. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.Row08

open MathematicalFinance Probability DufetelleMath.MeasureTheory

namespace RunParticipationNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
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
    (28970000372710628503691235308099991919 / 82806451612932390000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (419201468125285276827 / 10000000000000000000000),
    (12269311262206886151 / 1000000000000000000000),
    (654363267317667261387 / 10000000000000000000000),
    (6390266282397336537 / 625000000000000000000),
    (6390266282397336537 / 312500000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (186084554143454439957 / 2000000000000000000000),
    (1257604404376055830479 / 10000000000000000000000),
    (235161799192281984561 / 2500000000000000000000),
    (961096048872739415163 / 10000000000000000000000),
    (756607527836024645979 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (5896365855481459101720293695871105773 / 5312499999999893750000000000000000000)
  upper := (21710835294119279493 / 19561000000000000000)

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
    (91 / 20),
    (23 / 5),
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
    (2897000037277615785303594049751300502487 / 8280645161293239000000000000000)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (963455531807744585577 / 10000000000000000000000),
    (214712947088570507643 / 10000000000000000000000),
    (419201468125285276827 / 10000000000000000000000),
    (12269311262206886151 / 1000000000000000000000),
    (112468686570213123051 / 2500000000000000000000),
    (511221302591886922959 / 10000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (186084554143454439957 / 2000000000000000000000),
    (1482541777516482076581 / 10000000000000000000000),
    (102244260518257384593 / 10000000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (756607527836024645979 / 5000000000000000000000),
    (756607527836024645979 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-23547633045534045931189652619309069073 / 21249999999999575000000000000000000000)
  upper := (-5419002941176438431 / 4890250000000000000)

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
    upper.upper + lower.upper = (34823529413525769 / 19561000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((43352023529398104587 / 39122000000000000000), (2171083529411771743 / 1956100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((43352023529398104587 / 39122000000000000000) : ℚ) : ℝ) (((2171083529411771743 / 1956100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget10

namespace RunParticipationNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.chosen strikes bid ask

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
    (5235000080132040100763554875849685509391 / 16561290322586146774193548270440)]
  mass := ![
    (60953309155166902353 / 4999999999999900000000),
    (972106969236230210427 / 9999999999999800000000),
    (37830376391796232299 / 999999999999980000000),
    (531670154695598399877 / 9999999999999800000000),
    (112468686570213123051 / 2499999999999950000000),
    (362967124840228715301 / 4999999999999900000000),
    (83301685466983137 / 558035714285703125),
    (1001993753080062369 / 9999999999999800000),
    (57512396541576028833 / 1249999999999975000000),
    (12269311262206886151 / 199999999999996000000),
    (961096048872739415163 / 9999999999999800000000),
    (2290782656914273201779 / 9999999999999800000000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (4575430703951 / 4999999999999950000000),
    (528262017961 / 833333333333325000000),
    (297147385103 / 312499999999996875000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (4718524104047713880604193038058274629 / 4249999999999872500000000000850000000)
  upper := (2171742352941181391 / 1956100000000000000)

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
    (52350000801310860307757453 / 165612903225864780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (9819262315517476873 / 101010101010100000000),
    (2375371709012949339 / 50505050505050000000),
    (64548144266639763 / 2525252525252500000),
    (6403175911252078631 / 50505050505050000000),
    (929493277439410567 / 50505050505050000000),
    (6609729972905729913 / 50505050505050000000),
    (619662184957923543 / 101010101010100000000),
    (7849054342825617403 / 50505050505050000000),
    (7642500281171966121 / 50505050505050000000),
    (23139218756709830321 / 101010101010100000000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (4575430703951 / 4999999999999950000000),
    (528262017961 / 833333333333325000000),
    (297147385103 / 312499999999996875000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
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
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-470482337313834987630989 / 424999999999995750000000)
  upper := (-18406209999999974871 / 16626850000000000000)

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
    upper.upper + lower.upper = (21440000000026781 / 6650740000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((10827182352940394203 / 9780500000000000000), (2171742352941181977 / 1956100000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((10827182352940394203 / 9780500000000000000) : ℚ) : ℝ) (((2171742352941181977 / 1956100000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget1

namespace RunParticipationNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.chosen strikes bid ask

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
    (47020202888211230209582042859878704829 / 167285760834205175627240142780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (327540455137726729 / 6313131313131250000),
    (9157230066628708519 / 101010101010100000000),
    (963918954382022481 / 12626262626262500000),
    (64548144266639763 / 6313131313131250000),
    (17212838471106967103 / 101010101010100000000),
    (19002973672102584611 / 101010101010100000000),
    (6781858357616769281 / 50505050505050000000),
    (361469607893384693 / 50505050505050000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999800000000),
    (649595152049 / 624999999999987500000),
    (402586779817 / 1249999999999975000000),
    (2147129492357 / 4999999999999900000000),
    (3885281938551 / 9999999999999800000000),
    (122693113849 / 399999999999992000000),
    (1134911303103 / 1999999999999960000000),
    (4473186442411 / 4999999999999900000000),
    (5751239711671 / 4999999999999900000000),
    (4575430703951 / 4999999999999900000000),
    (1584786053883 / 2499999999999950000000),
    (297147385103 / 312499999999993750000),
    (297147385103 / 312499999999993750000),
    (2574708397717 / 1999999999999960000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(594117647058847 / 500000000000000), 0, Sum.elim ![
    (1 / 100000000000000),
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
  lower := (476474008523749573876380669359819193 / 429292929292916414141414141500000000)
  upper := (10855417647059262957 / 9780500000000000000)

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
    (47020202888246795663771842148569621033 / 167285760834205175627240142780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (312413018250617261 / 5050505050505000000),
    (877854762026502797 / 20202020202020000000),
    (1652432493226179953 / 12626262626262500000),
    (3317774615306091899 / 12626262626262500000),
    (1187685854505969619 / 50505050505050000000),
    (629989888042525299 / 10101010101010000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999800000000),
    (649595152049 / 624999999999987500000),
    (402586779817 / 1249999999999975000000),
    (2147129492357 / 4999999999999900000000),
    (3885281938551 / 9999999999999800000000),
    (122693113849 / 399999999999992000000),
    (1134911303103 / 1999999999999960000000),
    (4473186442411 / 4999999999999900000000),
    (5751239711671 / 4999999999999900000000),
    (4575430703951 / 4999999999999900000000),
    (1584786053883 / 2499999999999950000000),
    (297147385103 / 312499999999993750000),
    (297147385103 / 312499999999993750000),
    (2574708397717 / 1999999999999960000000),
    (60474889257 / 1428571428571400000000)]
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-475709758495631281438181231725973657 / 429292929292916414141414141500000000)
  upper := (-3684921999999995217 / 3325370000000000000)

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
    upper.upper + lower.upper = (296000000007709419 / 166268500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((1842460999999995883 / 1662685000000000000), (10855417647060804957 / 9780500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1842460999999995883 / 1662685000000000000) : ℚ) : ℝ) (((10855417647060804957 / 9780500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationNeighborsBudget2

namespace RunParticipationFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 40) where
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
    (28970000372710628503691235308099991919 / 82806451612932390000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (419201468125285276827 / 10000000000000000000000),
    (12269311262206886151 / 1000000000000000000000),
    (654363267317667261387 / 10000000000000000000000),
    (6390266282397336537 / 625000000000000000000),
    (6390266282397336537 / 312500000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (186084554143454439957 / 2000000000000000000000),
    (1257604404376055830479 / 10000000000000000000000),
    (235161799192281984561 / 2500000000000000000000),
    (961096048872739415163 / 10000000000000000000000),
    (756607527836024645979 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (5896365855481459101720293695871105773 / 5312499999999893750000000000000000000)
  upper := (21710835294119279493 / 19561000000000000000)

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
    (91 / 20),
    (23 / 5),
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
    (2897000037277615785303594049751300502487 / 8280645161293239000000000000000)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (963455531807744585577 / 10000000000000000000000),
    (214712947088570507643 / 10000000000000000000000),
    (419201468125285276827 / 10000000000000000000000),
    (12269311262206886151 / 1000000000000000000000),
    (112468686570213123051 / 2500000000000000000000),
    (511221302591886922959 / 10000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (186084554143454439957 / 2000000000000000000000),
    (1482541777516482076581 / 10000000000000000000000),
    (102244260518257384593 / 10000000000000000000000),
    (30673278155567215377 / 5000000000000000000000),
    (756607527836024645979 / 5000000000000000000000),
    (756607527836024645979 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-23547633045534045931189652619309069073 / 21249999999999575000000000000000000000)
  upper := (-5419002941176438431 / 4890250000000000000)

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
    upper.upper + lower.upper = (34823529413525769 / 19561000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.certificate.replyBounds market bid ask =
    ((1151538124999998993 / 1039178125000000000), (43421670588235430143 / 39122000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((1151538124999998993 / 1039178125000000000) : ℚ) : ℝ) (((43421670588235430143 / 39122000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget10

namespace RunParticipationFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.chosen strikes bid ask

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
    (5235000080132040100763554875849685509391 / 16561290322586146774193548270440)]
  mass := ![
    (60953309155166902353 / 4999999999999900000000),
    (972106969236230210427 / 9999999999999800000000),
    (37830376391796232299 / 999999999999980000000),
    (531670154695598399877 / 9999999999999800000000),
    (112468686570213123051 / 2499999999999950000000),
    (362967124840228715301 / 4999999999999900000000),
    (83301685466983137 / 558035714285703125),
    (1001993753080062369 / 9999999999999800000),
    (57512396541576028833 / 1249999999999975000000),
    (12269311262206886151 / 199999999999996000000),
    (961096048872739415163 / 9999999999999800000000),
    (2290782656914273201779 / 9999999999999800000000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (4575430703951 / 4999999999999950000000),
    (528262017961 / 833333333333325000000),
    (297147385103 / 312499999999996875000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (4718524104047713880604193038058274629 / 4249999999999872500000000000850000000)
  upper := (2171742352941181391 / 1956100000000000000)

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
    (52350000801310860307757453 / 165612903225864780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (9819262315517476873 / 101010101010100000000),
    (2375371709012949339 / 50505050505050000000),
    (64548144266639763 / 2525252525252500000),
    (6403175911252078631 / 50505050505050000000),
    (929493277439410567 / 50505050505050000000),
    (6609729972905729913 / 50505050505050000000),
    (619662184957923543 / 101010101010100000000),
    (7849054342825617403 / 50505050505050000000),
    (7642500281171966121 / 50505050505050000000),
    (23139218756709830321 / 101010101010100000000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (4575430703951 / 4999999999999950000000),
    (528262017961 / 833333333333325000000),
    (297147385103 / 312499999999996875000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(-101 / 85), 0, Sum.elim ![
    0,
    0,
    (4705882352941 / 20000000000000),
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
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-470482337313834987630989 / 424999999999995750000000)
  upper := (-18406209999999974871 / 16626850000000000000)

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
    upper.upper + lower.upper = (21440000000026781 / 6650740000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.certificate.replyBounds market bid ask =
    ((9203104999999995111 / 8313425000000000000), (434348470588236657 / 391220000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((9203104999999995111 / 8313425000000000000) : ℚ) : ℝ) (((434348470588236657 / 391220000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget1

namespace RunParticipationFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.chosen strikes bid ask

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
    (47020202888211230209582042859878704829 / 167285760834205175627240142780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (327540455137726729 / 6313131313131250000),
    (9157230066628708519 / 101010101010100000000),
    (963918954382022481 / 12626262626262500000),
    (64548144266639763 / 6313131313131250000),
    (17212838471106967103 / 101010101010100000000),
    (19002973672102584611 / 101010101010100000000),
    (6781858357616769281 / 50505050505050000000),
    (361469607893384693 / 50505050505050000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999800000000),
    (649595152049 / 624999999999987500000),
    (402586779817 / 1249999999999975000000),
    (2147129492357 / 4999999999999900000000),
    (3885281938551 / 9999999999999800000000),
    (122693113849 / 399999999999992000000),
    (1134911303103 / 1999999999999960000000),
    (4473186442411 / 4999999999999900000000),
    (5751239711671 / 4999999999999900000000),
    (4575430703951 / 4999999999999900000000),
    (1584786053883 / 2499999999999950000000),
    (297147385103 / 312499999999993750000),
    (297147385103 / 312499999999993750000),
    (2574708397717 / 1999999999999960000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(594117647058847 / 500000000000000), 0, Sum.elim ![
    (1 / 100000000000000),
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
  lower := (476474008523749573876380669359819193 / 429292929292916414141414141500000000)
  upper := (10855417647059262957 / 9780500000000000000)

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
    (47020202888246795663771842148569621033 / 167285760834205175627240142780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (312413018250617261 / 5050505050505000000),
    (877854762026502797 / 20202020202020000000),
    (1652432493226179953 / 12626262626262500000),
    (3317774615306091899 / 12626262626262500000),
    (1187685854505969619 / 50505050505050000000),
    (629989888042525299 / 10101010101010000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999800000000),
    (649595152049 / 624999999999987500000),
    (402586779817 / 1249999999999975000000),
    (2147129492357 / 4999999999999900000000),
    (3885281938551 / 9999999999999800000000),
    (122693113849 / 399999999999992000000),
    (1134911303103 / 1999999999999960000000),
    (4473186442411 / 4999999999999900000000),
    (5751239711671 / 4999999999999900000000),
    (4575430703951 / 4999999999999900000000),
    (1584786053883 / 2499999999999950000000),
    (297147385103 / 312499999999993750000),
    (297147385103 / 312499999999993750000),
    (2574708397717 / 1999999999999960000000),
    (60474889257 / 1428571428571400000000)]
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
    (-47058823529411 / 100000000000000),
    0,
    0,
    0,
    (11764705882353 / 25000000000000),
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-475709758495631281438181231725973657 / 429292929292916414141414141500000000)
  upper := (-3684921999999995217 / 3325370000000000000)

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
    upper.upper + lower.upper = (296000000007709419 / 166268500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.certificate.replyBounds market bid ask =
    ((4335202352941168521 / 3912200000000000000), (1085541764706201001 / 978050000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4335202352941168521 / 3912200000000000000) : ℚ) : ℝ) (((1085541764706201001 / 978050000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunParticipationFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunParticipationFixedBudget2

namespace RunNoteNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.chosen strikes bid ask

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
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (9038384015648746122619971270403217407 / 33457152166841035125448028556)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (8476660914771773843 / 101010101010100000000),
    (4131081233065954933 / 101010101010100000000),
    (103277030826825641 / 50505050505050000000),
    (103277030826825641 / 50505050505050000000),
    (10121149021010731 / 202020202020200000),
    (5886790757118960527 / 101010101010100000000),
    (64548144266639763 / 6313131313131250000),
    (154915546239733411 / 101010101010100000000),
    (382125014058547801 / 4040404040404000000),
    (3511419048107021289 / 101010101010100000000),
    (413108123306292463 / 101010101010100000000),
    (12393243699197864799 / 101010101010100000000),
    (382125014058547801 / 2525252525252500000),
    (8881824651093873813 / 101010101010100000000),
    (4337635294717586013 / 101010101010100000000),
    (3511419048105001087 / 101010101010100000000),
    (1673604284545775169 / 10101010101010000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (437342134585209519964213882379883039 / 414141414141401717171717171800000000)
  upper := (20656831707317100441 / 19561000000000000000)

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
    (7637419064145625999309915518493749552332434277 / 28271236467372215112501239100000000000)]
  mass := ![
    (603498110447197053 / 49504950495050000000),
    (8308806243192134757 / 99009900990100000000),
    (4049277644292371667 / 99009900990100000000),
    (101231941107482559 / 49504950495050000000),
    (63269963192052837 / 3094059405940625000),
    (63269963192052837 / 3094059405940625000),
    (101231941107482559 / 24752475247525000000),
    (6478844230867992687 / 99009900990100000000),
    (121478329328781051 / 4950495049505000000),
    (55852105438508643 / 682826903380000000),
    (3441885997649456511 / 99009900990100000000),
    (404927764428940137 / 99009900990100000000),
    (12147832932877115001 / 99009900990100000000),
    (374558182096992399 / 2475247524752500000),
    (8705946935230628787 / 99009900990100000000),
    (4251741526505356587 / 99009900990100000000),
    (3441885997647476313 / 99009900990100000000),
    (16404636056439776409 / 99009900990100000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-2123757820914556924259701473523402549 / 2029702970297009405940594059000000000)
  upper := (-1637395317073167683 / 1564880000000000000)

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
    upper.upper + lower.upper = (378780487805008807 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget10

namespace RunNoteNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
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
    (93 / 20),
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
    (28970000372722459193708436388640097113599 / 82806451612932390000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (961882543184474471967 / 10000000000000000000000),
    (10224426051855738459 / 5000000000000000000000),
    (736158675732313169061 / 10000000000000000000000),
    (163590816829391815347 / 10000000000000000000000),
    (357854911814350846071 / 10000000000000000000000),
    (673108048412619448563 / 5000000000000000000000),
    (8009133740608661793 / 250000000000000000000),
    (2453606641789633336743 / 10000000000000000000000),
    (174198658858313393997 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (7890831942351936251204539420021569359 / 7454545454545380000000000000000000000)
  upper := (20705831707317088461 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (93 / 20),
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
    (57940000746021038034988999192750431405876233332871 / 165612903225864780000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (961882543184474471967 / 10000000000000000000000),
    (19170798847192009611 / 2500000000000000000000),
    (3005981259240187107 / 40000000000000000000),
    (112468686570213123051 / 2500000000000000000000),
    (303324639537853574289 / 2000000000000000000000),
    (47713988241960112809 / 10000000000000000000000),
    (260697303256726941363 / 1000000000000000000000),
    (148637593728724047849 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-19440253722016568954497137182799341153 / 18636363636363450000000000000000000000)
  upper := (-1673191533333322240429 / 1604002000000000000000)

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
    upper.upper + lower.upper = (24686666666679013373 / 1604002000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget1

namespace RunNoteNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (47 / 10),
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
    (14485000186396193026494094 / 41403225806466195)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (1086148644429813447087 / 10000000000000000000000),
    (30673278155567215377 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (14314196472558033843 / 2000000000000000000000),
    (357854911814350846071 / 5000000000000000000000),
    (1615459316190306676551 / 10000000000000000000000),
    (10224426051855738459 / 2000000000000000000000),
    (2569739081028508932741 / 10000000000000000000000),
    (58066219619437797999 / 2500000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1100000000000283 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902451 / 100000000000000),
    (100000000000007 / 100000000000000),
    (-50000000000001 / 50000000000000),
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
  lower := (13562367400917415117933 / 12812500000000000000000)
  upper := (20705831707322519403 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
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
    (47 / 10),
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
    (57366337372447478646981327137549287939 / 163973171510758847652507186780)]
  mass := ![
    (148927759513692687 / 12376237623762500000),
    (10753946974552608387 / 99009900990100000000),
    (404927764428940137 / 99009900990100000000),
    (354311793875693907 / 24752475247525000000),
    (63269963192052837 / 3094059405940625000),
    (6276380348653027569 / 99009900990100000000),
    (1316015234395293069 / 99009900990100000000),
    (3003214252850035389 / 19801980198020000000),
    (472415725167921909 / 99009900990100000000),
    (6698180103266713149 / 24752475247525000000),
    (490553114616250983 / 24752475247525000000),
    (11530318092119590203 / 99009900990100000000),
    (4962895912785891861 / 24752475247525000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(-2749999999999999 / 2500000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (66666666666667 / 100000000000000),
    (-58333333333333 / 25000000000000),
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
  lower := (-84690214234528582941543754793965159 / 81188118811882000000000000000000000)
  upper := (-51011936991869857389 / 48902500000000000000)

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
    upper.upper + lower.upper = (1505284552872882237 / 97805000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteNeighborsBudget2

namespace RunNoteFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.chosen strikes bid ask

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
    (21 / 5),
    (17 / 4),
    (43 / 10),
    (217 / 50),
    (22 / 5),
    (89 / 20),
    (9 / 2),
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
    (9038384015648746122619971270403217407 / 33457152166841035125448028556)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (8476660914771773843 / 101010101010100000000),
    (4131081233065954933 / 101010101010100000000),
    (103277030826825641 / 50505050505050000000),
    (103277030826825641 / 50505050505050000000),
    (10121149021010731 / 202020202020200000),
    (5886790757118960527 / 101010101010100000000),
    (64548144266639763 / 6313131313131250000),
    (154915546239733411 / 101010101010100000000),
    (382125014058547801 / 4040404040404000000),
    (3511419048107021289 / 101010101010100000000),
    (413108123306292463 / 101010101010100000000),
    (12393243699197864799 / 101010101010100000000),
    (382125014058547801 / 2525252525252500000),
    (8881824651093873813 / 101010101010100000000),
    (4337635294717586013 / 101010101010100000000),
    (3511419048105001087 / 101010101010100000000),
    (1673604284545775169 / 10101010101010000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (437342134585209519964213882379883039 / 414141414141401717171717171800000000)
  upper := (20656831707317100441 / 19561000000000000000)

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
    (7637419064145625999309915518493749552332434277 / 28271236467372215112501239100000000000)]
  mass := ![
    (603498110447197053 / 49504950495050000000),
    (8308806243192134757 / 99009900990100000000),
    (4049277644292371667 / 99009900990100000000),
    (101231941107482559 / 49504950495050000000),
    (63269963192052837 / 3094059405940625000),
    (63269963192052837 / 3094059405940625000),
    (101231941107482559 / 24752475247525000000),
    (6478844230867992687 / 99009900990100000000),
    (121478329328781051 / 4950495049505000000),
    (55852105438508643 / 682826903380000000),
    (3441885997649456511 / 99009900990100000000),
    (404927764428940137 / 99009900990100000000),
    (12147832932877115001 / 99009900990100000000),
    (374558182096992399 / 2475247524752500000),
    (8705946935230628787 / 99009900990100000000),
    (4251741526505356587 / 99009900990100000000),
    (3441885997647476313 / 99009900990100000000),
    (16404636056439776409 / 99009900990100000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-2123757820914556924259701473523402549 / 2029702970297009405940594059000000000)
  upper := (-1637395317073167683 / 1564880000000000000)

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
    upper.upper + lower.upper = (378780487805008807 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget10

namespace RunNoteFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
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
    (93 / 20),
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
    (28970000372722459193708436388640097113599 / 82806451612932390000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (961882543184474471967 / 10000000000000000000000),
    (10224426051855738459 / 5000000000000000000000),
    (736158675732313169061 / 10000000000000000000000),
    (163590816829391815347 / 10000000000000000000000),
    (357854911814350846071 / 10000000000000000000000),
    (673108048412619448563 / 5000000000000000000000),
    (8009133740608661793 / 250000000000000000000),
    (2453606641789633336743 / 10000000000000000000000),
    (174198658858313393997 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (7890831942351936251204539420021569359 / 7454545454545380000000000000000000000)
  upper := (20705831707317088461 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (21 / 5),
    (4339999999999 / 1000000000000),
    (22 / 5),
    (91 / 20),
    (93 / 20),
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
    (57940000746021038034988999192750431405876233332871 / 165612903225864780000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (961882543184474471967 / 10000000000000000000000),
    (19170798847192009611 / 2500000000000000000000),
    (3005981259240187107 / 40000000000000000000),
    (112468686570213123051 / 2500000000000000000000),
    (303324639537853574289 / 2000000000000000000000),
    (47713988241960112809 / 10000000000000000000000),
    (260697303256726941363 / 1000000000000000000000),
    (148637593728724047849 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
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
  lower := (-19440253722016568954497137182799341153 / 18636363636363450000000000000000000000)
  upper := (-1673191533333322240429 / 1604002000000000000000)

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
    upper.upper + lower.upper = (24686666666679013373 / 1604002000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget1

namespace RunNoteFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 27) where
  node := ![
    0,
    (39 / 10),
    (79 / 20),
    (81 / 20),
    (41 / 10),
    (83 / 20),
    (87 / 20),
    (22 / 5),
    (91 / 20),
    (47 / 10),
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
    (14485000186396193026494094 / 41403225806466195)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (1086148644429813447087 / 10000000000000000000000),
    (30673278155567215377 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (14314196472558033843 / 2000000000000000000000),
    (357854911814350846071 / 5000000000000000000000),
    (1615459316190306676551 / 10000000000000000000000),
    (10224426051855738459 / 2000000000000000000000),
    (2569739081028508932741 / 10000000000000000000000),
    (58066219619437797999 / 2500000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(1100000000000283 / 1000000000000000), 0, Sum.elim ![
    0,
    0,
    (-24390243902451 / 100000000000000),
    (100000000000007 / 100000000000000),
    (-50000000000001 / 50000000000000),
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
  lower := (13562367400917415117933 / 12812500000000000000000)
  upper := (20705831707322519403 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 28) where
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
    (47 / 10),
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
    (57366337372447478646981327137549287939 / 163973171510758847652507186780)]
  mass := ![
    (148927759513692687 / 12376237623762500000),
    (10753946974552608387 / 99009900990100000000),
    (404927764428940137 / 99009900990100000000),
    (354311793875693907 / 24752475247525000000),
    (63269963192052837 / 3094059405940625000),
    (6276380348653027569 / 99009900990100000000),
    (1316015234395293069 / 99009900990100000000),
    (3003214252850035389 / 19801980198020000000),
    (472415725167921909 / 99009900990100000000),
    (6698180103266713149 / 24752475247525000000),
    (490553114616250983 / 24752475247525000000),
    (11530318092119590203 / 99009900990100000000),
    (4962895912785891861 / 24752475247525000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 28) where
  hedge := ⟨(-2749999999999999 / 2500000000000000), 0, Sum.elim ![
    0,
    0,
    (24390243902439 / 100000000000000),
    (66666666666667 / 100000000000000),
    (-58333333333333 / 25000000000000),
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
  lower := (-84690214234528582941543754793965159 / 81188118811882000000000000000000000)
  upper := (-51011936991869857389 / 48902500000000000000)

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
    upper.upper + lower.upper = (1505284552872882237 / 97805000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.certificate.replyBounds market bid ask =
    ((4080954959349423607 / 3912200000000000000), (258822896341463419 / 244512500000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((4080954959349423607 / 3912200000000000000) : ℚ) : ℝ) (((258822896341463419 / 244512500000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunNoteFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunNoteFixedBudget2

namespace RunCouloirNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.chosen strikes bid ask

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
    (4569999999999 / 1000000000000),
    (93 / 20),
    (47 / 10),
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
    (72425000932757546874418308835737711642696299999287 / 207016129032330975000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (460099172332708230663 / 10000000000000000000000),
    (40897704207322953837 / 10000000000000000000000),
    (81795408414745907673 / 10000000000000000000000),
    (460099172332708230663 / 5000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (81795408414745907673 / 5000000000000000000000),
    (388528189969818061449 / 5000000000000000000000),
    (990491273771787163233 / 5000000000000000000000),
    (30928888806811108839 / 1000000000000000000000),
    (12269311262206886151 / 2000000000000000000000),
    (112468686570213123051 / 1000000000000000000000),
    (12269311262206886151 / 250000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (43110334213405039076481222366867747 / 781249999999984375000000000000000000)
  upper := (1079400000000012421 / 19561000000000000000)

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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (47 / 10),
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
    (72425000932234805046312419993907450060682233335761 / 207016129032330975000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (460099172332708230663 / 10000000000000000000000),
    (40897704207322953837 / 10000000000000000000000),
    (10224426051855738459 / 2500000000000000000000),
    (27265136138248635891 / 2500000000000000000000),
    (426017752159922435799 / 5000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (81795408414745907673 / 5000000000000000000000),
    (388528189969818061449 / 5000000000000000000000),
    (408977042073529538367 / 2500000000000000000000),
    (552119006799109876797 / 10000000000000000000000),
    (102244260518457384591 / 10000000000000000000000),
    (12269311262206886151 / 2000000000000000000000),
    (112468686570213123051 / 1000000000000000000000),
    (490772450488175446041 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-7955881674473147206174255776320229 / 390624999999992187500000000000000000)
  upper := (-25703225806451089 / 1262000000000000000)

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
    upper.upper + lower.upper = (1362000000000041083 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((324685714284935639 / 19561000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((324685714284935639 / 19561000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget10

namespace RunCouloirNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.chosen strikes bid ask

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
    (47 / 10),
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
    (775833347670417821212409158519054291 / 2760215053764413000000000000)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (64548144266639763 / 2525252525252500000),
    (2581925770666600621 / 101010101010100000000),
    (9191655743571320433 / 101010101010100000000),
    (4728612625704782361 / 101010101010100000000),
    (2650162380319588053 / 25252525252525000000),
    (22573408166394198907 / 101010101010100000000),
    (1363256806911876239 / 20202020202020000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (1380297530801 / 2499999999999975000000),
    (1687030315423 / 4999999999999950000000),
    (7259342569399 / 9999999999999900000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (12678288431063 / 9999999999999900000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (4917948958590982945657 / 83333333333332500000000)
  upper := (1154400000000009941 / 19561000000000000000)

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
    (47 / 10),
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
    (155166669532513835096274533509523423 / 552043010752882600000000000)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (64548144266639763 / 2525252525252500000),
    (2095048339626284071 / 20202020202020000000),
    (1630301700906073737 / 25252525252525000000),
    (603064090719864083 / 12626262626262500000),
    (2626187355306813053 / 101010101010100000000),
    (12614551622396906757 / 50505050505050000000),
    (1363256806911876239 / 20202020202020000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (1380297530801 / 2499999999999975000000),
    (1687030315423 / 4999999999999950000000),
    (7259342569399 / 9999999999999900000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (12678288431063 / 9999999999999900000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (-691609404620692396313 / 41666666666666250000000)
  upper := (-3246857142856977107 / 195610000000000000000)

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
    upper.upper + lower.upper = (8297142857143122303 / 195610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((3246857142856977107 / 195610000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3246857142856977107 / 195610000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget1

namespace RunCouloirNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 25) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (965666679108911732370507384080956083 / 2760215053764413000000000000)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (1086148644429813447087 / 10000000000000000000000),
    (12269311262206886151 / 200000000000000000000),
    (9055920217340796921 / 100000000000000000000),
    (1092552955253570338209 / 10000000000000000000000),
    (122419244067107547087 / 2500000000000000000000),
    (2430126977677829980209 / 10000000000000000000000),
    (46265527884644716527 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (122693113849 / 500000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (3450743827003 / 5000000000000000000000),
    (4089770461633 / 10000000000000000000000),
    (4728797096263 / 5000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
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
  lower := (14753846875772948836977 / 250000000000000000000000)
  upper := (1154400000000009941 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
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
    (89 / 20),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (19122112457425607910097295895417652287 / 54657723836919615884169062260)]
  mass := ![
    (148927759513692687 / 12376237623762500000),
    (10753946974552608387 / 99009900990100000000),
    (121478329328781051 / 1980198019802000000),
    (5133905584727280273 / 49504950495050000000),
    (4408326893540493 / 68282690338000000),
    (997857705200630769 / 24752475247525000000),
    (723808378917361683 / 19801980198020000000),
    (12211102896068177739 / 49504950495050000000),
    (458074533511333827 / 49504950495050000000),
    (11530318092119590203 / 99009900990100000000),
    (4962895912785891861 / 24752475247525000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (122693113849 / 500000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (3450743827003 / 5000000000000000000000),
    (4089770461633 / 10000000000000000000000),
    (4728797096263 / 5000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (-144853934326090859737208252379051 / 8535336292250000000000000000000000)
  upper := (-331971428571416399 / 19561000000000000000)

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
    upper.upper + lower.upper = (411214285714296771 / 9780500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((3246857142856977107 / 195610000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3246857142856977107 / 195610000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirNeighborsBudget2

namespace RunCouloirFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.chosen strikes bid ask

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
    (4569999999999 / 1000000000000),
    (93 / 20),
    (47 / 10),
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
    (72425000932757546874418308835737711642696299999287 / 207016129032330975000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (460099172332708230663 / 10000000000000000000000),
    (40897704207322953837 / 10000000000000000000000),
    (81795408414745907673 / 10000000000000000000000),
    (460099172332708230663 / 5000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (81795408414745907673 / 5000000000000000000000),
    (388528189969818061449 / 5000000000000000000000),
    (990491273771787163233 / 5000000000000000000000),
    (30928888806811108839 / 1000000000000000000000),
    (12269311262206886151 / 2000000000000000000000),
    (112468686570213123051 / 1000000000000000000000),
    (12269311262206886151 / 250000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 40) where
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
  lower := (43110334213405039076481222366867747 / 781249999999984375000000000000000000)
  upper := (1079400000000012421 / 19561000000000000000)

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
    (87 / 20),
    (22 / 5),
    (89 / 20),
    (457 / 100),
    (23 / 5),
    (93 / 20),
    (47 / 10),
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
    (72425000932234805046312419993907450060682233335761 / 207016129032330975000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (839189430562405610457 / 10000000000000000000000),
    (337406059710639369153 / 10000000000000000000000),
    (460099172332708230663 / 10000000000000000000000),
    (40897704207322953837 / 10000000000000000000000),
    (10224426051855738459 / 2500000000000000000000),
    (27265136138248635891 / 2500000000000000000000),
    (426017752159922435799 / 5000000000000000000000),
    (37830376391796232299 / 500000000000000000000),
    (81795408414745907673 / 5000000000000000000000),
    (388528189969818061449 / 5000000000000000000000),
    (408977042073529538367 / 2500000000000000000000),
    (552119006799109876797 / 10000000000000000000000),
    (102244260518457384591 / 10000000000000000000000),
    (12269311262206886151 / 2000000000000000000000),
    (112468686570213123051 / 1000000000000000000000),
    (490772450488175446041 / 10000000000000000000000),
    (265835077347749199939 / 2500000000000000000000),
    (117708704921812939011 / 2500000000000000000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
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
  lower := (-7955881674473147206174255776320229 / 390624999999992187500000000000000000)
  upper := (-25703225806451089 / 1262000000000000000)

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
    upper.upper + lower.upper = (1362000000000041083 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.certificate.replyBounds market bid ask =
    ((3246857142856977107 / 195610000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3246857142856977107 / 195610000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget10

namespace RunCouloirFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.chosen strikes bid ask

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
    (47 / 10),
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
    (775833347670417821212409158519054291 / 2760215053764413000000000000)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (64548144266639763 / 2525252525252500000),
    (2581925770666600621 / 101010101010100000000),
    (9191655743571320433 / 101010101010100000000),
    (4728612625704782361 / 101010101010100000000),
    (2650162380319588053 / 25252525252525000000),
    (22573408166394198907 / 101010101010100000000),
    (1363256806911876239 / 20202020202020000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (1380297530801 / 2499999999999975000000),
    (1687030315423 / 4999999999999950000000),
    (7259342569399 / 9999999999999900000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (12678288431063 / 9999999999999900000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (4917948958590982945657 / 83333333333332500000000)
  upper := (1154400000000009941 / 19561000000000000000)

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
    (47 / 10),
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
    (155166669532513835096274533509523423 / 552043010752882600000000000)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (633564862186573537 / 12626262626262500000),
    (2375371709012949339 / 25252525252525000000),
    (64548144266639763 / 2525252525252500000),
    (2095048339626284071 / 20202020202020000000),
    (1630301700906073737 / 25252525252525000000),
    (603064090719864083 / 12626262626262500000),
    (2626187355306813053 / 101010101010100000000),
    (12614551622396906757 / 50505050505050000000),
    (1363256806911876239 / 20202020202020000000),
    (3266781581335214163 / 12626262626262500000),
    (1211201252099 / 9999999999999900000000),
    (649595152049 / 624999999999993750000),
    (402586779817 / 1249999999999987500000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (1380297530801 / 2499999999999975000000),
    (1687030315423 / 4999999999999950000000),
    (7259342569399 / 9999999999999900000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (12678288431063 / 9999999999999900000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (-691609404620692396313 / 41666666666666250000000)
  upper := (-3246857142856977107 / 195610000000000000000)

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
    upper.upper + lower.upper = (8297142857143122303 / 195610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.certificate.replyBounds market bid ask =
    ((3246857142856977107 / 195610000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3246857142856977107 / 195610000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget1

namespace RunCouloirFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
    (81 / 20),
    (423 / 100),
    (17 / 4),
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
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (1448500018662308074755854253366674233 / 4140322580646619500000000000)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (1086148644429813447087 / 10000000000000000000000),
    (12269311262206886151 / 200000000000000000000),
    (127805325647846730741 / 5000000000000000000000),
    (181994783722752144573 / 2000000000000000000000),
    (114513571780564270743 / 2000000000000000000000),
    (428999876425101192849 / 5000000000000000000000),
    (1160898374635716137553 / 5000000000000000000000),
    (46265527884644716527 / 5000000000000000000000),
    (1164562127304078610503 / 10000000000000000000000),
    (501252487191375077961 / 2500000000000000000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (122693113849 / 500000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1380297530801 / 2500000000000000000000),
    (3374060630847 / 10000000000000000000000),
    (7259342569399 / 10000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 26) where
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
  lower := (14753846875772948836977 / 250000000000000000000000)
  upper := (1154400000000009941 / 19561000000000000000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def lowerLaw : RationalAtomicLaw (Fin 26) where
  node := ![
    0,
    (39 / 10),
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
    (87 / 20),
    (22 / 5),
    (9 / 2),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (57366337372275274344130033032787609939 / 163973171510758847652507186780)]
  mass := ![
    (148927759513692687 / 12376237623762500000),
    (10753946974552608387 / 99009900990100000000),
    (121478329328781051 / 1980198019802000000),
    (5133905584727280273 / 49504950495050000000),
    (4408326893540493 / 68282690338000000),
    (591122227537292517 / 12376237623762500000),
    (2574183645300737547 / 99009900990100000000),
    (12364758520963304643 / 49504950495050000000),
    (458074533511333827 / 49504950495050000000),
    (11530318092119590203 / 99009900990100000000),
    (4962895912785891861 / 24752475247525000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (122693113849 / 500000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1380297530801 / 2500000000000000000000),
    (3374060630847 / 10000000000000000000000),
    (7259342569399 / 10000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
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
  lower := (-4108570720519558789979039318992479 / 247524752475250000000000000000000000)
  upper := (-3246857142856977107 / 195610000000000000000)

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
    upper.upper + lower.upper = (8297142857143122303 / 195610000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.certificate.replyBounds market bid ask =
    ((3246857142856977107 / 195610000000000000000), (1154400000000009941 / 19561000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((3246857142856977107 / 195610000000000000000) : ℚ) : ℝ) (((1154400000000009941 / 19561000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunCouloirFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunCouloirFixedBudget2

namespace RunPortefeuilleNeighborsBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask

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
    (553712882152518715623429912928638048322560395989 / 2049664643884485595656339834750000000000)]
  mass := ![
    (603498110447197053 / 49504950495050000000),
    (8308806243192134757 / 99009900990100000000),
    (4049277644292371667 / 99009900990100000000),
    (101231941107482559 / 49504950495050000000),
    (101231941107482559 / 49504950495050000000),
    (167556316315525929 / 3414134516900000000),
    (2024638822146680883 / 99009900990100000000),
    (860471499412116603 / 9900990099010000000),
    (2885110321557807387 / 49504950495050000000),
    (303695823322447677 / 49504950495050000000),
    (6073916466438062451 / 49504950495050000000),
    (404927764428940137 / 99009900990100000000),
    (63269963192052837 / 3094059405940625000),
    (8604714994120175931 / 49504950495050000000),
    (5061597055367197257 / 99009900990100000000),
    (121478329328781051 / 9900990099010000000),
    (5264060937580182177 / 99009900990100000000),
    (275350879811837709 / 3960396039604000000),
    (12962750058791309997 / 99009900990100000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (152106560763096415553916512382565434539557437941 / 247524752475245049504950495000000000000000000000)
  upper := (601022000000001089 / 978050000000000000)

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
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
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
    (18641667032771435056294608622605700399369899999001 / 69005376344111705107526882206500000000000)]
  mass := ![
    (20317769718388967451 / 1666666666666700000000),
    (279729810187468536819 / 3333333333333400000000),
    (1531749221249174301 / 37453183520600000000),
    (3408142017285246153 / 1666666666666700000000),
    (3408142017285246153 / 1666666666666700000000),
    (95427976483820225619 / 1666666666666700000000),
    (3408142017285246153 / 833333333333350000000),
    (27265136138248635891 / 3333333333333400000000),
    (84138506051581597737 / 833333333333350000000),
    (36211508933584907043 / 1666666666666700000000),
    (11928497060481694869 / 416666666666675000000),
    (204488521036748102517 / 1666666666666700000000),
    (13632568069107651279 / 3333333333333400000000),
    (2130088760799112179 / 104166666666668750000),
    (68588858097744745497 / 333333333333340000000),
    (322353432467698976421 / 3333333333333400000000),
    (37773574024830922641 / 833333333333350000000),
    (476742265850477293821 / 3333333333333400000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-4925783873665346920911609502031148614868017693369 / 8333333333333333333333333330000000000000000000000)
  upper := (-578119549999999897 / 978050000000000000)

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
    upper.upper + lower.upper = (2862806250000149 / 122256250000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.certificate.replyBounds market bid ask =
    ((71828504464285613 / 122256250000000000), (6042696000000013061 / 9780500000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((71828504464285613 / 122256250000000000) : ℚ) : ℝ) (((6042696000000013061 / 9780500000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget10

namespace RunPortefeuilleNeighborsBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask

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
    (57940000746312671955882211918315673673719814288359 / 165612903225864780000000000000000000000000)]
  mass := ![
    (60953309155166902353 / 5000000000000000000000),
    (961882543184474471967 / 10000000000000000000000),
    (10224426051855738459 / 5000000000000000000000),
    (203027888743621092261 / 2500000000000000000000),
    (49661497966085015373 / 5000000000000000000000),
    (230779902312900953793 / 2000000000000000000000),
    (448414113987758815281 / 2000000000000000000000),
    (2100389237506007414901 / 10000000000000000000000),
    (217634211674957861487 / 10000000000000000000000),
    (1901743245641667353409 / 10000000000000000000000),
    (92147639792223592863 / 2500000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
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
  lower := (12356619801513594935686003106093297221962170662471 / 19999999999999800000000000000000000000000000000000)
  upper := (60426960000000173 / 97805000000000000)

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
    (72425000933558134088179671447454611598017542845921 / 207016129032330975000000000000000000000000)]
  mass := ![
    (15041703710882961387 / 1250000000000000000000),
    (243419989464900081009 / 2500000000000000000000),
    (12269311262206886151 / 1000000000000000000000),
    (86907621440623776903 / 1250000000000000000000),
    (52400183515698159603 / 2500000000000000000000),
    (1150247930831620576659 / 10000000000000000000000),
    (114111897899981009589 / 625000000000000000000),
    (2050362581466673980297 / 10000000000000000000000),
    (137649987303600113199 / 2000000000000000000000),
    (2163780679027492993347 / 10000000000000000000000),
    (1211201252099 / 9999999999999900000000),
    (2406672617807 / 2499999999999975000000),
    (21300887821 / 138888888888887500000),
    (122693113849 / 499999999999995000000),
    (2147129492357 / 4999999999999950000000),
    (169342058177 / 312499999999996875000),
    (163823191787 / 227272727272725000000),
    (4473186442411 / 4999999999999950000000),
    (5751239711671 / 4999999999999950000000),
    (3080108378917 / 2499999999999975000000),
    (6339144215531 / 4999999999999950000000),
    (297147385103 / 312499999999996875000),
    (2574708397717 / 1999999999999980000000),
    (141108074933 / 3333333333333300000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 24) where
  hedge := ⟨(-599999999999801 / 1000000000000000), 0, Sum.elim ![
    (-1 / 50000000000000),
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
  lower := (-14688104796641960921063643520627997936581337246849 / 24999999999999750000000000000000000000000000000000)
  upper := (-11492560714281867281 / 19561000000000000000)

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
    upper.upper + lower.upper = (592831285718167319 / 19561000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.certificate.replyBounds market bid ask =
    ((11492560714284178021 / 19561000000000000000), (60426960000000173 / 97805000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((11492560714284178021 / 19561000000000000000) : ℚ) : ℝ) (((60426960000000173 / 97805000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget1

namespace RunPortefeuilleNeighborsBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask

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
    (93 / 20),
    (47 / 10),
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
    (45191920079217575105757311097285955739 / 167285760834205175627240142780)]
  mass := ![
    (1228731853937933863 / 101010101010100000000),
    (4962593737670021723 / 50505050505050000000),
    (2685202801492416161 / 101010101010100000000),
    (3924527171412303651 / 101010101010100000000),
    (250815646292853613 / 50505050505050000000),
    (2095048339626284071 / 101010101010100000000),
    (2331110124372736907 / 20202020202020000000),
    (4529435494825846619 / 20202020202020000000),
    (21216052904101084999 / 101010101010100000000),
    (2198325370454119813 / 101010101010100000000),
    (12393243699195844597 / 101010101010100000000),
    (5269710497930167221 / 50505050505050000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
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
  lower := (1248143414294299028473168820463554519 / 2020202020202000000000000000000000000)
  upper := (60426960000000173 / 97805000000000000)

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
    (19 / 4),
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
    (44297030573091993990842587278049507939 / 163973171510758847652507186780)]
  mass := ![
    (148927759513692687 / 12376237623762500000),
    (10247787269016185691 / 99009900990100000000),
    (2125870763253173343 / 99009900990100000000),
    (3846813762077406549 / 99009900990100000000),
    (189809889576158511 / 12376237623762500000),
    (518813698175229303 / 24752475247525000000),
    (5694296687285745429 / 49504950495050000000),
    (1129820771286940689 / 6188118811881250000),
    (20300619618481920597 / 99009900990100000000),
    (11518748727425382861 / 99009900990100000000),
    (314542102724875971 / 49504950495050000000),
    (8045046976857450219 / 49504950495050000000),
    (1211201252099 / 10000000000000000000000),
    (2406672617807 / 2500000000000000000000),
    (191707990389 / 1250000000000000000000),
    (1431419661571 / 10000000000000000000000),
    (2044885230817 / 10000000000000000000000),
    (1635908184653 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (11502479423343 / 10000000000000000000000),
    (3080108378917 / 2500000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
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
  lower := (-1163414241318198572444482551620278719 / 1980198019802000000000000000000000000)
  upper := (-5746280357142843009 / 9780500000000000000)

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
    upper.upper + lower.upper = (296415642857174291 / 9780500000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.certificate.replyBounds market bid ask =
    ((11492560714285682239 / 19561000000000000000), (60426960000000173 / 97805000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((11492560714285682239 / 19561000000000000000) : ℚ) : ℝ) (((60426960000000173 / 97805000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleNeighbors.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleNeighborsBudget2

namespace RunPortefeuilleFixedBudget10

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.chosen strikes bid ask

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
    (553712882152518715623429912928638048322560395989 / 2049664643884485595656339834750000000000)]
  mass := ![
    (603498110447197053 / 49504950495050000000),
    (8308806243192134757 / 99009900990100000000),
    (4049277644292371667 / 99009900990100000000),
    (101231941107482559 / 49504950495050000000),
    (101231941107482559 / 49504950495050000000),
    (167556316315525929 / 3414134516900000000),
    (2024638822146680883 / 99009900990100000000),
    (860471499412116603 / 9900990099010000000),
    (2885110321557807387 / 49504950495050000000),
    (303695823322447677 / 49504950495050000000),
    (6073916466438062451 / 49504950495050000000),
    (404927764428940137 / 99009900990100000000),
    (63269963192052837 / 3094059405940625000),
    (8604714994120175931 / 49504950495050000000),
    (5061597055367197257 / 99009900990100000000),
    (121478329328781051 / 9900990099010000000),
    (5264060937580182177 / 99009900990100000000),
    (275350879811837709 / 3960396039604000000),
    (12962750058791309997 / 99009900990100000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 42) where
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
  lower := (152106560763096415553916512382565434539557437941 / 247524752475245049504950495000000000000000000000)
  upper := (601022000000001089 / 978050000000000000)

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
    (4269999999999 / 1000000000000),
    (87 / 20),
    (22 / 5),
    (223 / 50),
    (9 / 2),
    (91 / 20),
    (4619999999999 / 1000000000000),
    (237 / 50),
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
    (18641667032771435056294608622605700399369899999001 / 69005376344111705107526882206500000000000)]
  mass := ![
    (20317769718388967451 / 1666666666666700000000),
    (279729810187468536819 / 3333333333333400000000),
    (1531749221249174301 / 37453183520600000000),
    (3408142017285246153 / 1666666666666700000000),
    (3408142017285246153 / 1666666666666700000000),
    (95427976483820225619 / 1666666666666700000000),
    (3408142017285246153 / 833333333333350000000),
    (27265136138248635891 / 3333333333333400000000),
    (84138506051581597737 / 833333333333350000000),
    (36211508933584907043 / 1666666666666700000000),
    (11928497060481694869 / 416666666666675000000),
    (204488521036748102517 / 1666666666666700000000),
    (13632568069107651279 / 3333333333333400000000),
    (2130088760799112179 / 104166666666668750000),
    (68588858097744745497 / 333333333333340000000),
    (322353432467698976421 / 3333333333333400000000),
    (37773574024830922641 / 833333333333350000000),
    (476742265850477293821 / 3333333333333400000000),
    (1211201252099 / 9999999999999800000000),
    (2406672617807 / 2499999999999950000000),
    (191707990389 / 1249999999999975000000),
    (1431419661571 / 9999999999999800000000),
    (63902663463 / 312499999999993750000),
    (2147129492357 / 9999999999999800000000),
    (1124686876949 / 4999999999999900000000),
    (2760595061603 / 9999999999999800000000),
    (191707990389 / 624999999999987500000),
    (996881550023 / 2499999999999950000000),
    (1687030315423 / 4999999999999900000000),
    (5214457338583 / 9999999999999800000000),
    (63902663463 / 156249999999996875000),
    (6032411430909 / 9999999999999800000000),
    (1370073104647 / 1999999999999960000000),
    (1145135729257 / 1999999999999960000000),
    (1584786053883 / 2499999999999950000000),
    (1370073104647 / 1999999999999960000000),
    (5316701600123 / 9999999999999800000000),
    (4907724553959 / 9999999999999800000000),
    (3885281938549 / 9999999999999800000000),
    (1561557288473 / 1428571428571400000000),
    (60474889257 / 1428571428571400000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 41) where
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
  lower := (-4925783873665346920911609502031148614868017693369 / 8333333333333333333333333330000000000000000000000)
  upper := (-578119549999999897 / 978050000000000000)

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
    upper.upper + lower.upper = (2862806250000149 / 122256250000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.certificate.replyBounds market bid ask =
    ((5733843753967826527 / 9780500000000000000), (120667244444444829 / 195610000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((5733843753967826527 / 9780500000000000000) : ℚ) : ℝ) (((120667244444444829 / 195610000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget10.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget10

namespace RunPortefeuilleFixedBudget1

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.chosen strikes bid ask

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
    (413857148187336534996617707210596953023 / 1182949308756153341013824876460)]
  mass := ![
    (60953309155166902353 / 4999999999999900000000),
    (150456361824336366711 / 1999999999999960000000),
    (27478145014318547109 / 624999999999987500000),
    (500996876539931184501 / 9999999999999800000000),
    (6938003392319965383 / 357142857142850000000),
    (587904497980654961403 / 4999999999999900000000),
    (2070446275497237037983 / 9999999999999800000000),
    (21812108910578908713 / 399999999999992000000),
    (1929008381780215989297 / 9999999999999800000000),
    (1901743245641667353409 / 9999999999999800000000),
    (92147639792223592863 / 2499999999999950000000),
    (1211201252099 / 10000000000000000000000),
    (649595152049 / 625000000000000000000),
    (402586779817 / 1250000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (323091866469 / 400000000000000000000),
    (1370073104647 / 2000000000000000000000),
    (8895250754051 / 10000000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 25) where
  hedge := ⟨(1200000000000001 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    0,
    (90714285714287 / 100000000000000),
    (-31383928571429 / 25000000000000),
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
  lower := (24696430646597681304994978763955421233 / 39999999999999200000000000000000000000)
  upper := (24154344000000018281 / 39122000000000000000)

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
    (91 / 20),
    (23 / 5),
    (47 / 10),
    (24 / 5),
    (49 / 10),
    (58525253279483763911176113701327533739 / 167285760834205175627240142780)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (8579937945597589383 / 101010101010100000000),
    (123932436991988749 / 5050505050505000000),
    (877854762026502797 / 12626262626262500000),
    (529294782986850097 / 25252525252525000000),
    (11618665967996167441 / 101010101010100000000),
    (1152645433333141511 / 6313131313131250000),
    (20710733146128020003 / 101010101010100000000),
    (1390403912157576901 / 20202020202020000000),
    (21856370495227201953 / 101010101010100000000),
    (1211201252099 / 10000000000000000000000),
    (649595152049 / 625000000000000000000),
    (402586779817 / 1250000000000000000000),
    (2147129492357 / 5000000000000000000000),
    (169342058177 / 312500000000000000000),
    (1802055109657 / 2500000000000000000000),
    (4473186442411 / 5000000000000000000000),
    (323091866469 / 400000000000000000000),
    (1370073104647 / 2000000000000000000000),
    (8895250754051 / 10000000000000000000000),
    (6339144215531 / 5000000000000000000000),
    (297147385103 / 312500000000000000000),
    (2574708397717 / 2000000000000000000000),
    (423324224799 / 10000000000000000000000)]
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
  lower := (-474767023729842865522779718491947027 / 808080808080800000000000000000000000)
  upper := (-11492560714283374679 / 19561000000000000000)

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
    upper.upper + lower.upper = (1169222571433268923 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.certificate.replyBounds market bid ask =
    ((574004226190473941 / 978050000000000000), (779214230414800679 / 1262000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((574004226190473941 / 978050000000000000) : ℚ) : ℝ) (((779214230414800679 / 1262000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget1.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget1

namespace RunPortefeuilleFixedBudget2

open DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed

def bid : Fin 10 → ℚ := ![
    (1024 / 19561),
    (1278 / 19561),
    (1608 / 19561),
    (2030 / 19561),
    (2578 / 19561),
    (3280 / 19561),
    (4170 / 19561),
    (5306 / 19561),
    (6694 / 19561),
    (8302 / 19561)]
def ask : Fin 10 → ℚ := ![
    (1036 / 19561),
    (1294 / 19561),
    (1626 / 19561),
    (2050 / 19561),
    (2600 / 19561),
    (3308 / 19561),
    (4208 / 19561),
    (5360 / 19561),
    (6754 / 19561),
    (8366 / 19561)]

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.chosen strikes bid ask

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def upperLaw : RationalAtomicLaw (Fin 29) where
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
    (144850001864777489456711969408474569851743900005111 / 414032258064653669354838706761000000000000)]
  mass := ![
    (60953309155166902353 / 4999999999999900000000),
    (972106969236230210427 / 9999999999999800000000),
    (91289518320004807671 / 4999999999999900000000),
    (14387228087227717689 / 249999999999995000000),
    (7485740502242594229 / 624999999999987500000),
    (1299962740876472461239 / 9999999999999800000000),
    (86907621440623776903 / 2499999999999950000000),
    (613465563110244307551 / 4999999999999900000000),
    (5842529172474707691 / 1428571428571400000000),
    (6390266282397336537 / 312499999999993750000),
    (1090605445529245435647 / 9999999999999800000000),
    (1547296475844935086821 / 9999999999999800000000),
    (1901743245641667353409 / 9999999999999800000000),
    (92147639792223592863 / 2499999999999950000000),
    (1211201252099 / 10000000000000100000000),
    (649595152049 / 625000000000006250000),
    (402586779817 / 1250000000000012500000),
    (2147129492357 / 5000000000000050000000),
    (169342058177 / 312500000000003125000),
    (1802055109657 / 2500000000000025000000),
    (3450743827003 / 5000000000000050000000),
    (4089770461633 / 10000000000000100000000),
    (6032411430909 / 10000000000000100000000),
    (1370073104647 / 2000000000000020000000),
    (8895250754051 / 10000000000000100000000),
    (6339144215531 / 5000000000000050000000),
    (297147385103 / 312500000000003125000),
    (2574708397717 / 2000000000000020000000),
    (423324224799 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def upper : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 29) where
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
  lower := (30780030228868427909226993510862660969982198767959 / 49999999999999499999999999990000000000000000000000)
  upper := (602088171428574647 / 978050000000000000)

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
    (975420887991315609342870174295663943689491919297 / 2788096013903419593787335713000000000000)]
  mass := ![
    (615689991466332347 / 50505050505050000000),
    (9819262315517476873 / 101010101010100000000),
    (123932436991988749 / 10101010101010000000),
    (877854762026502797 / 12626262626262500000),
    (529294782986850097 / 25252525252525000000),
    (11618665967996167441 / 101010101010100000000),
    (877854762026502797 / 25252525252525000000),
    (4905658964265632089 / 50505050505050000000),
    (10121149021010731 / 202020202020200000),
    (2078450245386204409 / 10101010101010000000),
    (629989888042525299 / 10101010101010000000),
    (22493737314043432691 / 101010101010100000000),
    (1211201252099 / 10000000000000100000000),
    (649595152049 / 625000000000006250000),
    (402586779817 / 1250000000000012500000),
    (2147129492357 / 5000000000000050000000),
    (169342058177 / 312500000000003125000),
    (1802055109657 / 2500000000000025000000),
    (3450743827003 / 5000000000000050000000),
    (4089770461633 / 10000000000000100000000),
    (6032411430909 / 10000000000000100000000),
    (1370073104647 / 2000000000000020000000),
    (8895250754051 / 10000000000000100000000),
    (6339144215531 / 5000000000000050000000),
    (297147385103 / 312500000000003125000),
    (2574708397717 / 2000000000000020000000),
    (423324224799 / 10000000000000100000000)]
  valid := by
    constructor <;> decide +kernel

def lower : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin 27) where
  hedge := ⟨(-1199999999999999 / 2000000000000000), 0, Sum.elim ![
    0,
    0,
    (2999999999999 / 50000000000000),
    (1800000000001 / 20000000000000),
    (-20000000000001 / 25000000000000),
    (210000000000001 / 100000000000000),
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
    (-130000000000001 / 100000000000000),
    (7850000000001 / 50000000000000),
    0,
    0,
    0], Empty.elim⟩
  law := lowerLaw
  lower := (-595736569344478811776949478866865121286723903779 / 1010101010101010101010101010000000000000000000000)
  upper := (-23073341999999945439 / 39122000000000000000)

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
    upper.upper + lower.upper = (1010184857143040441 / 39122000000000000000) ∧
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

theorem online_bounds_exact : DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.certificate.replyBounds market bid ask =
    ((143389358134920109 / 244512500000000000), (778619125448029071 / 1262000000000000000)) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (((143389358134920109 / 244512500000000000) : ℚ) : ℝ) (((778619125448029071 / 1262000000000000000) : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.certificate.price_mem_replyBounds market book DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.chosen strikes bid ask
    grid.cell grid.partition rfl ν DufetelleMath.Examples.ArchivedRFQRanking.Row08.RunPortefeuilleFixed.Budget2.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end RunPortefeuilleFixedBudget2

end DufetelleMath.Examples.ArchivedRFQReplies.Row08
