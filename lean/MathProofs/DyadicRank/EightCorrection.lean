import MathProofs.DyadicRank.QuotientHom

/-! The eight-cycle instance of the kernel method. A closed eight-walk on a
loopless host has one of 715 loopless kernels, in 81 orbits under rotation and
reflection. Kernel decisions check the orbit identity on 81 canonical
labelings, one per orbit, and a certificate moves each of the 715 loopless
canonical labelings onto one of them. Each kernel-restricted walk sum folds
onto one of 35 quotient graphs, so the labeled eight-cycles of a simple host are
a signed sum of 35 homomorphism sums. -/
noncomputable section
namespace DyadicRank.Eight
open CycleKernel (hom ghom hom_folds)
variable {V : Type}

/-- Orbit representatives as equations between positions, each with its Möbius weight times
the orbit size. -/
def shapes : CycleKernel.Shapes 8 :=
  [(1, []), (-8, [(0,2)]), (-8, [(0,3)]), (-4, [(0,4)]), (16, [(0,2),(0,4)]),
   (16, [(0,2),(0,5)]), (8, [(0,2),(1,3)]), (16, [(0,2),(1,4)]), (8, [(0,2),(1,5)]),
   (8, [(0,2),(3,5)]), (16, [(0,2),(3,6)]), (8, [(0,2),(3,7)]), (4, [(0,2),(4,6)]),
   (8, [(0,3),(1,4)]), (16, [(0,3),(1,5)]), (8, [(0,3),(1,6)]), (4, [(0,3),(4,7)]),
   (4, [(0,4),(1,5)]), (2, [(0,4),(2,6)]), (-12, [(0,2),(0,4),(0,6)]),
   (-16, [(0,2),(0,4),(1,3)]), (-32, [(0,2),(0,4),(1,5)]), (-32, [(0,2),(0,4),(1,6)]),
   (-32, [(0,2),(0,4),(1,7)]), (-16, [(0,2),(0,4),(5,7)]), (-32, [(0,2),(0,5),(1,3)]),
   (-32, [(0,2),(0,5),(1,4)]), (-32, [(0,2),(0,5),(3,6)]), (-16, [(0,2),(0,5),(3,7)]),
   (-16, [(0,2),(0,5),(4,6)]), (-16, [(0,2),(1,3),(4,6)]), (-8, [(0,2),(1,3),(4,7)]),
   (-8, [(0,2),(1,4),(3,5)]), (-16, [(0,2),(1,4),(3,6)]), (-16, [(0,2),(1,4),(3,7)]),
   (-16, [(0,2),(1,4),(5,7)]), (-16, [(0,2),(1,5),(3,6)]), (-8, [(0,2),(1,5),(3,7)]),
   (-4, [(0,2),(1,5),(4,6)]), (-8, [(0,2),(3,6),(4,7)]), (-4, [(0,2),(3,7),(4,6)]),
   (-8, [(0,3),(1,4),(2,5)]), (-8, [(0,3),(1,4),(2,6)]), (-8, [(0,3),(1,5),(2,6)]),
   (-8, [(0,3),(1,5),(4,7)]), (-8, [(0,3),(1,6),(2,5)]), (-4, [(0,4),(1,5),(2,6)]),
   (48, [(0,2),(0,4),(0,6),(1,3)]), (24, [(0,2),(0,4),(0,6),(1,5)]),
   (32, [(0,2),(0,4),(1,3),(1,5)]), (32, [(0,2),(0,4),(1,3),(1,6)]),
   (16, [(0,2),(0,4),(1,3),(5,7)]), (32, [(0,2),(0,4),(1,5),(1,7)]),
   (32, [(0,2),(0,4),(1,5),(3,6)]), (16, [(0,2),(0,4),(1,5),(3,7)]),
   (32, [(0,2),(0,4),(1,6),(3,5)]), (32, [(0,2),(0,4),(1,6),(5,7)]),
   (16, [(0,2),(0,4),(1,7),(3,5)]), (32, [(0,2),(0,5),(1,3),(1,6)]),
   (32, [(0,2),(0,5),(1,3),(4,6)]), (32, [(0,2),(0,5),(1,3),(4,7)]),
   (16, [(0,2),(0,5),(1,4),(1,6)]), (32, [(0,2),(0,5),(1,4),(3,6)]),
   (32, [(0,2),(0,5),(1,4),(3,7)]), (16, [(0,2),(0,5),(3,6),(4,7)]),
   (16, [(0,2),(0,5),(3,7),(4,6)]), (4, [(0,2),(1,3),(4,6),(5,7)]),
   (8, [(0,2),(1,4),(3,6),(5,7)]), (8, [(0,2),(1,5),(3,6),(4,7)]),
   (4, [(0,2),(1,5),(3,7),(4,6)]), (4, [(0,3),(1,5),(2,6),(4,7)]),
   (2, [(0,3),(1,6),(2,5),(4,7)]), (1, [(0,4),(1,5),(2,6),(3,7)]),
   (-96, [(0,2),(0,4),(0,6),(1,3),(1,5)]), (-24, [(0,2),(0,4),(0,6),(1,3),(5,7)]),
   (-12, [(0,2),(0,4),(0,6),(1,5),(3,7)]), (-32, [(0,2),(0,4),(1,3),(1,6),(5,7)]),
   (-32, [(0,2),(0,4),(1,5),(1,7),(3,6)]), (-32, [(0,2),(0,5),(1,3),(1,6),(4,7)]),
   (-16, [(0,2),(0,5),(1,4),(1,6),(3,7)]), (36, [(0,2),(0,4),(0,6),(1,3),(1,5),(1,7)])]

/-- Canonical labelings 1–27 of the orbit representatives. -/
def reps1 : List (List ℕ) :=
  [[0,1,0,1,0,1,0,1], [0,1,0,1,0,1,0,7], [0,1,0,1,0,1,6,7], [0,1,0,1,0,5,0,5],
   [0,1,0,1,0,5,0,7], [0,1,0,1,0,5,1,5], [0,1,0,1,0,5,1,7], [0,1,0,1,0,5,6,5],
   [0,1,0,1,0,5,6,7], [0,1,0,1,4,0,1,4], [0,1,0,1,4,0,1,7], [0,1,0,1,4,0,4,7],
   [0,1,0,1,4,0,6,4], [0,1,0,1,4,0,6,7], [0,1,0,1,4,1,0,4], [0,1,0,1,4,1,0,7],
   [0,1,0,1,4,1,4,7], [0,1,0,1,4,1,6,4], [0,1,0,1,4,1,6,7], [0,1,0,1,4,5,4,5],
   [0,1,0,1,4,5,4,7], [0,1,0,1,4,5,6,4], [0,1,0,1,4,5,6,7], [0,1,0,3,0,1,0,3],
   [0,1,0,3,0,1,0,7], [0,1,0,3,0,1,3,7], [0,1,0,3,0,1,6,3]]

/-- Canonical labelings 28–54 of the orbit representatives. -/
def reps2 : List (List ℕ) :=
  [[0,1,0,3,0,1,6,7], [0,1,0,3,0,5,0,7], [0,1,0,3,0,5,1,5], [0,1,0,3,0,5,1,7],
   [0,1,0,3,0,5,6,5], [0,1,0,3,0,5,6,7], [0,1,0,3,1,0,1,3], [0,1,0,3,1,0,1,7],
   [0,1,0,3,1,0,3,7], [0,1,0,3,1,0,6,3], [0,1,0,3,1,0,6,7], [0,1,0,3,1,3,6,7],
   [0,1,0,3,1,5,1,3], [0,1,0,3,1,5,1,7], [0,1,0,3,1,5,3,5], [0,1,0,3,1,5,3,7],
   [0,1,0,3,1,5,6,3], [0,1,0,3,1,5,6,5], [0,1,0,3,1,5,6,7], [0,1,0,3,4,0,3,4],
   [0,1,0,3,4,0,3,7], [0,1,0,3,4,0,6,3], [0,1,0,3,4,0,6,7], [0,1,0,3,4,1,3,4],
   [0,1,0,3,4,1,3,7], [0,1,0,3,4,1,4,3], [0,1,0,3,4,1,4,7]]

/-- Canonical labelings 55–81 of the orbit representatives. -/
def reps3 : List (List ℕ) :=
  [[0,1,0,3,4,1,6,3], [0,1,0,3,4,1,6,7], [0,1,0,3,4,3,6,7], [0,1,0,3,4,5,3,4],
   [0,1,0,3,4,5,3,7], [0,1,0,3,4,5,4,3], [0,1,0,3,4,5,4,7], [0,1,0,3,4,5,6,3],
   [0,1,0,3,4,5,6,7], [0,1,2,0,1,2,6,7], [0,1,2,0,1,5,2,7], [0,1,2,0,1,5,6,7],
   [0,1,2,0,4,1,2,4], [0,1,2,0,4,1,2,7], [0,1,2,0,4,1,6,4], [0,1,2,0,4,1,6,7],
   [0,1,2,0,4,2,1,4], [0,1,2,0,4,2,1,7], [0,1,2,0,4,2,6,7], [0,1,2,0,4,5,6,4],
   [0,1,2,0,4,5,6,7], [0,1,2,3,0,1,2,3], [0,1,2,3,0,1,2,7], [0,1,2,3,0,1,6,7],
   [0,1,2,3,0,5,2,7], [0,1,2,3,0,5,6,7], [0,1,2,3,4,5,6,7]]

/-- One canonical labeling in each orbit of the loopless labelings. -/
def reps : List (List ℕ) := reps1 ++ reps2 ++ reps3

/-- For each loopless canonical labeling, a motion onto an entry of `reps` and its index. -/
def certs : List ((ZMod 8 × Bool) × ℕ) :=
  [((0,false),0), ((0,false),1), ((7,false),1), ((0,false),2), ((6,false),1), ((0,false),3),
   ((0,false),4), ((0,false),5), ((0,false),6), ((7,false),2), ((0,false),7), ((0,false),8),
   ((0,false),9), ((0,false),10), ((7,false),5), ((0,false),11), ((7,false),6), ((0,false),12),
   ((0,false),13), ((5,false),1), ((0,false),14), ((0,false),15), ((3,false),3), ((0,false),16),
   ((7,false),4), ((0,false),17), ((0,false),18), ((6,false),2), ((3,true),17), ((5,false),16),
   ((3,true),18), ((3,true),12), ((3,true),11), ((3,true),13), ((7,false),7), ((0,false),19),
   ((0,false),20), ((7,false),8), ((0,false),21), ((3,true),20), ((0,false),22), ((4,false),1),
   ((0,false),23), ((0,false),24), ((7,false),14), ((0,false),25), ((7,false),15),
   ((0,false),26), ((0,false),27), ((2,false),3), ((2,false),1), ((2,false),4), ((2,false),14),
   ((5,true),17), ((7,false),16), ((2,false),15), ((5,true),18), ((6,false),4), ((2,false),24),
   ((4,false),4), ((0,false),28), ((4,true),25), ((0,false),29), ((0,false),30), ((7,false),17),
   ((4,true),29), ((4,true),30), ((7,false),18), ((4,true),27), ((0,false),31), ((0,false),32),
   ((0,false),33), ((0,false),34), ((7,false),9), ((0,false),35), ((7,false),10),
   ((0,false),36), ((0,false),37), ((6,false),5), ((5,false),14), ((2,true),29), ((3,false),5),
   ((6,true),11), ((7,false),11), ((3,false),29), ((0,false),38), ((6,false),6), ((6,false),25),
   ((5,false),17), ((2,true),30), ((0,false),39), ((4,false),11), ((0,false),40),
   ((7,false),12), ((0,false),41), ((0,false),42), ((7,false),13), ((0,false),43),
   ((0,false),44), ((0,false),45), ((2,true),36), ((2,true),35), ((2,true),37), ((2,true),12),
   ((0,false),46), ((0,false),47), ((2,true),11), ((4,false),39), ((4,false),40), ((2,true),13),
   ((0,false),48), ((2,true),47), ((0,false),49), ((5,false),2), ((6,false),26), ((2,true),25),
   ((2,true),27), ((2,true),17), ((0,false),50), ((0,false),51), ((4,false),16), ((0,false),52),
   ((0,false),53), ((2,true),18), ((0,false),54), ((2,true),51), ((0,false),55), ((6,false),7),
   ((5,false),15), ((6,false),29), ((6,false),31), ((7,true),29), ((3,false),41), ((2,true),44),
   ((3,false),19), ((3,false),7), ((6,true),20), ((7,false),20), ((3,false),31), ((3,false),44),
   ((0,false),56), ((6,false),8), ((6,false),27), ((6,false),30), ((5,false),18),
   ((6,false),32), ((2,true),43), ((2,true),42), ((5,false),38), ((2,true),45), ((7,false),21),
   ((0,false),57), ((7,true),44), ((0,false),58), ((2,true),20), ((0,false),59), ((4,false),20),
   ((0,false),60), ((7,false),22), ((0,false),61), ((2,true),58), ((5,false),56),
   ((0,false),62), ((3,false),9), ((3,false),10), ((3,false),33), ((5,true),36), ((3,false),34),
   ((5,true),35), ((5,true),37), ((6,false),9), ((5,false),9), ((6,false),46), ((4,false),9),
   ((6,true),35), ((7,false),35), ((5,false),46), ((0,false),63), ((6,false),10),
   ((6,false),35), ((0,true),12), ((6,false),47), ((4,false),46), ((4,false),12), ((6,true),47),
   ((7,false),36), ((5,false),50), ((0,false),64), ((7,false),37), ((7,false),63),
   ((5,false),57), ((0,false),65), ((2,false),9), ((5,true),12), ((2,false),5), ((2,false),6),
   ((5,true),11), ((2,false),10), ((5,true),13), ((5,false),5), ((2,false),33), ((2,false),39),
   ((4,false),14), ((6,true),25), ((1,true),29), ((4,true),36), ((4,true),43), ((6,false),11),
   ((2,false),34), ((0,true),11), ((2,false),40), ((4,true),35), ((5,false),41), ((4,true),42),
   ((2,false),29), ((7,true),17), ((2,false),30), ((7,false),38), ((4,true),37), ((4,true),44),
   ((4,true),45), ((3,false),46), ((3,false),35), ((3,false),47), ((7,false),39),
   ((3,false),36), ((3,false),48), ((3,false),11), ((3,false),12), ((3,false),13),
   ((7,false),40), ((5,true),47), ((3,false),37), ((3,false),49), ((5,false),6), ((6,false),36),
   ((0,true),36), ((6,false),48), ((5,false),25), ((0,false),66), ((0,false),67),
   ((4,false),17), ((4,false),50), ((6,true),51), ((1,true),30), ((7,false),64), ((0,false),68),
   ((0,false),69), ((6,false),12), ((5,false),10), ((0,true),35), ((0,true),47), ((5,false),35),
   ((0,false),70), ((0,false),71), ((7,false),41), ((7,true),12), ((6,true),42), ((7,false),42),
   ((5,false),47), ((2,false),71), ((0,false),72), ((6,false),13), ((6,false),37),
   ((0,true),37), ((0,true),13), ((6,false),49), ((6,false),63), ((6,false),71), ((5,false),42),
   ((6,false),72), ((7,false),43), ((3,true),68), ((5,false),51), ((3,true),69), ((7,false),44),
   ((4,false),57), ((4,false),21), ((6,true),58), ((7,false),45), ((7,false),65),
   ((0,false),73), ((5,false),58), ((0,false),74), ((3,false),1), ((3,false),14),
   ((3,false),15), ((1,false),23), ((1,false),26), ((3,false),24), ((5,true),25), ((5,true),27),
   ((6,false),14), ((4,false),5), ((4,false),29), ((1,false),33), ((1,false),36),
   ((7,false),25), ((1,false),39), ((1,false),43), ((6,false),15), ((0,true),29), ((4,false),7),
   ((4,false),31), ((3,true),36), ((5,false),39), ((1,false),48), ((7,false),26),
   ((1,false),52), ((1,false),54), ((7,false),27), ((3,true),43), ((1,false),59),
   ((1,false),61), ((1,false),9), ((1,false),12), ((1,false),14), ((1,false),17), ((4,true),17),
   ((4,true),12), ((1,false),21), ((1,false),3), ((1,false),5), ((1,false),7), ((1,false),1),
   ((1,false),2), ((1,false),4), ((1,false),6), ((1,false),8), ((6,false),16), ((4,true),11),
   ((1,false),19), ((4,true),20), ((1,false),10), ((1,false),11), ((1,false),13),
   ((1,false),15), ((1,false),16), ((1,false),18), ((4,true),18), ((4,true),13), ((1,false),20),
   ((1,false),22), ((3,true),35), ((1,false),46), ((3,true),47), ((3,true),25), ((1,false),50),
   ((3,true),51), ((7,false),29), ((4,false),41), ((4,false),44), ((7,false),30), ((3,true),42),
   ((1,false),57), ((3,true),58), ((5,false),4), ((1,false),29), ((5,true),29), ((1,false),31),
   ((1,false),24), ((1,false),25), ((1,false),27), ((3,false),4), ((6,true),17), ((6,true),18),
   ((1,false),28), ((1,false),30), ((5,true),30), ((1,false),32), ((6,false),17),
   ((5,false),11), ((1,false),41), ((1,false),44), ((1,false),34), ((1,false),35),
   ((1,false),37), ((3,true),29), ((7,true),11), ((1,false),38), ((3,true),30), ((1,false),40),
   ((1,false),42), ((1,false),45), ((6,false),18), ((6,false),38), ((0,true),44),
   ((5,false),20), ((6,false),56), ((3,true),37), ((1,false),47), ((5,false),40),
   ((1,false),49), ((3,true),27), ((1,false),51), ((1,false),53), ((1,false),55),
   ((7,false),31), ((3,true),44), ((7,true),20), ((1,false),56), ((7,false),32), ((3,true),45),
   ((1,false),58), ((1,false),60), ((1,false),62), ((4,false),2), ((4,false),25),
   ((4,false),26), ((4,false),27), ((5,false),26), ((0,false),75), ((0,false),76),
   ((1,true),25), ((3,false),66), ((3,false),67), ((1,true),27), ((7,false),67), ((3,false),76),
   ((0,false),77), ((1,true),17), ((4,false),6), ((0,true),25), ((4,false),30), ((5,false),36),
   ((2,false),66), ((1,true),68), ((7,false),50), ((7,true),36), ((2,false),64), ((7,false),51),
   ((5,false),48), ((2,false),67), ((5,true),69), ((3,false),16), ((3,false),17), ((3,false),2),
   ((3,false),18), ((3,false),50), ((3,false),25), ((3,false),51), ((3,false),52),
   ((3,false),26), ((3,false),54), ((3,false),53), ((5,true),51), ((3,false),27),
   ((3,false),55), ((1,true),18), ((0,true),30), ((0,true),27), ((4,false),8), ((4,false),32),
   ((6,false),64), ((6,false),67), ((5,false),43), ((1,true),69), ((7,false),54),
   ((2,false),76), ((5,false),54), ((0,false),78), ((1,true),51), ((3,false),68), ((7,true),43),
   ((3,false),69), ((7,false),55), ((7,false),69), ((3,false),77), ((5,false),61),
   ((0,false),79), ((4,false),35), ((4,false),36), ((4,false),37), ((1,true),36),
   ((1,false),66), ((1,false),68), ((1,true),35), ((1,false),70), ((3,false),71), ((1,true),37),
   ((7,false),71), ((0,true),68), ((1,false),73), ((1,true),12), ((5,false),12), ((6,false),50),
   ((6,false),57), ((4,false),10), ((6,true),36), ((6,true),37), ((7,false),46), ((7,true),35),
   ((1,false),63), ((7,false),47), ((7,true),47), ((1,false),64), ((1,false),65), ((1,true),11),
   ((6,false),41), ((0,true),17), ((5,true),44), ((6,true),12), ((3,false),6), ((6,true),13),
   ((3,false),39), ((7,true),25), ((5,true),43), ((3,false),40), ((5,true),42), ((3,false),30),
   ((5,true),45), ((1,true),13), ((6,false),42), ((6,false),51), ((5,false),21), ((6,false),58),
   ((4,false),47), ((4,false),48), ((4,false),13), ((4,false),49), ((7,false),48),
   ((1,false),67), ((7,true),51), ((1,false),69), ((1,true),47), ((1,false),71), ((7,true),42),
   ((1,false),72), ((7,false),49), ((7,false),72), ((4,true),69), ((7,true),58), ((1,false),74),
   ((2,false),46), ((2,false),50), ((2,false),57), ((6,true),29), ((2,false),25), ((6,true),30),
   ((2,false),41), ((2,false),35), ((2,false),42), ((1,true),44), ((2,false),47),
   ((2,false),51), ((2,false),58), ((5,false),7), ((6,false),39), ((2,false),52),
   ((2,false),59), ((4,false),15), ((2,false),26), ((6,true),27), ((5,false),29),
   ((2,false),36), ((2,false),43), ((5,false),31), ((2,false),48), ((2,false),54),
   ((2,false),61), ((2,false),19), ((2,false),11), ((2,false),16), ((2,false),20),
   ((2,false),12), ((2,false),17), ((2,false),21), ((2,false),7), ((2,false),2), ((2,false),8),
   ((5,true),20), ((2,false),13), ((2,false),18), ((2,false),22), ((6,false),20),
   ((6,false),40), ((2,false),53), ((0,true),20), ((2,false),60), ((4,true),47), ((4,true),51),
   ((5,false),44), ((4,true),58), ((2,false),31), ((2,false),27), ((7,true),18), ((2,false),32),
   ((2,false),44), ((2,false),37), ((2,false),38), ((2,false),45), ((7,false),56),
   ((2,false),49), ((2,false),55), ((2,false),56), ((2,false),62), ((5,false),63),
   ((5,false),64), ((4,false),63), ((5,false),65), ((1,true),43), ((5,false),67),
   ((4,false),64), ((5,false),69), ((1,true),42), ((5,false),71), ((3,false),63),
   ((3,false),72), ((4,false),38), ((4,false),42), ((4,false),43), ((4,false),45),
   ((1,true),45), ((5,false),72), ((0,true),69), ((4,false),65), ((5,false),74), ((5,false),8),
   ((6,false),43), ((6,false),54), ((0,true),43), ((6,false),61), ((5,false),27),
   ((1,false),76), ((4,false),67), ((1,false),77), ((5,false),30), ((2,true),68),
   ((3,false),64), ((6,true),69), ((4,false),18), ((4,false),51), ((4,false),54),
   ((4,false),55), ((5,false),32), ((2,true),69), ((1,false),78), ((4,false),69),
   ((1,false),79), ((6,false),21), ((5,false),13), ((0,true),51), ((0,true),42), ((0,true),58),
   ((5,false),37), ((2,false),68), ((4,false),71), ((2,false),73), ((7,false),57),
   ((7,true),37), ((2,false),63), ((2,false),65), ((6,true),44), ((7,true),13), ((6,true),43),
   ((6,true),45), ((7,false),58), ((5,false),49), ((2,false),69), ((2,false),72),
   ((2,false),74), ((1,true),20), ((6,false),44), ((0,true),18), ((3,false),38), ((3,false),56),
   ((3,false),57), ((7,true),30), ((3,false),42), ((3,false),58), ((3,false),59), ((7,true),27),
   ((3,false),43), ((3,false),61), ((3,false),20), ((3,false),21), ((3,false),8),
   ((3,false),22), ((3,false),60), ((5,true),58), ((3,false),32), ((3,false),45),
   ((3,false),62), ((6,false),22), ((6,false),45), ((6,false),55), ((0,true),45),
   ((5,false),22), ((6,false),62), ((6,false),65), ((6,false),69), ((4,false),72),
   ((5,false),45), ((6,false),74), ((7,false),61), ((2,false),77), ((7,true),69),
   ((5,false),55), ((2,false),79), ((1,true),58), ((3,false),73), ((3,false),65), ((7,true),45),
   ((3,false),74), ((4,false),56), ((4,false),58), ((4,false),61), ((4,false),22),
   ((4,false),62), ((7,false),62), ((7,false),74), ((3,false),79), ((4,false),74),
   ((5,false),62), ((0,false),80)]

theorem checked1 : reps1.all (fun r => CycleKernel.check shapes (CycleKernel.ofList r)) = true := by
  decide +kernel

theorem checked2 : reps2.all (fun r => CycleKernel.check shapes (CycleKernel.ofList r)) = true := by
  decide +kernel

theorem checked3 : reps3.all (fun r => CycleKernel.check shapes (CycleKernel.ofList r)) = true := by
  decide +kernel

/-- The orbit identity on `reps`, and the certificate for the 715 loopless canonical labelings. -/
theorem table : CycleKernel.Table shapes reps certs where
  checked := by rw [reps, List.all_append, List.all_append, checked1, checked2, checked3]; rfl
  covered := by decide +kernel

/-! The 35 quotient graphs, each with vertices `Fin m`. -/

/-- The octagon. -/
def octagon : List (Fin 8 × Fin 8) := [(0,1),(0,2),(1,3),(2,4),(3,5),(4,6),(5,7),(6,7)]

/-- A hexagon with a leaf. -/
def hexagonLeaf : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,3),(1,4),(2,5),(4,6),(5,6)]

/-- A triangle and a pentagon sharing a vertex. -/
def trianglePentagon : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,5),(4,6),(5,6)]

/-- Two squares sharing a vertex. -/
def twoSquares : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6)]

/-- A square with two leaves at one vertex. -/
def squareTwoLeaves : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(1,5),(2,5)]

/-- A square with leaves at two adjacent vertices. -/
def squareLeavesAdjacent : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4)]

/-- A square with a two-edge tail. -/
def squareTail : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,4),(2,4),(3,5)]

/-- A square with leaves at two opposite vertices. -/
def squareLeavesOpposite : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,4),(2,4),(4,5)]

/-- The hexagon. -/
def hexagon : List (Fin 6 × Fin 6) := [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5)]

/-- Two triangles sharing a vertex, with a leaf there. -/
def bowtieLeafCenter : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4)]

/-- Two triangles sharing a vertex, with a leaf at another vertex. -/
def bowtieLeafSide : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(3,4)]

/-- An edge with paths of lengths two and four between its ends. -/
def theta124 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]

/-- Two triangles joined by an edge. -/
def triangleBridge : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,2),(3,4),(3,5),(4,5)]

/-- An edge with two paths of length three between its ends. -/
def theta133 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(3,5)]

/-- An edge with two paths of length two and one of length three between its ends. -/
def theta1223 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(4,5)]

/-- Two vertices joined by four paths of length two. -/
def k24 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(1,5),(2,5),(3,5),(4,5)]

/-- A star with four leaves. -/
def star4 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4)]

/-- A vertex with two leaves and a two-edge path. -/
def fork : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(1,4)]

/-- The path on five vertices. -/
def path5 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(1,3),(2,4)]

/-- A square with a leaf. -/
def squareLeaf : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(1,4),(2,4)]

/-- A diamond with a leaf at a vertex of its shared edge. -/
def diamondHubLeaf : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3)]

/-- Two triangles sharing a vertex. -/
def bowtie : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]

/-- A diamond with a leaf at a vertex off its shared edge. -/
def diamondSideLeaf : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4)]

/-- An edge with paths of lengths two and three between its ends. -/
def theta123 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(1,2),(1,4),(3,4)]

/-- Two vertices joined by three paths of length two. -/
def k23 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4)]

/-- A triangle with a two-edge path beside each of two of its sides. -/
def triangleTwoRoutes : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4)]

/-- A star with three leaves. -/
def star3 : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3)]

/-- The path on four vertices. -/
def path4 : List (Fin 4 × Fin 4) := [(0,1),(0,2),(1,3)]

/-- A triangle with a leaf. -/
def paw : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2)]

/-- The square. -/
def square : List (Fin 4 × Fin 4) := [(0,1),(0,2),(1,3),(2,3)]

/-- Two triangles sharing an edge. -/
def diamond : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3)]

/-- The complete graph on four vertices. -/
def k4 : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- The path on three vertices. -/
def path3 : List (Fin 3 × Fin 3) := [(0,1),(0,2)]

/-- The triangle. -/
def triangle : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]

/-- A single edge. -/
def edge : List (Fin 2 × Fin 2) := [(0,1)]

/-! Each restricted walk sum folds onto its quotient graph. A theorem is named by the
equations of its shape, and the block map and chosen positions are its data. -/

section
variable [Fintype V] [DecidableEq V] (A : Mat V) (hA : ∀ a b, A b a = A a b)
  (hI : ∀ a b, A a b * A a b = A a b)
include hA hI

theorem fold_nil : hom (k := 8) A [] = ghom A octagon :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,3,5,7,6,4,2] i) (rep := ![0,1,7,2,6,3,5,4])
    (by decide +kernel)

theorem fold_02 : hom (k := 8) A [(0,2)] = ghom A hexagonLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,1,4,6,5,2] i) (rep := ![0,3,7,1,4,6,5])
    (by decide +kernel)

theorem fold_03 : hom (k := 8) A [(0,3)] = ghom A trianglePentagon :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,5,6,4] i) (rep := ![0,1,2,4,7,5,6])
    (by decide +kernel)

theorem fold_04 : hom (k := 8) A [(0,4)] = ghom A twoSquares :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,5,2,0,3,6,4] i) (rep := ![0,1,3,5,7,2,6])
    (by decide +kernel)

theorem fold_0204 : hom (k := 8) A [(0,2),(0,4)] = ghom A squareTwoLeaves :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,4,0,1,5,2] i) (rep := ![0,5,7,1,3,6])
    (by decide +kernel)

theorem fold_0205 : hom (k := 8) A [(0,2),(0,5)] = ghom A bowtieLeafCenter :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,5,0,1,2,0,3,4] i) (rep := ![0,3,4,6,7,1])
    (by decide +kernel)

theorem fold_0213 : hom (k := 8) A [(0,2),(1,3)] = ghom A hexagon :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,3,5,4,2] i) (rep := ![0,1,7,4,6,5])
    (by decide +kernel)

theorem fold_0214 : hom (k := 8) A [(0,2),(1,4)] = ghom A theta124 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,1,4,5,3] i) (rep := ![0,1,3,7,5,6])
    (by decide +kernel)

theorem fold_0215 : hom (k := 8) A [(0,2),(1,5)] = ghom A theta133 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,4,1,5,3] i) (rep := ![0,1,3,7,4,6])
    (by decide +kernel)

theorem fold_0235 : hom (k := 8) A [(0,2),(3,5)] = ghom A squareLeavesAdjacent :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,1,5,1,4,2] i) (rep := ![0,3,7,1,6,4])
    (by decide +kernel)

theorem fold_0236 : hom (k := 8) A [(0,2),(3,6)] = ghom A bowtieLeafSide :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,5,1,0,3,4,0,2] i) (rep := ![3,0,7,4,5,1])
    (by decide +kernel)

theorem fold_0237 : hom (k := 8) A [(0,2),(3,7)] = ghom A squareTail :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![3,5,3,0,1,4,2,0] i) (rep := ![3,4,6,0,5,1])
    (by decide +kernel)

theorem fold_0246 : hom (k := 8) A [(0,2),(4,6)] = ghom A squareLeavesOpposite :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,1,4,5,4,2] i) (rep := ![0,3,7,1,4,5])
    (by decide +kernel)

theorem fold_0314 : hom (k := 8) A [(0,3),(1,4)] = ghom A theta124 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,1,4,5,3] i) (rep := ![0,1,2,7,5,6])
    (by decide +kernel)

theorem fold_0315 : hom (k := 8) A [(0,3),(1,5)] = ghom A theta1223 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,1,5,4] i) (rep := ![0,1,2,4,7,6])
    (by decide +kernel)

theorem fold_0316 : hom (k := 8) A [(0,3),(1,6)] = ghom A theta1223 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,4,5,1,3] i) (rep := ![0,1,2,7,4,5])
    (by decide +kernel)

theorem fold_0347 : hom (k := 8) A [(0,3),(4,7)] = ghom A triangleBridge :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,4,5,3] i) (rep := ![0,1,2,4,5,6])
    (by decide +kernel)

theorem fold_0415 : hom (k := 8) A [(0,4),(1,5)] = ghom A theta133 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,4,2,0,1,5,3] i) (rep := ![0,1,3,7,2,6])
    (by decide +kernel)

theorem fold_0426 : hom (k := 8) A [(0,4),(2,6)] = ghom A k24 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,5,2,0,3,5,4] i) (rep := ![0,1,3,5,7,2])
    (by decide +kernel)

theorem fold_020406 : hom (k := 8) A [(0,2),(0,4),(0,6)] = ghom A star4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,3,0,4] i) (rep := ![0,1,3,5,7])
    (by decide +kernel)

theorem fold_020413 : hom (k := 8) A [(0,2),(0,4),(1,3)] = ghom A squareLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,3,0,1,4,2] i) (rep := ![0,5,7,1,6])
    (by decide +kernel)

theorem fold_020415 : hom (k := 8) A [(0,2),(0,4),(1,5)] = ghom A squareLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,3,0,1,4,2] i) (rep := ![0,1,7,3,6])
    (by decide +kernel)

theorem fold_020416 : hom (k := 8) A [(0,2),(0,4),(1,6)] = ghom A diamondHubLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,4,0,2,1,3] i) (rep := ![0,1,5,7,3])
    (by decide +kernel)

theorem fold_020417 : hom (k := 8) A [(0,2),(0,4),(1,7)] = ghom A squareLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,3,0,2,4,1] i) (rep := ![0,1,5,3,6])
    (by decide +kernel)

theorem fold_020457 : hom (k := 8) A [(0,2),(0,4),(5,7)] = ghom A fork :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,3,0,1,4,1] i) (rep := ![0,5,1,3,6])
    (by decide +kernel)

theorem fold_020513 : hom (k := 8) A [(0,2),(0,5),(1,3)] = ghom A bowtie :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,2,0,3,4] i) (rep := ![0,1,4,6,7])
    (by decide +kernel)

theorem fold_020514 : hom (k := 8) A [(0,2),(0,5),(1,4)] = ghom A bowtie :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,1,0,3,4] i) (rep := ![0,1,3,6,7])
    (by decide +kernel)

theorem fold_020536 : hom (k := 8) A [(0,2),(0,5),(3,6)] = ghom A diamondHubLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,4,0,1,2,0,1,3] i) (rep := ![0,3,4,7,1])
    (by decide +kernel)

theorem fold_020537 : hom (k := 8) A [(0,2),(0,5),(3,7)] = ghom A diamondHubLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,4,0,1,2,0,3,1] i) (rep := ![0,3,4,6,1])
    (by decide +kernel)

theorem fold_020546 : hom (k := 8) A [(0,2),(0,5),(4,6)] = ghom A diamondHubLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,4,0,2,1,0,1,3] i) (rep := ![0,4,3,7,1])
    (by decide +kernel)

theorem fold_021346 : hom (k := 8) A [(0,2),(1,3),(4,6)] = ghom A squareLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![4,1,4,1,0,3,0,2] i) (rep := ![4,1,7,5,0])
    (by decide +kernel)

theorem fold_021347 : hom (k := 8) A [(0,2),(1,3),(4,7)] = ghom A bowtie :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,2,1,2,0,3,4,0] i) (rep := ![4,0,1,5,6])
    (by decide +kernel)

theorem fold_021435 : hom (k := 8) A [(0,2),(1,4),(3,5)] = ghom A theta123 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,1,2,1,4,3] i) (rep := ![0,3,1,7,6])
    (by decide +kernel)

theorem fold_021436 : hom (k := 8) A [(0,2),(1,4),(3,6)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,2,1,0,2,4,0,3] i) (rep := ![3,0,1,7,5])
    (by decide +kernel)

theorem fold_021437 : hom (k := 8) A [(0,2),(1,4),(3,7)] = ghom A theta123 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![2,0,2,1,0,3,4,1] i) (rep := ![1,3,0,5,6])
    (by decide +kernel)

theorem fold_021457 : hom (k := 8) A [(0,2),(1,4),(5,7)] = ghom A diamondSideLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,3,1,2,4,2] i) (rep := ![0,1,5,3,6])
    (by decide +kernel)

theorem fold_021536 : hom (k := 8) A [(0,2),(1,5),(3,6)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,2,1,0,4,2,0,3] i) (rep := ![3,0,1,7,4])
    (by decide +kernel)

theorem fold_021537 : hom (k := 8) A [(0,2),(1,5),(3,7)] = ghom A k23 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,0,1,4,2,0,3,4] i) (rep := ![1,0,4,6,3])
    (by decide +kernel)

theorem fold_021546 : hom (k := 8) A [(0,2),(1,5),(4,6)] = ghom A k23 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,4,1,4,3] i) (rep := ![0,1,3,7,4])
    (by decide +kernel)

theorem fold_023647 : hom (k := 8) A [(0,2),(3,6),(4,7)] = ghom A diamondSideLeaf :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![2,4,2,0,1,3,0,1] i) (rep := ![3,4,0,5,1])
    (by decide +kernel)

theorem fold_023746 : hom (k := 8) A [(0,2),(3,7),(4,6)] = ghom A path5 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,3,1,0,2,4,2,0] i) (rep := ![3,0,4,1,5])
    (by decide +kernel)

theorem fold_031425 : hom (k := 8) A [(0,3),(1,4),(2,5)] = ghom A theta123 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,1,0,2,1,4,3] i) (rep := ![0,2,1,7,6])
    (by decide +kernel)

theorem fold_031426 : hom (k := 8) A [(0,3),(1,4),(2,6)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,2,0,1,2,4,0,3] i) (rep := ![2,0,1,7,5])
    (by decide +kernel)

theorem fold_031526 : hom (k := 8) A [(0,3),(1,5),(2,6)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,1,2,4] i) (rep := ![0,1,2,4,7])
    (by decide +kernel)

theorem fold_031547 : hom (k := 8) A [(0,3),(1,5),(4,7)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![1,0,3,1,2,0,4,2] i) (rep := ![1,0,4,2,6])
    (by decide +kernel)

theorem fold_031625 : hom (k := 8) A [(0,3),(1,6),(2,5)] = ghom A triangleTwoRoutes :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,4,2,1,3] i) (rep := ![0,1,2,7,4])
    (by decide +kernel)

theorem fold_041526 : hom (k := 8) A [(0,4),(1,5),(2,6)] = ghom A k23 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,4,2,0,1,4,3] i) (rep := ![0,1,3,7,2])
    (by decide +kernel)

theorem fold_02040613 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,3)] = ghom A star3 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,2,0,3] i) (rep := ![0,1,5,7])
    (by decide +kernel)

theorem fold_02040615 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,5)] = ghom A star3 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,1,0,3] i) (rep := ![0,1,3,7])
    (by decide +kernel)

theorem fold_02041315 : hom (k := 8) A [(0,2),(0,4),(1,3),(1,5)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,1,3,2] i) (rep := ![0,1,7,6])
    (by decide +kernel)

theorem fold_02041316 : hom (k := 8) A [(0,2),(0,4),(1,3),(1,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,2,1,3] i) (rep := ![0,1,5,7])
    (by decide +kernel)

theorem fold_02041357 : hom (k := 8) A [(0,2),(0,4),(1,3),(5,7)] = ghom A path4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,2,0,1,3,1] i) (rep := ![0,5,1,6])
    (by decide +kernel)

theorem fold_02041517 : hom (k := 8) A [(0,2),(0,4),(1,5),(1,7)] = ghom A path4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,1,3,1] i) (rep := ![0,1,3,6])
    (by decide +kernel)

theorem fold_02041536 : hom (k := 8) A [(0,2),(0,4),(1,5),(3,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,1,0,2,1,3] i) (rep := ![0,3,1,7])
    (by decide +kernel)

theorem fold_02041537 : hom (k := 8) A [(0,2),(0,4),(1,5),(3,7)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,1,3,2] i) (rep := ![0,1,3,6])
    (by decide +kernel)

theorem fold_02041635 : hom (k := 8) A [(0,2),(0,4),(1,6),(3,5)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,2,1,3] i) (rep := ![0,1,3,7])
    (by decide +kernel)

theorem fold_02041657 : hom (k := 8) A [(0,2),(0,4),(1,6),(5,7)] = ghom A paw :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,3,0,2,1,2] i) (rep := ![0,1,5,3])
    (by decide +kernel)

theorem fold_02041735 : hom (k := 8) A [(0,2),(0,4),(1,7),(3,5)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,2,3,1] i) (rep := ![0,1,3,6])
    (by decide +kernel)

theorem fold_02051316 : hom (k := 8) A [(0,2),(0,5),(1,3),(1,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,2,0,1,3] i) (rep := ![0,1,4,7])
    (by decide +kernel)

theorem fold_02051346 : hom (k := 8) A [(0,2),(0,5),(1,3),(4,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,2,1,0,1,3] i) (rep := ![0,4,1,7])
    (by decide +kernel)

theorem fold_02051347 : hom (k := 8) A [(0,2),(0,5),(1,3),(4,7)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,2,1,0,3,1] i) (rep := ![0,4,1,6])
    (by decide +kernel)

theorem fold_02051416 : hom (k := 8) A [(0,2),(0,5),(1,4),(1,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,1,0,1,3] i) (rep := ![0,1,3,7])
    (by decide +kernel)

theorem fold_02051436 : hom (k := 8) A [(0,2),(0,5),(1,4),(3,6)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,1,2,0,1,3] i) (rep := ![0,3,1,7])
    (by decide +kernel)

theorem fold_02051437 : hom (k := 8) A [(0,2),(0,5),(1,4),(3,7)] = ghom A diamond :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,2,0,1,2,0,3,1] i) (rep := ![0,3,1,6])
    (by decide +kernel)

theorem fold_02053647 : hom (k := 8) A [(0,2),(0,5),(3,6),(4,7)] = ghom A paw :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,1,2,0,1,2] i) (rep := ![0,3,4,1])
    (by decide +kernel)

theorem fold_02053746 : hom (k := 8) A [(0,2),(0,5),(3,7),(4,6)] = ghom A paw :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,3,0,1,2,0,2,1] i) (rep := ![0,3,4,1])
    (by decide +kernel)

theorem fold_02134657 : hom (k := 8) A [(0,2),(1,3),(4,6),(5,7)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,3,2,3,2] i) (rep := ![0,1,5,4])
    (by decide +kernel)

theorem fold_02143657 : hom (k := 8) A [(0,2),(1,4),(3,6),(5,7)] = ghom A k4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,1,3,2,3] i) (rep := ![0,1,3,5])
    (by decide +kernel)

theorem fold_02153647 : hom (k := 8) A [(0,2),(1,5),(3,6),(4,7)] = ghom A k4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,3,1,2,3] i) (rep := ![0,1,3,4])
    (by decide +kernel)

theorem fold_02153746 : hom (k := 8) A [(0,2),(1,5),(3,7),(4,6)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,3,1,3,2] i) (rep := ![0,1,3,4])
    (by decide +kernel)

theorem fold_03152647 : hom (k := 8) A [(0,3),(1,5),(2,6),(4,7)] = ghom A k4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,1,2,3] i) (rep := ![0,1,2,4])
    (by decide +kernel)

theorem fold_03162547 : hom (k := 8) A [(0,3),(1,6),(2,5),(4,7)] = ghom A k4 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,2,0,3,2,1,3] i) (rep := ![0,1,2,4])
    (by decide +kernel)

theorem fold_04152637 : hom (k := 8) A [(0,4),(1,5),(2,6),(3,7)] = ghom A square :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,3,2,0,1,3,2] i) (rep := ![0,1,3,2])
    (by decide +kernel)

theorem fold_0204061315 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,3),(1,5)] = ghom A path3 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,1,0,2] i) (rep := ![0,1,7])
    (by decide +kernel)

theorem fold_0204061357 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,3),(5,7)] = ghom A path3 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,2,0,2] i) (rep := ![0,1,5])
    (by decide +kernel)

theorem fold_0204061537 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,5),(3,7)] = ghom A path3 :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,1,0,2] i) (rep := ![0,1,3])
    (by decide +kernel)

theorem fold_0204131657 : hom (k := 8) A [(0,2),(0,4),(1,3),(1,6),(5,7)] = ghom A triangle :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,2,1,2] i) (rep := ![0,1,5])
    (by decide +kernel)

theorem fold_0204151736 : hom (k := 8) A [(0,2),(0,4),(1,5),(1,7),(3,6)] = ghom A triangle :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,0,1,2,1] i) (rep := ![0,1,3])
    (by decide +kernel)

theorem fold_0205131647 : hom (k := 8) A [(0,2),(0,5),(1,3),(1,6),(4,7)] = ghom A triangle :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,2,0,1,2] i) (rep := ![0,1,4])
    (by decide +kernel)

theorem fold_0205141637 : hom (k := 8) A [(0,2),(0,5),(1,4),(1,6),(3,7)] = ghom A triangle :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,2,1,0,1,2] i) (rep := ![0,1,3])
    (by decide +kernel)

theorem fold_020406131517 : hom (k := 8) A [(0,2),(0,4),(0,6),(1,3),(1,5),(1,7)] = ghom A edge :=
  hom_folds A hA hI (blk := fun i : ZMod 8 => ![0,1,0,1,0,1,0,1] i) (rep := ![0,1])
    (by decide +kernel)

end

/-- The corrected eighth trace: the signed homomorphism sums of the 35 quotient graphs. -/
def closed [Fintype V] (A : Mat V) : ℚ :=
  ghom A octagon - 8 * ghom A hexagonLeaf - 8 * ghom A trianglePentagon
    - 4 * ghom A twoSquares + 16 * ghom A squareTwoLeaves + 8 * ghom A squareLeavesAdjacent
    + 8 * ghom A squareTail + 4 * ghom A squareLeavesOpposite + 8 * ghom A hexagon
    + 16 * ghom A bowtieLeafCenter + 16 * ghom A bowtieLeafSide + 24 * ghom A theta124
    + 4 * ghom A triangleBridge + 12 * ghom A theta133 + 24 * ghom A theta1223 + 2 * ghom A k24
    - 12 * ghom A star4 - 16 * ghom A fork - 4 * ghom A path5 - 96 * ghom A squareLeaf
    - 96 * ghom A diamondHubLeaf - 72 * ghom A bowtie - 24 * ghom A diamondSideLeaf
    - 32 * ghom A theta123 - 16 * ghom A k23 - 64 * ghom A triangleTwoRoutes + 72 * ghom A star3
    + 48 * ghom A path4 + 64 * ghom A paw + 73 * ghom A square + 272 * ghom A diamond
    + 22 * ghom A k4 - 132 * ghom A path3 - 112 * ghom A triangle + 36 * ghom A edge

/-- The eight-cycles of a simple host are one sixteenth of the corrected eighth trace. -/
theorem corrected [Fintype V] [DecidableEq V] (N : V → List V) (hn : ∀ a, a ∉ N a)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    closed (Four.adjacency N) / 16 = (Necklace.count 8 N : ℚ) := by
  have hA : ∀ a b, Four.adjacency N b a = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, Matrix.of_apply, List.mem_toFinset, hs a b]
  have hI : ∀ a b, Four.adjacency N a b * Four.adjacency N a b = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, Matrix.of_apply]
    split_ifs <;> norm_num
  have h := CycleKernel.labeled_eq shapes table N hn hs
  simp only [shapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [fold_nil _ hA hI, fold_02 _ hA hI, fold_03 _ hA hI, fold_04 _ hA hI, fold_0204 _ hA hI,
    fold_0205 _ hA hI, fold_0213 _ hA hI, fold_0214 _ hA hI, fold_0215 _ hA hI, fold_0235 _ hA hI,
    fold_0236 _ hA hI, fold_0237 _ hA hI, fold_0246 _ hA hI, fold_0314 _ hA hI, fold_0315 _ hA hI,
    fold_0316 _ hA hI, fold_0347 _ hA hI, fold_0415 _ hA hI, fold_0426 _ hA hI, fold_020406 _ hA hI,
    fold_020413 _ hA hI, fold_020415 _ hA hI, fold_020416 _ hA hI, fold_020417 _ hA hI,
    fold_020457 _ hA hI, fold_020513 _ hA hI, fold_020514 _ hA hI, fold_020536 _ hA hI,
    fold_020537 _ hA hI, fold_020546 _ hA hI, fold_021346 _ hA hI, fold_021347 _ hA hI,
    fold_021435 _ hA hI, fold_021436 _ hA hI, fold_021437 _ hA hI, fold_021457 _ hA hI,
    fold_021536 _ hA hI, fold_021537 _ hA hI, fold_021546 _ hA hI, fold_023647 _ hA hI,
    fold_023746 _ hA hI, fold_031425 _ hA hI, fold_031426 _ hA hI, fold_031526 _ hA hI,
    fold_031547 _ hA hI, fold_031625 _ hA hI, fold_041526 _ hA hI, fold_02040613 _ hA hI,
    fold_02040615 _ hA hI, fold_02041315 _ hA hI, fold_02041316 _ hA hI, fold_02041357 _ hA hI,
    fold_02041517 _ hA hI, fold_02041536 _ hA hI, fold_02041537 _ hA hI, fold_02041635 _ hA hI,
    fold_02041657 _ hA hI, fold_02041735 _ hA hI, fold_02051316 _ hA hI, fold_02051346 _ hA hI,
    fold_02051347 _ hA hI, fold_02051416 _ hA hI, fold_02051436 _ hA hI, fold_02051437 _ hA hI,
    fold_02053647 _ hA hI, fold_02053746 _ hA hI, fold_02134657 _ hA hI, fold_02143657 _ hA hI,
    fold_02153647 _ hA hI, fold_02153746 _ hA hI, fold_03152647 _ hA hI, fold_03162547 _ hA hI,
    fold_04152637 _ hA hI, fold_0204061315 _ hA hI, fold_0204061357 _ hA hI,
    fold_0204061537 _ hA hI, fold_0204131657 _ hA hI, fold_0204151736 _ hA hI,
    fold_0205131647 _ hA hI, fold_0205141637 _ hA hI, fold_020406131517 _ hA hI] at h
  rw [Necklace.normalization (by decide : 3 ≤ 8) N hs] at h
  rw [Necklace.count_eq (by decide : 3 ≤ 8) N hs, closed]
  push_cast at h
  linarith

end DyadicRank.Eight
