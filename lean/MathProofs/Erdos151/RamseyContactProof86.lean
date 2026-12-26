import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15864. A private group that is empty is not listed. -/
def contact15864 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 3}, {2, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15864_nz : NeZero contact15864.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15864_plainE : contact15864.plainE := by
  decide +kernel

def contact15864Leaf0 : List (Contact.Entry contact15864.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 4496),
    (.basic (.pos (.cap 2)), 1072),
    (.basic (.pos (.cap 3)), 984),
    (.basic (.pos (.cap 4)), 1220),
    (.basic (.pos (.cap 5)), 984),
    (.basic (.pos (.cap 6)), 984),
    (.basic (.pos (.paircap 3 12)), 352),
    (.basic (.pos (.paircap 9 12)), 984),
    (.basic (.pos (.floor {1, 4} [0, 2, 5])), 384),
    (.basic (.pos (.floor {1, 5} [0, 2, 6])), 384),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 465),
    (.basic (.pos (.floor {3, 4} [0, 4, 5, 10])), 343),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 647),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 13])), 1072),
    (.basic (.pos (.floor {1, 2, 3} [0, 2, 3, 4, 8, 9])), 532),
    (.basic (.pos (.floor {1, 2, 4} [0, 2, 3, 5, 8])), 632),
    (.basic (.pos (.floor {1, 2, 5} [0, 2, 3, 6, 8])), 632),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 10])), 304),
    (.basic (.pos (.floor {2, 3, 4, 5} [0, 3, 4, 5, 6, 9, 10, 11, 12, 14])), 984),
    (.basic (.pos (.contact 0 1)), 3424),
    (.basic (.pos (.contact 0 2)), 1368),
    (.basic (.pos (.contact 0 5)), 1276),
    (.basic (.pos (.contact 0 6)), 1276),
    (.basic (.pos (.nosilent 0 7 1 2)), 3424),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 352),
    (.basic (.pos (.pair 1 6 (none : Option (Fin 15)))), 352),
    (.basic (.pos (.sees 0 2 [3, 8, 9, 14])), 1400),
    (.basic (.pos (.sees 2 3 [4, 9, 10, 11, 13])), 384),
    (.basic (.pos (.sees 2 4 [5, 10, 12, 14])), 384),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 14])), 688),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 984),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 148),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 632),
    (.basic (.pos (.sees 5 1 [2, 7, 8, 13])), 352),
    (.basic (.pos (.sees 6 0 [1, 7, 13])), 632),
    (.basic (.pos (.sees 6 1 [2, 7, 8, 13])), 352),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 260),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 223),
    (.line 0 10 [0, 4, 5, 10] 1 (-4) (26), 573),
    (.line 0 11 [0, 4, 6, 11] 1 (-4) (26), 573),
    (.line 0 12 [0, 5, 6, 12] 1 (-4) (26), 632),
    (.line 0 13 [0, 1, 2, 4, 7, 13] 0 (-1) (1), 3424),
    (.line 0 14 [0, 3, 5, 6, 12, 14] 1 (-5) (38), 352) ]

theorem contact15864Leaf0_closed : Contact.Closed contact15864 [] :=
  Contact.leaf contact15864Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15864_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (24, 1), (40, 1), (48, 1), (11, 1), (52, 1)] :=
  Contact.dead contact15864_plainE (by decide +kernel) contact15864Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 40, 48, 11, 52]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
