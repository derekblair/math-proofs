import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15815. A private group that is empty is not listed. -/
def contact15815 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 5}, {1, 2, 3}, {3, 4, 5}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15815_nz : NeZero contact15815.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15815_plainE : contact15815.plainE := by
  decide +kernel

def contact15815Leaf0 : List (Contact.Entry contact15815.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 72),
    (.basic (.pos (.cap 1)), 10),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 40),
    (.basic (.pos (.cap 5)), 40),
    (.basic (.pos (.floor {0, 2} [0, 1, 3, 8])), 12),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 7),
    (.basic (.pos (.floor {0, 1, 3} [0, 1, 2, 4, 7, 9])), 10),
    (.basic (.pos (.floor {0, 2, 4} [0, 1, 3, 5, 8, 10])), 10),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 9])), 10),
    (.basic (.pos (.floor {2, 3, 4} [0, 3, 4, 5, 10])), 30),
    (.basic (.pos (.floor {3, 4, 5} [0, 4, 5, 6, 11, 12, 14])), 40),
    (.basic (.pos (.contact 0 1)), 50),
    (.basic (.pos (.contact 0 2)), 32),
    (.basic (.pos (.contact 0 3)), 8),
    (.basic (.pos (.contact 0 4)), 2),
    (.basic (.pos (.contact 0 5)), 10),
    (.basic (.pos (.nosilent 0 7 1 2)), 62),
    (.basic (.pos (.nosilent 0 8 1 3)), 50),
    (.basic (.pos (.pair 1 4 (none : Option (Fin 15)))), 10),
    (.basic (.pos (.pair 1 5 (none : Option (Fin 15)))), 30),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 14])), 32),
    (.basic (.pos (.sees 1 5 [6, 11, 12, 14])), 10),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 14])), 12),
    (.basic (.pos (.sees 4 0 [1, 7, 8])), 30),
    (.basic (.pos (.sees 4 2 [3, 8, 10, 13])), 10),
    (.basic (.pos (.sees 5 0 [1, 7, 8])), 10),
    (.basic (.pos (.sees 5 1 [2, 7, 9, 13])), 30),
    (.basic (.pos (.sees 13 0 [1, 7, 8])), 10),
    (.line 0 9 [0, 2, 4, 9] 1 (-4) (26), 8),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 5),
    (.line 0 13 [0, 2, 3, 4, 9, 13] 1 (-5) (38), 12) ]

theorem contact15815Leaf0_closed : Contact.Closed contact15815 [] :=
  Contact.leaf contact15815Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15815_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (5, 1), (10, 1), (20, 1), (40, 1), (48, 1), (14, 1), (56, 1)] :=
  Contact.dead contact15815_plainE (by decide +kernel) contact15815Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 5, 10, 20, 40, 48, 14, 56]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
