import MathProofs.Erdos151.RamseyContactCertificate

namespace Erdos151

set_option maxRecDepth 4096

/-- The labels, the sizes of their classes and the ordered edge total of
representative 15855. A private group that is empty is not listed. -/
def contact15855 : Config :=
  ⟨[(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 5}, {4, 5}, {0, 2, 5}, {1, 3, 4}],
   [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 262⟩

/-- The numerals of the statements below refer to this order. -/
instance contact15855_nz : NeZero contact15855.n := ⟨by decide⟩

/-- The configuration lists the blank and the singletons of its private
groups that are not empty, lists no label twice, lists only the blank,
singletons and labels of at least two marks, and gives a positive size to
every class. -/
theorem contact15855_plainE : contact15855.plainE := by
  decide +kernel

def contact15855Leaf0 : List (Contact.Entry contact15855.n × ℤ) :=
  [ (.basic (.pos (.cap 0)), 28),
    (.basic (.pos (.cap 2)), 4),
    (.basic (.pos (.cap 3)), 12),
    (.basic (.pos (.cap 4)), 4),
    (.basic (.pos (.cap 5)), 4),
    (.basic (.pos (.paircap 10 11)), 4),
    (.basic (.pos (.floor {1, 2} [0, 2, 3, 8])), 10),
    (.basic (.pos (.floor {2, 3} [0, 3, 4, 9])), 11),
    (.basic (.pos (.floor {2, 4} [0, 3, 5, 10])), 11),
    (.basic (.pos (.floor {3, 5} [0, 4, 6, 11])), 4),
    (.basic (.pos (.floor {4, 5} [0, 5, 6, 12])), 4),
    (.basic (.pos (.floor {1, 3, 4} [0, 2, 4, 5, 14])), 4),
    (.basic (.pos (.floor {1, 2, 3, 4} [0, 2, 3, 4, 5, 8, 9, 10, 14])), 4),
    (.basic (.pos (.contact 0 1)), 24),
    (.basic (.pos (.contact 0 2)), 4),
    (.basic (.pos (.contact 0 6)), 4),
    (.basic (.pos (.nosilent 0 7 1 2)), 12),
    (.basic (.pos (.sees 0 1 [2, 7, 8, 14])), 4),
    (.basic (.pos (.sees 0 3 [4, 9, 11, 14])), 8),
    (.basic (.pos (.sees 0 4 [5, 10, 12, 14])), 8),
    (.basic (.pos (.sees 0 5 [6, 11, 12, 13])), 16),
    (.basic (.pos (.sees 2 5 [6, 11, 12, 13])), 4),
    (.basic (.pos (.sees 3 0 [1, 7, 13])), 12),
    (.basic (.pos (.sees 3 5 [6, 11, 12, 13])), 12),
    (.basic (.pos (.sees 4 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 5 0 [1, 7, 13])), 4),
    (.basic (.pos (.sees 11 4 [5, 10, 12, 14])), 4),
    (.line 0 7 [0, 1, 2, 7] 1 (-2) (31), 4),
    (.line 0 8 [0, 2, 3, 8] 1 (-4) (26), 2),
    (.line 0 9 [0, 3, 4, 9] 1 (-4) (26), 1),
    (.line 0 10 [0, 3, 5, 10] 1 (-4) (26), 1) ]

theorem contact15855Leaf0_closed : Contact.Closed contact15855 [] :=
  Contact.leaf contact15855Leaf0 (by decide +kernel) (by decide +kernel)

theorem contact15855_dead : Cnt.Dead 262 [(0, 7), (1, 4), (2, 3), (4, 3), (8, 3), (16, 3), (32, 3), (3, 1), (6, 1), (12, 1), (20, 1), (40, 1), (48, 1), (37, 1), (26, 1)] :=
  Contact.dead contact15855_plainE (by decide +kernel) contact15855Leaf0_closed
    (ms := [0, 1, 2, 4, 8, 16, 32, 3, 6, 12, 20, 40, 48, 37, 26]) (ss := [7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1])
    (by decide +kernel) rfl (by decide +kernel)

end Erdos151
