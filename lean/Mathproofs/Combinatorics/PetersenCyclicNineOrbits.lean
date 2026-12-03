import Mathproofs.Combinatorics.PetersenCyclicNine

/-! Exact orbit certificates for normalized first-stage cyclic three-voltages. -/
namespace Mathproofs.PetersenCyclicNineOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev Move := Nat × Nat × Nat × Bool

def base : List (Nat × Nat) := [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

def chords : List (Nat × Nat) := [(3, 4), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

def treePaths : List (List Nat) := [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 4], [0, 5], [0, 1, 6], [0, 1, 2, 7], [0, 1, 2, 3, 8], [0, 4, 9]]

def reps : List (List Nat) := [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 2], [0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 0, 2], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 2], [0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 1, 2], [0, 0, 1, 2, 2, 1], [0, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 1], [0, 1, 2, 1, 2, 1], [1, 1, 0, 1, 1, 0]]

def autos : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 7, 5, 4, 6, 3, 9, 8], [0, 4, 3, 2, 1, 5, 9, 8, 7, 6], [0, 4, 3, 8, 5, 1, 9, 2, 6, 7], [0, 5, 7, 2, 1, 4, 8, 9, 3, 6], [0, 5, 7, 9, 4, 1, 8, 2, 6, 3], [1, 2, 3, 4, 0, 6, 7, 8, 9, 5], [1, 2, 3, 8, 6, 0, 7, 4, 5, 9], [1, 6, 8, 3, 2, 0, 9, 5, 4, 7], [1, 6, 8, 5, 0, 2, 9, 3, 7, 4], [2, 3, 4, 9, 7, 1, 8, 0, 6, 5], [2, 7, 5, 8, 3, 1, 9, 0, 6, 4], [3, 4, 0, 5, 8, 2, 9, 1, 7, 6], [3, 8, 5, 7, 2, 4, 6, 0, 9, 1], [4, 9, 6, 8, 3, 0, 7, 1, 5, 2], [0, 1, 6, 8, 5, 4, 2, 9, 3, 7], [0, 1, 6, 9, 4, 5, 2, 8, 7, 3], [0, 4, 9, 6, 1, 5, 3, 7, 8, 2], [1, 2, 7, 5, 0, 6, 3, 9, 8, 4], [2, 3, 8, 6, 1, 7, 4, 5, 9, 0], [3, 4, 9, 7, 2, 8, 0, 6, 5, 1], [0, 4, 9, 7, 5, 1, 3, 6, 2, 8], [1, 0, 4, 3, 2, 6, 5, 9, 8, 7], [1, 0, 4, 9, 6, 2, 5, 3, 7, 8], [1, 0, 5, 7, 2, 6, 4, 8, 9, 3], [1, 0, 5, 8, 6, 2, 4, 7, 3, 9], [1, 2, 7, 9, 6, 0, 3, 5, 4, 8], [2, 1, 0, 4, 3, 7, 6, 5, 9, 8], [2, 1, 0, 5, 7, 3, 6, 4, 8, 9], [2, 1, 6, 8, 3, 7, 0, 9, 5, 4], [2, 1, 6, 9, 7, 3, 0, 8, 4, 5], [2, 3, 8, 5, 7, 1, 4, 6, 0, 9], [3, 2, 1, 0, 4, 8, 7, 6, 5, 9], [3, 2, 1, 6, 8, 4, 7, 0, 9, 5], [3, 2, 7, 5, 8, 4, 1, 9, 0, 6], [3, 2, 7, 9, 4, 8, 1, 5, 6, 0], [3, 4, 9, 6, 8, 2, 0, 7, 1, 5], [4, 0, 1, 2, 3, 9, 5, 6, 7, 8], [4, 0, 1, 6, 9, 3, 5, 2, 8, 7], [4, 0, 5, 7, 9, 3, 1, 8, 2, 6], [4, 0, 5, 8, 3, 9, 1, 7, 6, 2], [4, 3, 2, 7, 9, 0, 8, 1, 5, 6], [4, 3, 8, 6, 9, 0, 2, 5, 1, 7], [5, 0, 1, 2, 7, 8, 4, 6, 3, 9], [5, 0, 1, 6, 8, 7, 4, 2, 9, 3], [5, 0, 4, 3, 8, 7, 1, 9, 2, 6], [5, 0, 4, 9, 7, 8, 1, 3, 6, 2], [5, 7, 2, 3, 8, 0, 9, 1, 4, 6], [5, 7, 9, 6, 8, 0, 2, 4, 1, 3], [6, 1, 0, 4, 9, 8, 2, 5, 3, 7], [6, 1, 0, 5, 8, 9, 2, 4, 7, 3], [6, 1, 2, 3, 8, 9, 0, 7, 4, 5], [6, 1, 2, 7, 9, 8, 0, 3, 5, 4], [6, 8, 3, 4, 9, 1, 5, 2, 0, 7], [6, 8, 5, 7, 9, 1, 3, 0, 2, 4], [7, 2, 1, 0, 5, 9, 3, 6, 4, 8], [7, 2, 1, 6, 9, 5, 3, 0, 8, 4], [7, 2, 3, 4, 9, 5, 1, 8, 0, 6], [7, 2, 3, 8, 5, 9, 1, 4, 6, 0], [7, 5, 0, 4, 9, 2, 8, 1, 3, 6], [7, 5, 8, 6, 9, 2, 0, 3, 1, 4], [8, 3, 2, 1, 6, 5, 4, 7, 0, 9], [8, 3, 2, 7, 5, 6, 4, 1, 9, 0], [8, 3, 4, 0, 5, 6, 2, 9, 1, 7], [8, 3, 4, 9, 6, 5, 2, 0, 7, 1], [8, 5, 0, 1, 6, 3, 7, 4, 2, 9], [8, 5, 7, 9, 6, 3, 0, 2, 4, 1], [9, 4, 0, 1, 6, 7, 3, 5, 2, 8], [9, 4, 0, 5, 7, 6, 3, 1, 8, 2], [9, 4, 3, 2, 7, 6, 0, 8, 1, 5], [9, 4, 3, 8, 6, 7, 0, 2, 5, 1], [9, 6, 1, 2, 7, 4, 8, 0, 3, 5], [9, 6, 8, 5, 7, 4, 1, 3, 0, 2], [0, 5, 8, 3, 4, 1, 7, 6, 2, 9], [1, 6, 9, 4, 0, 2, 8, 7, 3, 5], [2, 3, 4, 0, 1, 7, 8, 9, 5, 6], [2, 7, 5, 0, 1, 3, 9, 8, 4, 6], [2, 7, 9, 4, 3, 1, 5, 6, 0, 8], [3, 4, 0, 1, 2, 8, 9, 5, 6, 7], [3, 8, 5, 0, 4, 2, 6, 7, 1, 9], [3, 8, 6, 1, 2, 4, 5, 9, 0, 7], [4, 3, 2, 1, 0, 9, 8, 7, 6, 5], [4, 9, 6, 1, 0, 3, 7, 8, 2, 5], [4, 9, 7, 2, 3, 0, 6, 5, 1, 8], [5, 7, 2, 1, 0, 8, 9, 3, 6, 4], [5, 8, 3, 2, 7, 0, 6, 4, 1, 9], [6, 9, 4, 0, 1, 8, 7, 3, 5, 2], [7, 5, 0, 1, 2, 9, 8, 4, 6, 3], [8, 6, 1, 0, 5, 3, 9, 2, 4, 7], [0, 5, 8, 6, 1, 4, 7, 3, 9, 2], [1, 6, 9, 7, 2, 0, 8, 4, 5, 3], [2, 7, 9, 6, 1, 3, 5, 4, 8, 0], [3, 8, 6, 9, 4, 2, 5, 1, 7, 0], [4, 3, 8, 5, 0, 9, 2, 6, 7, 1], [4, 9, 7, 5, 0, 3, 6, 2, 8, 1], [5, 8, 6, 9, 7, 0, 3, 1, 4, 2], [7, 9, 6, 8, 5, 2, 4, 1, 3, 0], [5, 7, 9, 4, 0, 8, 2, 6, 3, 1], [5, 8, 6, 1, 0, 7, 3, 9, 2, 4], [6, 9, 7, 2, 1, 8, 4, 5, 3, 0], [7, 5, 8, 3, 2, 9, 0, 6, 4, 1], [8, 6, 9, 4, 3, 5, 1, 7, 0, 2]]


def undirected (a b : Nat) : Bool :=
  base.any (fun (u,v) => (u == a && v == b) || (u == b && v == a))

def legalAuto (p : List Nat) : Bool :=
  p.length == 10 && p.eraseDups.length == 10 &&
    p.all (fun u => decide (u < 10)) &&
    base.all (fun (a,b) => undirected p[a]! p[b]!)

def arrowVoltage (v : List Nat) (a b : Nat) : Int :=
  match (chords.zip v).find? (fun ((u,w),_) =>
      (u == a && w == b) || (u == b && w == a)) with
  | none => 0
  | some ((u,_),c) => if u == a then Int.ofNat c else -(Int.ofNat c)

def pre (p : List Nat) (u : Nat) : Nat :=
  ((List.range 10).find? (fun i => p[i]! == u)).getD 0

def transported (v p : List Nat) (negate : Bool) : List Nat :=
  let g (a b : Nat) := arrowVoltage v (pre p a) (pre p b)
  let h (a : Nat) :=
    let w := treePaths[a]!
    ((w.zip w.tail).map (fun (i,j) => g i j)).sum
  let s : Int := if negate then -1 else 1
  chords.map (fun (a,b) => (s * (g a b + h a - h b) % 3).toNat)

def digits (n : Nat) : List Nat :=
  (List.range 6).map (fun i => n / 3^i % 3)

def check (r : Move) : Bool :=
  let (n,i,j,sign) := r
  decide (i < reps.length) && decide (j < autos.length) &&
    transported reps[i]! autos[j]! sign == digits n

theorem legalAutos : autos.all legalAuto = true := by decide

def moves0 : List Move := [(1, 0, 9, false), (2, 0, 9, true), (3, 0, 8, false), (4, 4, 15, true), (5, 4, 88, true), (6, 0, 8, true), (7, 4, 88, false), (8, 4, 15, false), (9, 0, 6, true), (10, 2, 26, false), (11, 3, 21, false), (12, 0, 10, false), (13, 2, 52, false), (14, 3, 52, false), (15, 1, 6, false), (16, 6, 30, false), (17, 5, 30, true), (18, 0, 6, false), (19, 3, 21, true), (20, 2, 26, true), (21, 1, 6, true), (22, 5, 30, false), (23, 6, 30, true), (24, 0, 10, true), (25, 3, 52, true), (26, 2, 52, true), (27, 0, 2, true), (28, 2, 55, false), (29, 3, 55, true), (30, 2, 37, false), (31, 7, 74, false), (32, 6, 74, true), (33, 3, 37, true), (34, 6, 90, true), (35, 4, 82, false), (36, 0, 1, true), (37, 1, 16, false), (38, 0, 5, true), (39, 3, 23, false), (40, 5, 16, false), (41, 3, 49, true), (42, 2, 23, true), (43, 6, 16, true), (44, 2, 49, true), (45, 1, 1, true), (46, 2, 21, true), (47, 2, 67, false), (48, 2, 71, false), (49, 5, 90, false), (50, 4, 74, true), (51, 2, 10, true), (52, 8, 74, false), (53, 5, 74, true), (54, 0, 2, false), (55, 3, 55, false), (56, 2, 55, true)]

theorem verified0 : moves0.all check = true := by decide

def moves1 : List Move := [(57, 3, 37, false), (58, 4, 82, true), (59, 6, 90, false), (60, 2, 37, true), (61, 6, 74, false), (62, 7, 74, true), (63, 1, 1, false), (64, 2, 67, true), (65, 2, 21, false), (66, 2, 10, false), (67, 5, 74, false), (68, 8, 74, true), (69, 2, 71, true), (70, 4, 74, false), (71, 5, 90, true), (72, 0, 1, false), (73, 0, 5, false), (74, 1, 16, true), (75, 2, 23, false), (76, 2, 49, false), (77, 6, 16, false), (78, 3, 23, true), (79, 3, 49, false), (80, 5, 16, true), (81, 0, 4, true), (82, 3, 43, true), (83, 2, 43, false), (84, 3, 32, true), (85, 4, 80, false), (86, 6, 9, true), (87, 2, 32, false), (88, 6, 8, true), (89, 7, 8, false), (90, 2, 27, false), (91, 8, 4, true), (92, 5, 39, false), (93, 4, 81, true), (94, 6, 19, true), (95, 6, 31, false), (96, 5, 6, false), (97, 6, 92, true), (98, 10, 73, true), (99, 3, 27, false), (100, 3, 46, false), (101, 5, 5, false), (102, 6, 6, false), (103, 6, 42, false), (104, 11, 7, false), (105, 4, 6, false), (106, 4, 85, false), (107, 7, 31, true), (108, 0, 12, false), (109, 4, 4, true), (110, 4, 76, true), (111, 4, 75, true), (112, 12, 0, false)]

theorem verified1 : moves1.all check = true := by decide

def moves2 : List Move := [(113, 12, 19, true), (114, 4, 2, true), (115, 12, 17, true), (116, 12, 1, false), (117, 3, 1, false), (118, 6, 24, false), (119, 4, 24, false), (120, 3, 35, false), (121, 6, 54, true), (122, 4, 79, false), (123, 5, 10, false), (124, 11, 15, true), (125, 7, 73, true), (126, 2, 41, false), (127, 6, 39, true), (128, 7, 4, false), (129, 6, 10, false), (130, 11, 3, false), (131, 12, 15, true), (132, 2, 35, false), (133, 6, 13, false), (134, 7, 100, false), (135, 1, 2, true), (136, 6, 4, true), (137, 5, 4, false), (138, 6, 2, false), (139, 12, 20, false), (140, 11, 36, false), (141, 5, 2, true), (142, 11, 48, false), (143, 7, 101, false), (144, 2, 59, false), (145, 6, 5, false), (146, 2, 46, false), (147, 6, 41, false), (148, 11, 31, true), (149, 6, 93, true), (150, 7, 75, false), (151, 12, 18, false), (152, 7, 93, false), (153, 2, 1, false), (154, 4, 87, true), (155, 5, 24, false), (156, 8, 75, true), (157, 6, 89, true), (158, 6, 95, true), (159, 5, 41, true), (160, 6, 73, false), (161, 10, 89, true), (162, 0, 4, false), (163, 2, 43, true), (164, 3, 43, false), (165, 2, 32, true), (166, 7, 8, true), (167, 6, 8, false), (168, 3, 32, false)]

theorem verified2 : moves2.all check = true := by decide

def moves3 : List Move := [(169, 6, 9, false), (170, 4, 80, true), (171, 3, 27, true), (172, 5, 5, true), (173, 3, 46, true), (174, 4, 6, true), (175, 7, 31, false), (176, 4, 85, true), (177, 6, 6, true), (178, 11, 7, true), (179, 6, 42, true), (180, 2, 27, true), (181, 5, 39, true), (182, 8, 4, false), (183, 5, 6, true), (184, 10, 73, false), (185, 6, 92, false), (186, 4, 81, false), (187, 6, 31, true), (188, 6, 19, false), (189, 1, 2, false), (190, 5, 4, true), (191, 6, 4, false), (192, 5, 2, false), (193, 7, 101, true), (194, 11, 48, true), (195, 6, 2, true), (196, 11, 36, true), (197, 12, 20, true), (198, 2, 1, true), (199, 5, 24, true), (200, 4, 87, false), (201, 5, 41, false), (202, 10, 89, false), (203, 6, 73, true), (204, 8, 75, false), (205, 6, 95, false), (206, 6, 89, false), (207, 2, 59, true), (208, 2, 46, true), (209, 6, 5, true), (210, 7, 75, true), (211, 7, 93, true), (212, 12, 18, true), (213, 6, 41, true), (214, 6, 93, false), (215, 11, 31, false), (216, 0, 12, true), (217, 4, 76, false), (218, 4, 4, false), (219, 4, 2, false), (220, 12, 1, true), (221, 12, 17, false), (222, 4, 75, false), (223, 12, 19, false), (224, 12, 0, true)]

theorem verified3 : moves3.all check = true := by decide

def moves4 : List Move := [(225, 2, 41, true), (226, 7, 4, true), (227, 6, 39, false), (228, 2, 35, true), (229, 7, 100, true), (230, 6, 13, true), (231, 6, 10, true), (232, 12, 15, false), (233, 11, 3, true), (234, 3, 1, true), (235, 4, 24, true), (236, 6, 24, true), (237, 5, 10, true), (238, 7, 73, false), (239, 11, 15, false), (240, 3, 35, true), (241, 4, 79, true), (242, 6, 54, false), (243, 0, 0, false), (244, 3, 25, true), (245, 2, 25, false), (246, 1, 15, true), (247, 5, 15, true), (248, 6, 15, false), (249, 0, 3, false), (250, 3, 50, false), (251, 2, 50, false), (252, 3, 22, false), (253, 9, 1, true), (254, 9, 28, true), (255, 2, 33, false), (256, 5, 58, false), (257, 5, 31, false), (258, 2, 38, false), (259, 5, 21, false), (260, 5, 46, false), (261, 2, 22, true), (262, 9, 43, true), (263, 10, 33, true), (264, 2, 53, false), (265, 9, 3, false), (266, 10, 16, true), (267, 3, 33, false), (268, 3, 34, true), (269, 8, 17, true), (270, 2, 0, false), (271, 5, 34, false), (272, 8, 76, true), (273, 5, 22, false), (274, 10, 17, true), (275, 6, 14, true), (276, 4, 78, true), (277, 6, 21, false), (278, 6, 17, true), (279, 4, 27, false), (280, 5, 44, false)]

theorem verified4 : moves4.all check = true := by decide

def moves5 : List Move := [(281, 2, 15, true), (282, 5, 38, true), (283, 8, 15, false), (284, 2, 63, false), (285, 2, 16, false), (286, 2, 68, false), (287, 1, 17, false), (288, 5, 27, false), (289, 9, 23, false), (290, 5, 14, false), (291, 7, 22, false), (292, 10, 23, false), (293, 7, 82, false), (294, 5, 23, false), (295, 2, 39, false), (296, 5, 17, false), (297, 3, 0, true), (298, 3, 58, true), (299, 5, 11, true), (300, 6, 22, true), (301, 6, 36, true), (302, 11, 16, false), (303, 4, 22, true), (304, 4, 86, true), (305, 7, 17, false), (306, 6, 27, false), (307, 5, 36, true), (308, 10, 28, true), (309, 8, 22, true), (310, 2, 70, true), (311, 5, 13, false), (312, 6, 23, false), (313, 4, 17, true), (314, 6, 46, true), (315, 4, 37, true), (316, 3, 15, false), (317, 6, 44, false), (318, 6, 38, false), (319, 2, 42, true), (320, 7, 15, true), (321, 3, 16, false), (322, 0, 14, false), (323, 2, 48, true), (324, 0, 7, true), (325, 0, 11, true), (326, 1, 18, true), (327, 2, 7, true), (328, 2, 51, true), (329, 6, 29, true), (330, 3, 3, true), (331, 3, 51, true), (332, 5, 29, false), (333, 4, 0, false), (334, 2, 30, true), (335, 5, 52, true), (336, 2, 29, false)]

theorem verified5 : moves5.all check = true := by decide

def moves6 : List Move := [(337, 1, 19, false), (338, 2, 62, false), (339, 5, 33, true), (340, 2, 69, false), (341, 8, 29, true), (342, 4, 32, false), (343, 3, 30, true), (344, 6, 52, false), (345, 6, 33, true), (346, 2, 36, false), (347, 7, 29, false), (348, 3, 29, true), (349, 0, 13, false), (350, 2, 60, false), (351, 3, 28, false), (352, 4, 18, false), (353, 6, 18, false), (354, 5, 3, false), (355, 7, 77, true), (356, 11, 26, false), (357, 3, 40, false), (358, 4, 83, false), (359, 6, 48, false), (360, 3, 24, true), (361, 2, 56, true), (362, 2, 44, true), (363, 9, 0, false), (364, 5, 35, true), (365, 5, 73, true), (366, 9, 27, false), (367, 5, 77, true), (368, 5, 40, true), (369, 5, 1, true), (370, 5, 26, true), (371, 7, 18, true), (372, 5, 96, true), (373, 5, 91, true), (374, 7, 99, false), (375, 9, 2, true), (376, 2, 57, true), (377, 10, 5, false), (378, 2, 28, true), (379, 4, 84, false), (380, 5, 18, true), (381, 8, 2, false), (382, 6, 91, false), (383, 6, 96, false), (384, 5, 12, false), (385, 6, 77, true), (386, 10, 21, false), (387, 6, 1, true), (388, 6, 26, true), (389, 8, 18, false), (390, 10, 0, false), (391, 6, 35, false), (392, 5, 93, false)]

theorem verified6 : moves6.all check = true := by decide

def moves7 : List Move := [(393, 5, 48, false), (394, 4, 77, true), (395, 2, 72, true), (396, 2, 24, true), (397, 3, 44, true), (398, 2, 54, true), (399, 10, 32, false), (400, 8, 73, false), (401, 10, 15, true), (402, 9, 32, false), (403, 3, 45, false), (404, 9, 5, false), (405, 1, 0, true), (406, 2, 31, false), (407, 2, 61, true), (408, 2, 65, false), (409, 5, 9, true), (410, 4, 8, false), (411, 2, 3, false), (412, 8, 8, true), (413, 5, 8, false), (414, 6, 0, false), (415, 10, 1, true), (416, 5, 42, true), (417, 6, 7, false), (418, 6, 58, true), (419, 4, 31, false), (420, 8, 6, true), (421, 5, 94, false), (422, 2, 64, true), (423, 5, 0, true), (424, 9, 4, true), (425, 5, 92, true), (426, 7, 6, true), (427, 10, 3, false), (428, 7, 80, true), (429, 5, 7, true), (430, 2, 34, true), (431, 5, 19, true), (432, 2, 47, false), (433, 2, 58, false), (434, 6, 11, false), (435, 7, 2, false), (436, 7, 36, false), (437, 12, 16, true), (438, 6, 12, false), (439, 6, 20, true), (440, 11, 21, true), (441, 6, 28, true), (442, 8, 24, false), (443, 6, 25, true), (444, 5, 54, true), (445, 2, 66, false), (446, 4, 73, true), (447, 10, 27, false), (448, 5, 20, false)]

theorem verified7 : moves7.all check = true := by decide

def moves8 : List Move := [(449, 6, 40, false), (450, 7, 0, true), (451, 5, 64, false), (452, 11, 1, false), (453, 11, 0, false), (454, 6, 64, true), (455, 12, 2, false), (456, 5, 66, true), (457, 1, 20, false), (458, 6, 66, false), (459, 2, 12, true), (460, 6, 34, false), (461, 7, 76, true), (462, 6, 3, true), (463, 11, 10, true), (464, 12, 6, true), (465, 2, 40, true), (466, 6, 94, true), (467, 7, 97, true), (468, 8, 0, false), (469, 10, 4, true), (470, 10, 24, false), (471, 10, 2, false), (472, 7, 34, true), (473, 7, 79, false), (474, 10, 22, true), (475, 7, 83, false), (476, 7, 39, true), (477, 5, 28, false), (478, 5, 25, false), (479, 7, 24, false), (480, 5, 95, false), (481, 5, 89, false), (482, 7, 98, false), (483, 9, 22, true), (484, 2, 45, false), (485, 10, 25, false), (486, 0, 0, true), (487, 2, 25, true), (488, 3, 25, false), (489, 0, 3, true), (490, 2, 50, true), (491, 3, 50, true), (492, 1, 15, false), (493, 6, 15, true), (494, 5, 15, false), (495, 2, 22, false), (496, 10, 33, false), (497, 9, 43, false), (498, 3, 33, true), (499, 8, 17, false), (500, 3, 34, false), (501, 2, 53, true), (502, 10, 16, false), (503, 9, 3, true), (504, 3, 22, true)]

theorem verified8 : moves8.all check = true := by decide

def moves9 : List Move := [(505, 9, 28, false), (506, 9, 1, false), (507, 2, 38, true), (508, 5, 46, true), (509, 5, 21, true), (510, 2, 33, true), (511, 5, 31, true), (512, 5, 58, true), (513, 3, 0, false), (514, 5, 11, false), (515, 3, 58, false), (516, 4, 22, false), (517, 7, 17, true), (518, 4, 86, false), (519, 6, 22, false), (520, 11, 16, true), (521, 6, 36, false), (522, 4, 37, false), (523, 6, 44, true), (524, 3, 15, true), (525, 3, 16, true), (526, 2, 48, false), (527, 0, 14, true), (528, 6, 38, true), (529, 7, 15, false), (530, 2, 42, false), (531, 6, 27, true), (532, 10, 28, false), (533, 5, 36, false), (534, 6, 23, true), (535, 6, 46, false), (536, 4, 17, false), (537, 8, 22, false), (538, 5, 13, true), (539, 2, 70, false), (540, 2, 0, true), (541, 8, 76, false), (542, 5, 34, true), (543, 4, 78, false), (544, 6, 17, false), (545, 6, 21, true), (546, 5, 22, true), (547, 6, 14, false), (548, 10, 17, false), (549, 5, 27, true), (550, 5, 14, true), (551, 9, 23, true), (552, 5, 23, true), (553, 5, 17, true), (554, 2, 39, true), (555, 7, 22, true), (556, 7, 82, true), (557, 10, 23, true), (558, 4, 27, true), (559, 2, 15, false), (560, 5, 44, true)]

theorem verified9 : moves9.all check = true := by decide

def moves10 : List Move := [(561, 2, 16, true), (562, 1, 17, true), (563, 2, 68, true), (564, 5, 38, false), (565, 2, 63, true), (566, 8, 15, true), (567, 1, 0, false), (568, 2, 61, false), (569, 2, 31, true), (570, 2, 3, true), (571, 5, 8, true), (572, 8, 8, false), (573, 2, 65, true), (574, 4, 8, true), (575, 5, 9, false), (576, 5, 0, false), (577, 5, 92, false), (578, 9, 4, false), (579, 5, 7, false), (580, 5, 19, false), (581, 2, 34, false), (582, 7, 6, false), (583, 7, 80, false), (584, 10, 3, true), (585, 6, 0, true), (586, 5, 42, false), (587, 10, 1, false), (588, 8, 6, false), (589, 2, 64, false), (590, 5, 94, true), (591, 6, 7, true), (592, 4, 31, true), (593, 6, 58, false), (594, 2, 12, false), (595, 7, 76, false), (596, 6, 34, true), (597, 2, 40, false), (598, 7, 97, false), (599, 6, 94, false), (600, 6, 3, false), (601, 12, 6, false), (602, 11, 10, false), (603, 5, 28, true), (604, 7, 24, true), (605, 5, 25, true), (606, 9, 22, false), (607, 10, 25, true), (608, 2, 45, true), (609, 5, 95, true), (610, 7, 98, true), (611, 5, 89, true), (612, 8, 0, true), (613, 10, 24, true), (614, 10, 4, false), (615, 10, 22, false), (616, 7, 39, false)]

theorem verified10 : moves10.all check = true := by decide

def moves11 : List Move := [(617, 7, 83, true), (618, 10, 2, true), (619, 7, 79, true), (620, 7, 34, false), (621, 2, 47, true), (622, 6, 11, true), (623, 2, 58, true), (624, 6, 12, true), (625, 11, 21, false), (626, 6, 20, false), (627, 7, 2, true), (628, 12, 16, false), (629, 7, 36, true), (630, 7, 0, false), (631, 11, 1, true), (632, 5, 64, true), (633, 5, 66, false), (634, 6, 66, true), (635, 1, 20, true), (636, 11, 0, true), (637, 12, 2, true), (638, 6, 64, false), (639, 6, 28, false), (640, 6, 25, false), (641, 8, 24, true), (642, 10, 27, true), (643, 6, 40, true), (644, 5, 20, true), (645, 5, 54, false), (646, 4, 73, false), (647, 2, 66, true), (648, 0, 7, false), (649, 1, 18, false), (650, 0, 11, false), (651, 3, 3, false), (652, 5, 29, true), (653, 3, 51, false), (654, 2, 7, false), (655, 6, 29, false), (656, 2, 51, false), (657, 4, 32, true), (658, 6, 52, true), (659, 3, 30, false), (660, 3, 29, false), (661, 2, 60, true), (662, 0, 13, true), (663, 6, 33, false), (664, 7, 29, true), (665, 2, 36, true), (666, 4, 0, true), (667, 5, 52, false), (668, 2, 30, false), (669, 5, 33, false), (670, 8, 29, false), (671, 2, 69, true), (672, 2, 29, true)]

theorem verified11 : moves11.all check = true := by decide

def moves12 : List Move := [(673, 2, 62, true), (674, 1, 19, true), (675, 2, 28, false), (676, 5, 18, false), (677, 4, 84, true), (678, 5, 12, true), (679, 10, 21, true), (680, 6, 77, false), (681, 8, 2, true), (682, 6, 96, true), (683, 6, 91, true), (684, 2, 24, false), (685, 2, 54, false), (686, 3, 44, false), (687, 9, 32, true), (688, 9, 5, true), (689, 3, 45, true), (690, 10, 32, true), (691, 10, 15, false), (692, 8, 73, true), (693, 6, 1, false), (694, 8, 18, true), (695, 6, 26, false), (696, 5, 48, true), (697, 2, 72, false), (698, 4, 77, false), (699, 10, 0, true), (700, 5, 93, true), (701, 6, 35, true), (702, 3, 28, true), (703, 6, 18, true), (704, 4, 18, true), (705, 3, 40, true), (706, 6, 48, true), (707, 4, 83, true), (708, 5, 3, true), (709, 11, 26, true), (710, 7, 77, false), (711, 5, 1, false), (712, 7, 18, false), (713, 5, 26, false), (714, 9, 2, false), (715, 10, 5, true), (716, 2, 57, false), (717, 5, 96, false), (718, 7, 99, true), (719, 5, 91, false), (720, 3, 24, false), (721, 2, 44, false), (722, 2, 56, false), (723, 9, 27, true), (724, 5, 40, false), (725, 5, 77, false), (726, 9, 0, true), (727, 5, 73, false), (728, 5, 35, false)]

theorem verified12 : moves12.all check = true := by decide

def allMoves : List Move := moves0 ++ moves1 ++ moves2 ++ moves3 ++ moves4 ++ moves5 ++ moves6 ++ moves7 ++ moves8 ++ moves9 ++ moves10 ++ moves11 ++ moves12

theorem completeOrbitIndices : allMoves.map Prod.fst = List.range' 1 728 := by decide

#print axioms legalAutos
#print axioms verified0
#print axioms verified12
#print axioms completeOrbitIndices

end Mathproofs.PetersenCyclicNineOrbits
