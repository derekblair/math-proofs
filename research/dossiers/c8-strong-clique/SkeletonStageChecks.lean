import Mathlib.Tactic.FinCases
import Lean
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise

namespace C8Skeleton

abbrev Graph := List Nat

def adj (g : Graph) (i j : Nat) : Bool := (g[i]!).testBit j

def add (g : Graph) (x y : Nat) : Graph :=
  (List.range g.length).map fun i =>
    if i == x then g[i]! ||| (2^y)
    else if i == y then g[i]! ||| (2^x)
    else g[i]!

def degree (g : Graph) (x : Nat) : Nat :=
  (List.range g.length).countP (adj g x)

def decode (n w : Nat) : List Nat :=
  (List.range n).map fun i => (w / (16^i)) % 16

def distinct : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && distinct as

def cycleWitness (g : Graph) (w : Nat) : Bool :=
  let P := decode 8 w
  distinct P && P.all (· < g.length) &&
    (List.range 8).all (fun i => adj g P[i]! P[(i+1)%8]!)

def isomorphic (g h : Graph) (p : Nat) : Bool :=
  let n := g.length
  let P := decode n p
  n == h.length && distinct P && P.all (· < n) &&
    (List.range (n/2)).all (fun i => P[2*i]! / 2 == P[2*i+1]! / 2) &&
    (List.range n).all (fun i =>
      (List.range n).all (fun j => adj g i j == adj h P[i]! P[j]!))

end C8Skeleton

namespace C8Skeleton

def admissible (g : Graph) : Prop :=
  (∀ v, v < g.length → degree g v ≤ 7) ∧
  (∀ w, cycleWitness g w = false)

def child (m p : Nat) (g : Graph) (c : Fin 4) : Graph :=
  add g (2*p + c.val/2) (2*m-2 + c.val%2)

inductive Covers (m : Nat) (bank : List Graph) : Nat → Graph → Prop
  | degree {p g} (v : Nat) (hv : v < g.length) (hd : 7 < degree g v) : Covers m bank p g
  | cycle {p g} (w : Nat) (hw : cycleWitness g w = true) : Covers m bank p g
  | iso {p g} (idx perm : Nat) (ht : p+1 = m) (hi : idx < bank.length)
      (hiso : isomorphic g bank[idx]! perm = true) : Covers m bank p g
  | split {p g} (ht : p+1 < m)
      (h : ∀ c : Fin 4, Covers m bank (p+1) (child m p g c)) : Covers m bank p g

inductive Extension (m : Nat) : Nat → Graph → Graph → Prop
  | done {p g} (ht : p+1 = m) (hg : admissible g) : Extension m p g g
  | push {p g result} (ht : p+1 < m) (hg : admissible g) (c : Fin 4)
      (h : Extension m (p+1) (child m p g c) result) : Extension m p g result

theorem Covers.complete {m bank p g result}
    (hc : Covers m bank p g) (he : Extension m p g result) :
    ∃ idx perm, idx < bank.length ∧ isomorphic result bank[idx]! perm = true := by
  induction he with
  | @done p g ht hg =>
    cases hc with
    | degree v hv hd => exact False.elim (Nat.not_lt_of_ge (hg.1 v hv) hd)
    | cycle w hw => simp [hg.2 w] at hw
    | iso idx perm _ hi hiso => exact ⟨idx, perm, hi, hiso⟩
    | split ht' _ => omega
  | @push p g result ht hg c he ih =>
    cases hc with
    | degree v hv hd => exact False.elim (Nat.not_lt_of_ge (hg.1 v hv) hd)
    | cycle w hw => simp [hg.2 w] at hw
    | iso _ _ ht' _ _ => omega
    | split _ h => exact ih (h c)

end C8Skeleton

namespace C8Skeleton

inductive Cert
  | deg (v : Nat)
  | cyc (w : Nat)
  | iso (idx perm : Nat)
  | fork (a b c d : Cert)

def Cert.check (m : Nat) (bank : List Graph) (p : Nat)
    (g : Graph) : Cert → Bool
  | .deg v => decide (v < g.length ∧ 7 < degree g v)
  | .cyc w => cycleWitness g w
  | .iso idx perm =>
      decide (p+1 = m ∧ idx < bank.length) && isomorphic g bank[idx]! perm
  | .fork a b c d =>
      (((decide (p+1 < m) &&
        a.check m bank (p+1) (child m p g 0)) &&
        b.check m bank (p+1) (child m p g 1)) &&
        c.check m bank (p+1) (child m p g 2)) &&
        d.check m bank (p+1) (child m p g 3)

theorem Cert.sound {m bank p g} (c : Cert) (h : c.check m bank p g = true) :
    Covers m bank p g := by
  induction c generalizing p g with
  | deg v =>
    have hh : v < g.length ∧ 7 < degree g v := of_decide_eq_true h
    exact .degree v hh.1 hh.2
  | cyc w => exact .cycle w h
  | iso idx perm =>
    simp only [Cert.check, Bool.and_eq_true] at h
    have hh : p+1=m ∧ idx < bank.length := of_decide_eq_true h.1
    exact .iso idx perm hh.1 hh.2 h.2
  | fork a b c d ha hb hc hd =>
    simp only [Cert.check, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨ht,h0⟩,h1⟩,h2⟩,h3⟩
    refine .split (of_decide_eq_true ht) ?_
    intro i
    fin_cases i
    · exact ha h0
    · exact hb h1
    · exact hc h2
    · exact hd h3

end C8Skeleton

namespace C8Skeleton

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def bank1 : List Graph := [[2, 1]]

def startFrom (g : Graph) : Graph :=
  add (g ++ [0, 0]) g.length (g.length + 1)

def bank2 : List Graph := [[6, 1, 9, 4]]

def bank3 : List Graph := [[22, 1, 25, 4, 37, 16], [22, 1, 41, 4, 33, 20], [22, 1, 9, 36, 33, 24], [6, 17, 9, 36, 34, 24]]

def bank4 : List Graph := [[86, 1, 89, 4, 101, 16, 149, 64], [86, 1, 89, 4, 165, 16, 133, 80], [86, 1, 89, 4, 37, 144, 133, 96], [86, 1, 153, 4, 37, 80, 161, 68], [86, 1, 25, 68, 37, 80, 169, 64], [86, 1, 25, 68, 37, 144, 137, 96], [86, 1, 25, 132, 37, 144, 129, 104], [22, 65, 25, 68, 37, 80, 170, 64], [22, 65, 25, 68, 37, 144, 138, 96], [86, 1, 169, 4, 161, 20, 129, 84], [86, 1, 41, 68, 161, 20, 137, 80], [86, 1, 41, 68, 33, 148, 137, 96], [86, 1, 41, 132, 33, 84, 161, 72], [86, 1, 41, 132, 33, 148, 129, 104], [22, 65, 41, 68, 161, 20, 138, 80]]

def bank5 : List Graph := [[342, 1, 345, 4, 357, 16, 405, 64, 597, 256], [342, 1, 345, 4, 357, 16, 661, 64, 533, 320], [342, 1, 345, 4, 357, 16, 149, 576, 533, 384], [342, 1, 345, 4, 613, 16, 661, 64, 517, 336], [342, 1, 345, 4, 613, 16, 149, 320, 645, 272], [342, 1, 345, 4, 613, 16, 149, 576, 517, 400], [342, 1, 345, 4, 101, 272, 149, 320, 677, 256], [342, 1, 601, 4, 101, 272, 149, 320, 673, 260], [342, 1, 89, 260, 101, 272, 149, 320, 681, 256], [342, 1, 89, 516, 101, 528, 149, 576, 513, 424], [86, 257, 89, 260, 101, 272, 149, 320, 682, 256], [342, 1, 345, 4, 677, 16, 645, 80, 517, 336], [342, 1, 345, 4, 677, 16, 133, 592, 517, 400], [342, 1, 345, 4, 165, 272, 645, 80, 549, 320], [342, 1, 601, 4, 421, 16, 389, 80, 593, 260], [342, 1, 601, 4, 421, 16, 645, 80, 529, 324], [342, 1, 601, 4, 421, 16, 133, 592, 529, 388], [342, 1, 169, 516, 161, 276, 129, 340, 673, 264], [86, 257, 553, 68, 673, 20, 649, 80, 514, 340]]

def bank6 : List Graph := [[1366, 1, 1369, 4, 1381, 16, 1429, 64, 1621, 256, 2389, 1024], [1366, 1, 1369, 4, 1381, 16, 1429, 64, 2645, 256, 2133, 1280], [1366, 1, 1369, 4, 1381, 16, 2453, 64, 2645, 256, 2069, 1344]]

def bank7 : List Graph := [[5462, 1, 5465, 4, 5477, 16, 5525, 64, 5717, 256, 6485, 1024, 9557, 4096]]

def cert_2_0 : Cert := (Cert.fork (Cert.iso 0 12816) (Cert.iso 0 8976) (Cert.iso 0 12801) (Cert.iso 0 8961))
theorem covered_2_0 : Covers 2 bank2 0 (startFrom bank1[0]!) :=
  Cert.sound cert_2_0 (by decide)

def cert_3_0 : Cert := (Cert.fork (Cert.fork (Cert.iso 0 5517840) (Cert.iso 1 5517840) (Cert.iso 1 3298320) (Cert.iso 2 5517840)) (Cert.fork (Cert.iso 1 4534800) (Cert.iso 0 4534800) (Cert.iso 2 4534800) (Cert.iso 1 2315280)) (Cert.fork (Cert.iso 1 3280980) (Cert.iso 2 4526130) (Cert.iso 2 1066275) (Cert.iso 3 5517840)) (Cert.fork (Cert.iso 2 5509170) (Cert.iso 1 2297940) (Cert.iso 3 4534800) (Cert.iso 2 83235)))
theorem covered_3_0 : Covers 3 bank3 0 (startFrom bank2[0]!) :=
  Cert.sound cert_3_0 (by decide)

def cert_4_0 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 1985229328) (Cert.iso 1 1985229328) (Cert.iso 1 1417032208) (Cert.iso 2 1985229328)) (Cert.fork (Cert.iso 1 1983009808) (Cert.iso 1 1731334228) (Cert.iso 3 1985229328) (Cert.iso 3 1733562418)) (Cert.fork (Cert.iso 1 1412593168) (Cert.iso 3 1983009808) (Cert.iso 4 1985229328) (Cert.iso 5 1985229328)) (Cert.fork (Cert.iso 2 1983009808) (Cert.iso 3 1729123378) (Cert.iso 5 1983009808) (Cert.iso 6 1985229328))) (Cert.fork (Cert.fork (Cert.iso 1 1982992468) (Cert.iso 1 1731351568) (Cert.iso 3 1985220658) (Cert.iso 3 1733571088)) (Cert.fork (Cert.iso 1 1733571088) (Cert.iso 0 1733571088) (Cert.iso 2 1733571088) (Cert.iso 1 1165373968)) (Cert.fork (Cert.iso 3 1980781618) (Cert.iso 2 1731351568) (Cert.iso 6 1733571088) (Cert.iso 5 1731351568)) (Cert.fork (Cert.iso 3 1731351568) (Cert.iso 1 1160934928) (Cert.iso 5 1733571088) (Cert.iso 4 1733571088))) (Cert.fork (Cert.fork (Cert.iso 1 1412567158) (Cert.iso 3 1982992468) (Cert.iso 4 1985220658) (Cert.iso 5 1985220658)) (Cert.fork (Cert.iso 3 1980772948) (Cert.iso 2 1731334228) (Cert.iso 6 1733562418) (Cert.iso 5 1731334228)) (Cert.fork (Cert.iso 4 1980781618) (Cert.iso 6 1729123378) (Cert.iso 7 1985229328) (Cert.iso 8 1985229328)) (Cert.fork (Cert.iso 5 1980781618) (Cert.iso 5 1729114708) (Cert.iso 8 1983009808) (Cert.iso 8 1731334228))) (Cert.fork (Cert.fork (Cert.iso 2 1982992468) (Cert.iso 3 1729114708) (Cert.iso 5 1982992468) (Cert.iso 6 1985220658)) (Cert.fork (Cert.iso 3 1731334228) (Cert.iso 1 1160908918) (Cert.iso 5 1733562418) (Cert.iso 4 1733562418)) (Cert.fork (Cert.iso 5 1980772948) (Cert.iso 5 1729123378) (Cert.iso 8 1982992468) (Cert.iso 8 1731351568)) (Cert.fork (Cert.iso 6 1980781618) (Cert.iso 4 1729123378) (Cert.iso 8 1733571088) (Cert.iso 7 1733571088))))
theorem covered_4_0 : Covers 4 bank4 0 (startFrom bank3[0]!) :=
  Cert.sound cert_4_0 (by decide)

def cert_4_1 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 846615568) (Cert.iso 3 1417032208) (Cert.iso 1 845615188) (Cert.iso 3 1416040498)) (Cert.fork (Cert.iso 4 1412593168) (Cert.iso 9 1985229328) (Cert.iso 9 1417032208) (Cert.iso 4 1159925878)) (Cert.fork (Cert.iso 3 844396048) (Cert.iso 10 1985229328) (Cert.iso 9 846615568) (Cert.iso 11 1985229328)) (Cert.fork (Cert.iso 5 1412593168) (Cert.iso 11 1412593168) (Cert.iso 12 1985229328) (Cert.iso 13 1985229328))) (Cert.fork (Cert.fork (Cert.iso 9 1733571088) (Cert.iso 4 1160934928) (Cert.iso 4 1411584118) (Cert.iso 9 1165373968)) (Cert.fork (Cert.iso 3 1165373968) (Cert.iso 1 594957328) (Cert.iso 3 1164382258) (Cert.iso 1 593956948)) (Cert.fork (Cert.iso 11 1160934928) (Cert.iso 5 1160934928) (Cert.iso 13 1733571088) (Cert.iso 12 1733571088)) (Cert.fork (Cert.iso 10 1733571088) (Cert.iso 3 592737808) (Cert.iso 11 1733571088) (Cert.iso 9 594957328))) (Cert.fork (Cert.fork (Cert.iso 9 845615188) (Cert.iso 11 1984237618) (Cert.iso 3 843386998) (Cert.iso 10 1984237618)) (Cert.fork (Cert.iso 13 1732579378) (Cert.iso 12 1732579378) (Cert.iso 11 1159925878) (Cert.iso 5 1159925878)) (Cert.fork (Cert.iso 13 271738693) (Cert.iso 14 1985229328) (Cert.iso 13 270746983) (Cert.iso 14 1984237618)) (Cert.cyc 1980777763)) (Cert.fork (Cert.fork (Cert.iso 12 1984237618) (Cert.iso 13 1984237618) (Cert.iso 5 1411584118) (Cert.iso 11 1411584118)) (Cert.fork (Cert.iso 11 1732579378) (Cert.iso 9 593956948) (Cert.iso 10 1732579378) (Cert.iso 3 591728758)) (Cert.cyc 1729119523) (Cert.fork (Cert.iso 14 1733571088) (Cert.iso 13 20080453) (Cert.iso 14 1732579378) (Cert.iso 13 19088743))))
theorem covered_4_1 : Covers 4 bank4 0 (startFrom bank3[1]!) :=
  Cert.sound cert_4_1 (by decide)

def cert_4_2 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.iso 2 846615568) (Cert.iso 5 846615568) (Cert.iso 3 275207218) (Cert.iso 6 1417032208)) (Cert.fork (Cert.iso 5 844396048) (Cert.iso 12 1417032208) (Cert.iso 11 844396048) (Cert.iso 13 1417032208)) (Cert.fork (Cert.iso 3 273966898) (Cert.iso 11 846615568) (Cert.iso 4 272966518) (Cert.iso 13 846615568)) (Cert.fork (Cert.iso 6 1412593168) (Cert.iso 13 1412593168) (Cert.iso 13 844396048) (Cert.iso 7 1159922038))) (Cert.fork (Cert.fork (Cert.iso 12 1165373968) (Cert.iso 5 592737808) (Cert.iso 13 1165373968) (Cert.iso 11 592737808)) (Cert.fork (Cert.iso 5 594957328) (Cert.iso 2 594957328) (Cert.iso 6 1165373968) (Cert.iso 3 23548978)) (Cert.fork (Cert.iso 13 1160934928) (Cert.iso 6 1160934928) (Cert.iso 7 1411580278) (Cert.iso 13 592737808)) (Cert.fork (Cert.iso 11 594957328) (Cert.iso 3 22308658) (Cert.iso 13 594957328) (Cert.iso 4 21308278))) (Cert.fork (Cert.fork (Cert.iso 12 276181573) (Cert.cyc 1980769108) (Cert.iso 11 275198533) (Cert.iso 14 845615188)) (Cert.cyc 1980777778) (Cert.fork (Cert.iso 11 271738693) (Cert.cyc 1980769108) (Cert.iso 6 272966503) (Cert.iso 14 1411580278)) (Cert.fork (Cert.iso 14 839935828) (Cert.cyc 1980769108) (Cert.iso 14 1409360758) (Cert.iso 8 1159922038))) (Cert.fork (Cert.cyc 1729119538) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 12 24523333) (Cert.iso 14 593956948) (Cert.iso 11 23540293)) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 14 588277588) (Cert.iso 8 1411580278) (Cert.iso 14 1157702518)) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 11 20080453) (Cert.iso 14 1159922038) (Cert.iso 6 21308263))))
theorem covered_4_2 : Covers 4 bank4 0 (startFrom bank3[2]!) :=
  Cert.sound cert_4_2 (by decide)

def cert_4_3 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.iso 5 276190258) (Cert.iso 8 846615568) (Cert.iso 5 275198548) (Cert.iso 8 845615188)) (Cert.cyc 1979794738) (Cert.fork (Cert.iso 10 276186418) (Cert.iso 14 276186418) (Cert.iso 5 272966518) (Cert.cyc 1982988613)) (Cert.fork (Cert.iso 14 271738708) (Cert.iso 14 22291318) (Cert.cyc 1731330373) (Cert.iso 8 591724918))) (Cert.fork (Cert.cyc 1728136498) (Cert.fork (Cert.iso 8 24532018) (Cert.iso 5 24532018) (Cert.iso 8 23540308) (Cert.iso 5 23540308)) (Cert.fork (Cert.iso 14 273949558) (Cert.iso 14 20080468) (Cert.iso 8 843383158) (Cert.cyc 1982988613)) (Cert.fork (Cert.iso 14 24528178) (Cert.iso 10 24528178) (Cert.cyc 1731330373) (Cert.iso 5 21308278))) (Cert.fork (Cert.fork (Cert.iso 5 273970723) (Cert.cyc 1980769108) (Cert.iso 10 272987683) (Cert.iso 14 275198533)) (Cert.fork (Cert.iso 8 844396033) (Cert.cyc 1980769108) (Cert.iso 14 272987683) (Cert.iso 14 19092583)) (Cert.fork (Cert.iso 5 271738693) (Cert.cyc 1980769108) (Cert.iso 5 270746983) (Cert.cyc 1982988613)) (Cert.fork (Cert.iso 8 839935813) (Cert.cyc 1980769108) (Cert.cyc 1731330373) (Cert.iso 8 587285863))) (Cert.fork (Cert.fork (Cert.cyc 1729110868) (Cert.iso 8 592737793) (Cert.iso 14 270750823) (Cert.iso 14 21329443)) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 5 22312483) (Cert.iso 14 23540293) (Cert.iso 10 21329443)) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 8 20080453) (Cert.iso 8 838944103) (Cert.cyc 1982988613)) (Cert.fork (Cert.cyc 1729110868) (Cert.iso 5 20080453) (Cert.cyc 1731330373) (Cert.iso 5 19088743))))
theorem covered_4_3 : Covers 4 bank4 0 (startFrom bank3[3]!) :=
  Cert.sound cert_4_3 (by decide)

def cert_5_0 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 654820258320) (Cert.iso 1 654820258320) (Cert.iso 1 509361795600) (Cert.iso 2 654820258320)) (Cert.fork (Cert.iso 1 654252061200) (Cert.iso 3 654820258320) (Cert.iso 4 654820258320) (Cert.iso 5 654820258320)) (Cert.fork (Cert.iso 1 508225401360) (Cert.iso 4 654252061200) (Cert.iso 6 654820258320) (Cert.cyc 2555650151)) (Cert.fork (Cert.iso 2 654252061200) (Cert.iso 5 654252061200) (Cert.cyc 2303991911) (Cert.cyc 2504163431))) (Cert.fork (Cert.fork (Cert.iso 1 654247622160) (Cert.iso 3 654818038800) (Cert.iso 4 654818038800) (Cert.iso 5 654818038800)) (Cert.fork (Cert.iso 3 653681644560) (Cert.iso 1 589823086710) (Cert.iso 5 590393512020) (Cert.iso 4 590393512020)) (Cert.fork (Cert.iso 4 653681644560) (Cert.iso 5 589257117780) (Cert.iso 7 654820258320) (Cert.cyc 2555650151)) (Cert.fork (Cert.iso 5 653681644560) (Cert.iso 4 589257117780) (Cert.cyc 2303991911) (Cert.iso 7 590395740210))) (Cert.fork (Cert.fork (Cert.iso 1 508218742800) (Cert.iso 4 654247622160) (Cert.iso 6 654818038800) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 4 653679425040) (Cert.iso 5 589250459220) (Cert.iso 7 654818038800) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 6 653681644560) (Cert.iso 7 653681644560) (Cert.iso 8 654820258320) (Cert.cyc 2555650151)) (Cert.cyc 2553438277)) (Cert.fork (Cert.fork (Cert.iso 2 654247622160) (Cert.iso 5 654247622160) (Cert.cyc 2301771879) (Cert.cyc 2468642919)) (Cert.fork (Cert.iso 5 653679425040) (Cert.iso 4 589250459220) (Cert.cyc 2301771879) (Cert.iso 7 590391301170)) (Cert.cyc 2301780037) (Cert.fork (Cert.cyc 2152043302) (Cert.iso 7 588686709810) (Cert.cyc 2303991911) (Cert.iso 9 654820258320)))) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 654247596150) (Cert.iso 3 654818021460) (Cert.iso 4 654818021460) (Cert.iso 5 654818021460)) (Cert.fork (Cert.iso 3 653681627220) (Cert.iso 1 589823112720) (Cert.iso 5 590393529360) (Cert.iso 4 590393529360)) (Cert.fork (Cert.iso 4 653681627220) (Cert.iso 5 589257135120) (Cert.iso 7 654820249650) (Cert.cyc 2555650151)) (Cert.fork (Cert.iso 5 653681627220) (Cert.iso 4 589257135120) (Cert.cyc 2303991911) (Cert.iso 7 590395748880))) (Cert.fork (Cert.fork (Cert.iso 3 653674968660) (Cert.iso 1 589827551760) (Cert.iso 5 590395748880) (Cert.iso 4 590395748880)) (Cert.fork (Cert.iso 1 590395748880) (Cert.iso 0 590395748880) (Cert.iso 2 590395748880) (Cert.iso 1 444937286160)) (Cert.fork (Cert.iso 5 589827551760) (Cert.iso 2 589827551760) (Cert.cyc 2235732071) (Cert.cyc 2555650151)) (Cert.fork (Cert.iso 4 589827551760) (Cert.iso 1 443800891920) (Cert.cyc 2303991911) (Cert.iso 6 590395748880))) (Cert.fork (Cert.fork (Cert.iso 4 653674968660) (Cert.iso 5 589254915600) (Cert.iso 7 654815810610) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 5 589823112720) (Cert.iso 2 589823112720) (Cert.cyc 2200211559) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 7 653111219250) (Cert.cyc 2420474662) (Cert.iso 9 590395748880) (Cert.cyc 2555650151)) (Cert.cyc 2553438277)) (Cert.fork (Cert.fork (Cert.iso 5 653674968660) (Cert.iso 4 589254915600) (Cert.cyc 2301771879) (Cert.iso 7 590393529360)) (Cert.fork (Cert.iso 4 589823112720) (Cert.iso 1 443794233360) (Cert.cyc 2301771879) (Cert.iso 6 590393529360)) (Cert.cyc 2301780037) (Cert.fork (Cert.iso 7 589257135120) (Cert.iso 6 589257135120) (Cert.cyc 2303991911) (Cert.iso 8 590395748880)))) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 508218708120) (Cert.iso 4 654247596150) (Cert.iso 6 654818021460) (Cert.cyc 2551202407)) (Cert.fork (Cert.iso 4 653679399030) (Cert.iso 5 589250450550) (Cert.iso 7 654818021460) (Cert.cyc 2485653607)) (Cert.fork (Cert.iso 6 653681627220) (Cert.iso 7 653681627220) (Cert.iso 8 654820249650) (Cert.cyc 2555650151)) (Cert.cyc 2551210565)) (Cert.fork (Cert.fork (Cert.iso 4 653674959990) (Cert.iso 5 589254889590) (Cert.iso 7 654815801940) (Cert.cyc 2454196327)) (Cert.fork (Cert.iso 5 589823086710) (Cert.iso 2 589823086710) (Cert.cyc 2164560487) (Cert.cyc 2551202407)) (Cert.fork (Cert.iso 7 653111210580) (Cert.cyc 2454028550) (Cert.iso 9 590395740210) (Cert.cyc 2555650151)) (Cert.cyc 2551210565)) (Cert.fork (Cert.fork (Cert.iso 6 653674968660) (Cert.iso 7 653674968660) (Cert.iso 8 654815810610) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 7 653106771540) (Cert.cyc 2485354758) (Cert.iso 9 590391301170) (Cert.cyc 2553430119)) (Cert.fork (Cert.iso 8 653111219250) (Cert.iso 9 588686709810) (Cert.iso 10 654820258320) (Cert.cyc 2555650151)) (Cert.cyc 2553438277)) (Cert.cyc 2551211043)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 2 654247596150) (Cert.iso 5 654247596150) (Cert.cyc 2299544167) (Cert.cyc 2432991847)) (Cert.fork (Cert.iso 5 653679399030) (Cert.iso 4 589250450550) (Cert.cyc 2185826407) (Cert.iso 7 590391292500)) (Cert.cyc 2299552325) (Cert.fork (Cert.cyc 2185597190) (Cert.iso 7 588686701140) (Cert.cyc 2303991911) (Cert.iso 9 654820249650))) (Cert.fork (Cert.fork (Cert.iso 5 653674959990) (Cert.iso 4 589254889590) (Cert.cyc 2217283687) (Cert.iso 7 590393512020)) (Cert.fork (Cert.iso 4 589823086710) (Cert.iso 1 443794198680) (Cert.cyc 2299544167) (Cert.iso 6 590393512020)) (Cert.cyc 2299552325) (Cert.fork (Cert.iso 7 589257117780) (Cert.iso 6 589257117780) (Cert.cyc 2303991911) (Cert.iso 8 590395740210))) (Cert.cyc 2299552803) (Cert.fork (Cert.fork (Cert.cyc 2216923398) (Cert.iso 7 588682262100) (Cert.cyc 2301771879) (Cert.iso 9 654815810610)) (Cert.fork (Cert.iso 7 589250459220) (Cert.iso 6 589250459220) (Cert.cyc 2301771879) (Cert.iso 8 590391301170)) (Cert.cyc 2301780037) (Cert.fork (Cert.iso 9 653111219250) (Cert.iso 8 588686709810) (Cert.cyc 2303991911) (Cert.iso 10 590395748880)))))
theorem covered_5_0 : Covers 5 bank5 0 (startFrom bank4[0]!) :=
  Cert.sound cert_5_0 (by decide)

def cert_5_1 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 363335135760) (Cert.iso 4 509361795600) (Cert.iso 3 509361795600) (Cert.iso 5 509361795600)) (Cert.fork (Cert.iso 6 508225401360) (Cert.iso 11 654820258320) (Cert.iso 11 509361795600) (Cert.iso 12 654820258320)) (Cert.fork (Cert.iso 4 362766938640) (Cert.iso 13 654820258320) (Cert.iso 11 363335135760) (Cert.cyc 2555650151)) (Cert.cyc 2552260421)) (Cert.fork (Cert.fork (Cert.iso 14 654820258320) (Cert.iso 15 654820258320) (Cert.iso 15 509359576080) (Cert.iso 16 654820258320)) (Cert.fork (Cert.iso 15 590395740210) (Cert.iso 14 590395740210) (Cert.iso 16 590395740210) (Cert.iso 15 444935049300)) (Cert.cyc 2300602181) (Cert.cyc 2550294341)) (Cert.fork (Cert.fork (Cert.iso 14 363330696720) (Cert.cyc 2553414774) (Cert.iso 15 363076810290) (Cert.cyc 2553438279)) (Cert.cyc 2553415284) (Cert.cyc 2199938885) (Cert.cyc 2553438277)) (Cert.cyc 2550559779)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 14 654820249650) (Cert.iso 15 654820249650) (Cert.iso 15 509359558740) (Cert.iso 16 654820249650)) (Cert.fork (Cert.iso 15 590395748880) (Cert.iso 14 590395748880) (Cert.iso 16 590395748880) (Cert.iso 15 444935066640)) (Cert.cyc 2298636101) (Cert.cyc 2552260421)) (Cert.fork (Cert.fork (Cert.iso 11 590395748880) (Cert.iso 6 443800891920) (Cert.iso 12 590395748880) (Cert.iso 11 444937286160)) (Cert.fork (Cert.iso 4 444937286160) (Cert.iso 1 298910626320) (Cert.iso 5 444937286160) (Cert.iso 3 444937286160)) (Cert.cyc 2300602181) (Cert.fork (Cert.iso 13 590395748880) (Cert.iso 4 298342429200) (Cert.cyc 2303991911) (Cert.iso 11 298910626320))) (Cert.cyc 2298901539) (Cert.fork (Cert.cyc 2301757044) (Cert.fork (Cert.cyc 2301756534) (Cert.iso 14 298906187280) (Cert.cyc 2301780039) (Cert.iso 15 298652300850)) (Cert.cyc 2301780037) (Cert.cyc 2468374341))) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 14 363330670710) (Cert.cyc 2551194742) (Cert.iso 15 363076792950) (Cert.cyc 2551210567)) (Cert.cyc 2551195252) (Cert.cyc 2164418373) (Cert.cyc 2551210565)) (Cert.cyc 2551211842) (Cert.cyc 2164683811) (Cert.fork (Cert.cyc 2301757044) (Cert.cyc 2551195252) (Cert.cyc 2301780037) (Cert.cyc 2551210565))) (Cert.fork (Cert.cyc 2299553602) (Cert.fork (Cert.cyc 2299537012) (Cert.fork (Cert.cyc 2299536502) (Cert.iso 14 298906161270) (Cert.cyc 2299552327) (Cert.iso 15 298652283510)) (Cert.cyc 2299552325) (Cert.cyc 2432853829)) (Cert.fork (Cert.cyc 2299537012) (Cert.cyc 2553415284) (Cert.cyc 2299552325) (Cert.cyc 2553438277)) (Cert.cyc 2433119267)))
theorem covered_5_1 : Covers 5 bank5 0 (startFrom bank4[1]!) :=
  Cert.sound cert_5_1 (by decide)

def cert_5_2 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 2 363335135760) (Cert.cyc 2552251766) (Cert.iso 5 363335135760) (Cert.cyc 2552628311)) (Cert.cyc 2552260436) (Cert.fork (Cert.iso 5 362766938640) (Cert.cyc 2552251766) (Cert.iso 12 363335135760) (Cert.cyc 2552628311)) (Cert.cyc 2552497781)) (Cert.cyc 2550560066) (Cert.cyc 2154255395) (Cert.fork (Cert.cyc 2301781844) (Cert.cyc 2468374356) (Cert.cyc 2301780037) (Cert.cyc 2468611701))) (Cert.fork (Cert.cyc 2298901826) (Cert.fork (Cert.cyc 2300602196) (Cert.fork (Cert.cyc 2300593526) (Cert.iso 2 298910626320) (Cert.cyc 2300970071) (Cert.iso 5 298910626320)) (Cert.cyc 2300839541) (Cert.fork (Cert.cyc 2300593526) (Cert.iso 5 298342429200) (Cert.cyc 2300970071) (Cert.iso 12 298910626320))) (Cert.fork (Cert.cyc 2199938900) (Cert.cyc 2553440084) (Cert.cyc 2200176245) (Cert.cyc 2553438277)) (Cert.cyc 2422690851)) (Cert.fork (Cert.cyc 2164684098) (Cert.fork (Cert.cyc 2300602196) (Cert.cyc 2551211860) (Cert.cyc 2300839541) (Cert.cyc 2551210565)) (Cert.fork (Cert.cyc 2199938900) (Cert.cyc 2551211860) (Cert.cyc 2200176245) (Cert.cyc 2553438277)) (Cert.fork (Cert.cyc 2164418388) (Cert.cyc 2551211860) (Cert.cyc 2301780037) (Cert.cyc 2551210565))) (Cert.fork (Cert.fork (Cert.cyc 2299553620) (Cert.cyc 2552260436) (Cert.cyc 2299552325) (Cert.cyc 2552497781)) (Cert.cyc 2433119554) (Cert.fork (Cert.cyc 2299553620) (Cert.cyc 2432853844) (Cert.cyc 2299552325) (Cert.cyc 2553438277)) (Cert.fork (Cert.cyc 2299553620) (Cert.cyc 2468374356) (Cert.cyc 2301780037) (Cert.cyc 2468611701))))
theorem covered_5_2 : Covers 5 bank5 0 (startFrom bank4[2]!) :=
  Cert.sound cert_5_2 (by decide)

def cert_5_3 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 4 217306256400) (Cert.iso 7 509361795600) (Cert.iso 5 217054580820) (Cert.cyc 2554683431)) (Cert.cyc 2550298196) (Cert.fork (Cert.iso 15 216738059280) (Cert.cyc 2555642486) (Cert.iso 16 363083468850) (Cert.cyc 2555773991)) (Cert.cyc 2552717381)) (Cert.cyc 2550421106) (Cert.cyc 2152032035) (Cert.cyc 2550551587)) (Cert.fork (Cert.cyc 2298762866) (Cert.fork (Cert.cyc 2298639956) (Cert.fork (Cert.iso 7 444937286160) (Cert.iso 4 152881746960) (Cert.cyc 2303025191) (Cert.iso 5 152630071380)) (Cert.cyc 2301059141) (Cert.fork (Cert.cyc 2303984246) (Cert.iso 15 152313549840) (Cert.cyc 2304115751) (Cert.iso 16 298658959410))) (Cert.cyc 2298893347) (Cert.cyc 2420467491)) (Cert.fork (Cert.cyc 2164545138) (Cert.cyc 2551211330) (Cert.cyc 2164675619) (Cert.cyc 2551211811)) (Cert.fork (Cert.cyc 2299553090) (Cert.cyc 2432980594) (Cert.cyc 2299553571) (Cert.cyc 2433111075)))
theorem covered_5_3 : Covers 5 bank5 0 (startFrom bank4[3]!) :=
  Cert.sound cert_5_3 (by decide)

def cert_5_4 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 6 217306256400) (Cert.iso 8 509361795600) (Cert.iso 7 217306256400) (Cert.cyc 2554340199)) (Cert.cyc 2550281812) (Cert.fork (Cert.iso 15 70137771570) (Cert.cyc 2555642422) (Cert.cyc 2235573095) (Cert.cyc 2555650151)) (Cert.cyc 2552455237)) (Cert.cyc 2550421042) (Cert.fork (Cert.fork (Cert.iso 15 70136531250) (Cert.cyc 2553414742) (Cert.cyc 2199930215) (Cert.cyc 2553430119)) (Cert.cyc 2553415252) (Cert.fork (Cert.iso 12 215025805140) (Cert.cyc 2555642422) (Cert.cyc 2235573095) (Cert.cyc 2555650151)) (Cert.cyc 2553676357)) (Cert.cyc 2550551587)) (Cert.fork (Cert.cyc 2298762802) (Cert.fork (Cert.cyc 2298623572) (Cert.fork (Cert.iso 8 444937286160) (Cert.iso 6 152881746960) (Cert.cyc 2302681959) (Cert.iso 7 152881746960)) (Cert.cyc 2300796997) (Cert.fork (Cert.cyc 2303984182) (Cert.iso 15 5713262130) (Cert.cyc 2303991911) (Cert.cyc 2504008551))) (Cert.cyc 2298893347) (Cert.fork (Cert.cyc 2301757012) (Cert.fork (Cert.cyc 2301756502) (Cert.iso 15 5712021810) (Cert.cyc 2301771879) (Cert.cyc 2468365671)) (Cert.cyc 2302018117) (Cert.fork (Cert.cyc 2303984182) (Cert.iso 12 150601295700) (Cert.cyc 2303991911) (Cert.cyc 2504008551)))) (Cert.fork (Cert.cyc 2164545074) (Cert.cyc 2551211330) (Cert.cyc 2164675619) (Cert.cyc 2551203171)) (Cert.fork (Cert.cyc 2299553090) (Cert.cyc 2432980530) (Cert.cyc 2299544931) (Cert.cyc 2433111075)))
theorem covered_5_4 : Covers 5 bank5 0 (startFrom bank4[4]!) :=
  Cert.sound cert_5_4 (by decide)

def cert_5_5 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2152035890) (Cert.cyc 2550560066) (Cert.cyc 2154255395) (Cert.cyc 2550421347)) (Cert.fork (Cert.cyc 2298901826) (Cert.cyc 2420471346) (Cert.cyc 2298763107) (Cert.cyc 2422690851)) (Cert.fork (Cert.cyc 2164684098) (Cert.fork (Cert.cyc 2300602196) (Cert.cyc 2551210788) (Cert.cyc 2300796997) (Cert.fork (Cert.cyc 2303984182) (Cert.cyc 2551202358) (Cert.cyc 2164533591) (Cert.cyc 2453013591))) (Cert.cyc 2164545379) (Cert.fork (Cert.fork (Cert.cyc 2164409718) (Cert.cyc 2468643078) (Cert.cyc 2301756503) (Cert.cyc 2551194711)) (Cert.cyc 2551210788) (Cert.cyc 2302018117) (Cert.cyc 2468611701))) (Cert.fork (Cert.fork (Cert.cyc 2299552548) (Cert.cyc 2552260436) (Cert.fork (Cert.cyc 2299544118) (Cert.cyc 2555642422) (Cert.cyc 2184578135) (Cert.cyc 2432968791)) (Cert.cyc 2552455237)) (Cert.cyc 2433119554) (Cert.fork (Cert.cyc 2299552548) (Cert.fork (Cert.cyc 2200211718) (Cert.cyc 2432845174) (Cert.cyc 2299536471) (Cert.cyc 2553414743)) (Cert.cyc 2200176245) (Cert.cyc 2553676357)) (Cert.cyc 2432980835)))
theorem covered_5_5 : Covers 5 bank5 0 (startFrom bank4[5]!) :=
  Cert.sound cert_5_5 (by decide)

def cert_5_6 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.cyc 2220306950) (Cert.cyc 2554340214) (Cert.iso 7 71025710130) (Cert.iso 9 509361795600)) (Cert.cyc 2552460804) (Cert.cyc 2184667205) (Cert.cyc 2550408053)) (Cert.cyc 2550421298) (Cert.cyc 2154255395) (Cert.cyc 2550285683)) (Cert.fork (Cert.cyc 2298763058) (Cert.fork (Cert.cyc 2300802564) (Cert.fork (Cert.cyc 2302681974) (Cert.cyc 2488742406) (Cert.iso 9 444937286160) (Cert.iso 7 6601200690)) (Cert.cyc 2298749813) (Cert.cyc 2453102661)) (Cert.cyc 2298627443) (Cert.cyc 2422690851)) (Cert.fork (Cert.cyc 2164545330) (Cert.cyc 2551211826) (Cert.cyc 2164409715) (Cert.cyc 2551203187)) (Cert.fork (Cert.cyc 2299553586) (Cert.cyc 2432980786) (Cert.cyc 2299544947) (Cert.cyc 2432845171)))
theorem covered_5_6 : Covers 5 bank5 0 (startFrom bank4[6]!) :=
  Cert.sound cert_5_6 (by decide)

def cert_5_7 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 8 71277368370) (Cert.iso 10 509361795600) (Cert.iso 9 71025710130) (Cert.cyc 2554462567)) (Cert.cyc 2552455428) (Cert.cyc 2184581189) (Cert.cyc 2552496485)) (Cert.cyc 2550421042) (Cert.cyc 2148946979) (Cert.cyc 2550285667)) (Cert.fork (Cert.cyc 2298762802) (Cert.fork (Cert.cyc 2300797188) (Cert.fork (Cert.iso 10 444937286160) (Cert.iso 8 6852858930) (Cert.cyc 2302804327) (Cert.iso 9 6601200690)) (Cert.cyc 2300838245) (Cert.cyc 2453016645)) (Cert.cyc 2298627427) (Cert.cyc 2417382435)) (Cert.fork (Cert.cyc 2164545074) (Cert.cyc 2551600130) (Cert.cyc 2170896419) (Cert.cyc 2551600163)) (Cert.fork (Cert.cyc 2299941890) (Cert.cyc 2432980530) (Cert.cyc 2299941923) (Cert.cyc 2439331875)))
theorem covered_5_7 : Covers 5 bank5 0 (startFrom bank4[7]!) :=
  Cert.sound cert_5_7 (by decide)

def cert_5_8 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2152035890) (Cert.fork (Cert.cyc 2300797188) (Cert.cyc 2550227748) (Cert.cyc 2148938309) (Cert.cyc 2453016645)) (Cert.cyc 2149865315) (Cert.cyc 2550421347)) (Cert.fork (Cert.fork (Cert.cyc 2298569508) (Cert.cyc 2552455428) (Cert.cyc 2184581189) (Cert.cyc 2417373765)) (Cert.cyc 2420471346) (Cert.cyc 2298763107) (Cert.cyc 2418300771)) (Cert.fork (Cert.cyc 2171032578) (Cert.cyc 2551608642) (Cert.cyc 2171032611) (Cert.fork (Cert.cyc 2302021668) (Cert.cyc 2551591428) (Cert.cyc 2302021701) (Cert.cyc 2472608325))) (Cert.fork (Cert.cyc 2299950402) (Cert.cyc 2439468034) (Cert.fork (Cert.cyc 2299933188) (Cert.cyc 2553679908) (Cert.cyc 2204172869) (Cert.cyc 2553679941)) (Cert.cyc 2439468067)))
theorem covered_5_8 : Covers 5 bank5 0 (startFrom bank4[8]!) :=
  Cert.sound cert_5_8 (by decide)

def cert_5_9 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 11 217306256400) (Cert.cyc 2550420086) (Cert.iso 14 71025710130) (Cert.cyc 2554667111)) (Cert.cyc 2550559316) (Cert.fork (Cert.iso 16 71276376660) (Cert.cyc 2555671046) (Cert.iso 11 216485400660) (Cert.cyc 2552578151)) (Cert.cyc 2552717381)) (Cert.cyc 2550559826) (Cert.cyc 2154251555) (Cert.fork (Cert.cyc 2301785604) (Cert.cyc 2550559316) (Cert.fork (Cert.cyc 2301776902) (Cert.cyc 2555671046) (Cert.iso 17 654820258320) (Cert.cyc 2468708423)) (Cert.cyc 2468831301))) (Cert.fork (Cert.cyc 2298901586) (Cert.fork (Cert.cyc 2298901076) (Cert.fork (Cert.cyc 2298761846) (Cert.iso 11 152881746960) (Cert.cyc 2303008871) (Cert.iso 14 6601200690)) (Cert.cyc 2301059141) (Cert.fork (Cert.cyc 2304012806) (Cert.iso 16 6851867220) (Cert.cyc 2300919911) (Cert.iso 11 152060891220))) (Cert.fork (Cert.cyc 2298901076) (Cert.cyc 2553443844) (Cert.cyc 2200395845) (Cert.fork (Cert.cyc 2304012806) (Cert.cyc 2553435142) (Cert.cyc 2200277063) (Cert.iso 17 590395748880))) (Cert.cyc 2422687011)) (Cert.fork (Cert.cyc 2164683858) (Cert.fork (Cert.cyc 2164683348) (Cert.fork (Cert.cyc 2164544118) (Cert.iso 17 589574901810) (Cert.cyc 2303008871) (Cert.cyc 2551203111)) (Cert.cyc 2301059141) (Cert.cyc 2551203621)) (Cert.fork (Cert.cyc 2164683348) (Cert.cyc 2553443844) (Cert.cyc 2200395845) (Cert.cyc 2551203621)) (Cert.cyc 2551203107)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 17 653999411250) (Cert.cyc 2432979574) (Cert.cyc 2299544871) (Cert.cyc 2554667111)) (Cert.cyc 2433118804) (Cert.cyc 2299545381) (Cert.cyc 2552717381)) (Cert.cyc 2433119314) (Cert.cyc 2299544867) (Cert.fork (Cert.cyc 2301785604) (Cert.cyc 2433118804) (Cert.cyc 2299545381) (Cert.cyc 2468831301))))
theorem covered_5_9 : Covers 5 bank5 0 (startFrom bank4[9]!) :=
  Cert.sound cert_5_9 (by decide)

def cert_5_10 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 13 217306256400) (Cert.cyc 2550420022) (Cert.cyc 2153981255) (Cert.cyc 2552455239)) (Cert.cyc 2550542932) (Cert.cyc 2152162085) (Cert.cyc 2552455237)) (Cert.cyc 2550429234) (Cert.cyc 2154251555) (Cert.fork (Cert.cyc 2302018132) (Cert.cyc 2550542932) (Cert.cyc 2152162085) (Cert.cyc 2473017381))) (Cert.fork (Cert.cyc 2298770994) (Cert.fork (Cert.cyc 2298884692) (Cert.fork (Cert.cyc 2298761782) (Cert.iso 13 152881746960) (Cert.cyc 2300796999) (Cert.cyc 2422416711)) (Cert.cyc 2300796997) (Cert.cyc 2420597541)) (Cert.fork (Cert.cyc 2298884692) (Cert.cyc 2553676372) (Cert.cyc 2204581925) (Cert.cyc 2420597541)) (Cert.cyc 2422687011)) (Cert.fork (Cert.cyc 2164553266) (Cert.fork (Cert.cyc 2164666964) (Cert.fork (Cert.cyc 2164544054) (Cert.iso 18 654820258320) (Cert.cyc 2300796999) (Cert.cyc 2551194951)) (Cert.cyc 2300796997) (Cert.cyc 2551210789)) (Cert.fork (Cert.cyc 2164666964) (Cert.cyc 2553676372) (Cert.cyc 2204581925) (Cert.cyc 2551210789)) (Cert.cyc 2551203107)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 18 590395748880) (Cert.cyc 2432979510) (Cert.cyc 2299536711) (Cert.cyc 2552455239)) (Cert.cyc 2433102420) (Cert.cyc 2299552549) (Cert.cyc 2552455237)) (Cert.cyc 2432988722) (Cert.cyc 2299544867) (Cert.fork (Cert.cyc 2302018132) (Cert.cyc 2433102420) (Cert.cyc 2299552549) (Cert.cyc 2473017381))))
theorem covered_5_10 : Covers 5 bank5 0 (startFrom bank4[10]!) :=
  Cert.sound cert_5_10 (by decide)

def cert_5_11 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2152035890) (Cert.fork (Cert.cyc 2300933636) (Cert.cyc 2550542932) (Cert.cyc 2300796997) (Cert.cyc 2550281845)) (Cert.fork (Cert.cyc 2204586500) (Cert.cyc 2553676372) (Cert.fork (Cert.cyc 2199930230) (Cert.cyc 2553435142) (Cert.cyc 2200256615) (Cert.cyc 2553676375)) (Cert.cyc 2553415285)) (Cert.cyc 2550560035)) (Cert.fork (Cert.fork (Cert.cyc 2298884692) (Cert.cyc 2552591876) (Cert.cyc 2298623605) (Cert.cyc 2552455237)) (Cert.cyc 2420471346) (Cert.cyc 2298901795) (Cert.fork (Cert.cyc 2302018132) (Cert.cyc 2473021956) (Cert.cyc 2301757045) (Cert.fork (Cert.cyc 2301776902) (Cert.cyc 2468365686) (Cert.cyc 2302018135) (Cert.cyc 2468692071)))) (Cert.fork (Cert.fork (Cert.cyc 2164666964) (Cert.cyc 2552591876) (Cert.cyc 2164405877) (Cert.cyc 2551210789)) (Cert.cyc 2551211858) (Cert.cyc 2164684067) (Cert.cyc 2551203107)) (Cert.fork (Cert.cyc 2299553618) (Cert.fork (Cert.cyc 2300933636) (Cert.cyc 2433102420) (Cert.cyc 2299552549) (Cert.cyc 2432841333)) (Cert.cyc 2299544867) (Cert.cyc 2433119523)))
theorem covered_5_11 : Covers 5 bank5 0 (startFrom bank4[11]!) :=
  Cert.sound cert_5_11 (by decide)

def cert_5_12 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2152032050) (Cert.fork (Cert.cyc 2300802564) (Cert.fork (Cert.cyc 2302681974) (Cert.iso 17 509361795600) (Cert.cyc 2303008871) (Cert.cyc 2488664631)) (Cert.fork (Cert.cyc 2235573110) (Cert.iso 17 363335135760) (Cert.cyc 2300919911) (Cert.cyc 2555642423)) (Cert.cyc 2550559525)) (Cert.fork (Cert.cyc 2205569540) (Cert.cyc 2553435652) (Cert.fork (Cert.cyc 2235573110) (Cert.cyc 2553435142) (Cert.cyc 2200256615) (Cert.cyc 2555642423)) (Cert.cyc 2553765925)) (Cert.cyc 2550290035)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 17 444937286160) (Cert.cyc 2554340214) (Cert.cyc 2220229175) (Cert.cyc 2554667111)) (Cert.cyc 2552460804) (Cert.cyc 2298901285) (Cert.fork (Cert.iso 17 298910626320) (Cert.cyc 2504008566) (Cert.cyc 2303984183) (Cert.cyc 2552578151))) (Cert.cyc 2420467506) (Cert.cyc 2298631795) (Cert.fork (Cert.cyc 2301777412) (Cert.cyc 2474004996) (Cert.cyc 2302107685) (Cert.fork (Cert.cyc 2301776902) (Cert.cyc 2504008566) (Cert.cyc 2303984183) (Cert.cyc 2468692071)))) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 17 71275131495) (Cert.cyc 2551194486) (Cert.cyc 2220229175) (Cert.cyc 2554667111)) (Cert.cyc 2552460804) (Cert.cyc 2164683557) (Cert.fork (Cert.iso 18 509109145650) (Cert.cyc 2551194486) (Cert.cyc 2303984183) (Cert.cyc 2502430823))) (Cert.cyc 2551211826) (Cert.cyc 2164414067) (Cert.cyc 2551203107)) (Cert.fork (Cert.cyc 2299553586) (Cert.fork (Cert.cyc 2300802564) (Cert.fork (Cert.cyc 2299536246) (Cert.iso 17 6850622055) (Cert.cyc 2303008871) (Cert.cyc 2488664631)) (Cert.fork (Cert.cyc 2299536246) (Cert.iso 18 444684636210) (Cert.cyc 2234060903) (Cert.cyc 2555642423)) (Cert.cyc 2433119013)) (Cert.cyc 2299544867) (Cert.cyc 2432849523)))
theorem covered_5_12 : Covers 5 bank5 0 (startFrom bank4[12]!) :=
  Cert.sound cert_5_12 (by decide)

def cert_5_13 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.cyc 2154246740) (Cert.cyc 2552460804) (Cert.cyc 2184667205) (Cert.cyc 2550559525)) (Cert.cyc 2550421298) (Cert.fork (Cert.cyc 2200270340) (Cert.cyc 2553762308) (Cert.fork (Cert.cyc 2235573110) (Cert.cyc 2555851270) (Cert.cyc 2200256615) (Cert.cyc 2555642423)) (Cert.cyc 2553765925)) (Cert.cyc 2550560035)) (Cert.fork (Cert.cyc 2298763058) (Cert.fork (Cert.cyc 2300802564) (Cert.cyc 2422682196) (Cert.cyc 2298901285) (Cert.cyc 2453102661)) (Cert.cyc 2298901795) (Cert.fork (Cert.cyc 2302104068) (Cert.cyc 2468705796) (Cert.cyc 2302107685) (Cert.fork (Cert.cyc 2304193030) (Cert.cyc 2504008566) (Cert.cyc 2303984183) (Cert.cyc 2468692071)))) (Cert.fork (Cert.cyc 2164545330) (Cert.cyc 2551211826) (Cert.cyc 2164684067) (Cert.cyc 2551203107)) (Cert.fork (Cert.cyc 2299553586) (Cert.cyc 2432980786) (Cert.cyc 2299544867) (Cert.cyc 2433119523)))
theorem covered_5_13 : Covers 5 bank5 0 (startFrom bank4[13]!) :=
  Cert.sound cert_5_13 (by decide)

def cert_5_14 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2148955218) (Cert.cyc 2550429234) (Cert.cyc 2149926755) (Cert.fork (Cert.cyc 2148938324) (Cert.cyc 2472608340) (Cert.cyc 2302021669) (Cert.cyc 2473017381))) (Cert.fork (Cert.cyc 2298770994) (Cert.cyc 2417390674) (Cert.fork (Cert.cyc 2204172884) (Cert.cyc 2417373780) (Cert.cyc 2204581925) (Cert.cyc 2553679909)) (Cert.cyc 2418362211)) (Cert.fork (Cert.cyc 2164553266) (Cert.cyc 2551608322) (Cert.cyc 2171027491) (Cert.cyc 2551203107)) (Cert.fork (Cert.cyc 2299950082) (Cert.cyc 2432988722) (Cert.cyc 2299544867) (Cert.cyc 2439462947)))
theorem covered_5_14 : Covers 5 bank5 0 (startFrom bank4[14]!) :=
  Cert.sound cert_5_14 (by decide)

def cert_6_0 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 205163983024656) (Cert.iso 1 205163983024656) (Cert.iso 1 167926616568336) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 1 205018524561936) (Cert.iso 2 205163983024656) (Cert.cyc 2875465865) (Cert.cyc 3125158025)) (Cert.fork (Cert.iso 1 167635699642896) (Cert.cyc 3128312328) (Cert.cyc 2808357001) (Cert.cyc 3125158025)) (Cert.cyc 3125289063)) (Cert.fork (Cert.fork (Cert.iso 1 205017388167696) (Cert.iso 2 205163414827536) (Cert.cyc 2873499785) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 204872497902096) (Cert.iso 2 188378105550966) (Cert.cyc 2875465865) (Cert.cyc 3123069065)) (Cert.cyc 2873630823) (Cert.cyc 3123200103)) (Cert.fork (Cert.fork (Cert.iso 1 167633995051536) (Cert.cyc 3126092296) (Cert.cyc 2772836489) (Cert.cyc 3126075529)) (Cert.cyc 3126100486) (Cert.cyc 2772967527) (Cert.cyc 3126075495)) (Cert.cyc 3123208261)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 205017381509136) (Cert.iso 2 205163410388496) (Cert.cyc 2871410825) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 204872493463056) (Cert.iso 2 188378114429046) (Cert.cyc 2875465865) (Cert.cyc 3125158025)) (Cert.cyc 2871541863) (Cert.cyc 3125289063)) (Cert.fork (Cert.fork (Cert.iso 2 204870788871696) (Cert.iso 2 188379819020406) (Cert.cyc 2873499785) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 188670735945846) (Cert.iso 1 188524707057816) (Cert.cyc 2875465865) (Cert.cyc 3120972425)) (Cert.cyc 2873630823) (Cert.cyc 3121103463)) (Cert.cyc 2871550021) (Cert.cyc 3121111621)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 167633986173456) (Cert.cyc 3123864584) (Cert.cyc 2737193097) (Cert.cyc 3127124105)) (Cert.cyc 3123872774) (Cert.cyc 2737324135) (Cert.cyc 3125289063)) (Cert.cyc 3123873284) (Cert.cyc 2737332293) (Cert.cyc 3123863621)) (Cert.cyc 3121112099)) (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 205017381474456) (Cert.iso 2 205163410362486) (Cert.cyc 2869314185) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 204872493437046) (Cert.iso 2 188378114455056) (Cert.cyc 2875465865) (Cert.cyc 3125158025)) (Cert.cyc 2869445223) (Cert.cyc 3125289063)) (Cert.fork (Cert.fork (Cert.iso 2 204870788845686) (Cert.iso 2 188379819046416) (Cert.cyc 2873499785) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 188670735971856) (Cert.iso 1 188524707092496) (Cert.cyc 2875465865) (Cert.cyc 3123069065)) (Cert.cyc 2873630823) (Cert.cyc 3123200103)) (Cert.cyc 2869453381) (Cert.cyc 3123208261)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 2 204870779967606) (Cert.iso 2 188379823485456) (Cert.cyc 2871410825) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 2 188670740410896) (Cert.iso 1 188524713751056) (Cert.cyc 2875465865) (Cert.cyc 3125158025)) (Cert.cyc 2871541863) (Cert.cyc 3125289063)) (Cert.fork (Cert.fork (Cert.iso 2 188671308608016) (Cert.iso 1 188525850145296) (Cert.cyc 2873499785) (Cert.cyc 3127124105)) (Cert.fork (Cert.iso 1 188671308608016) (Cert.iso 0 188671308608016) (Cert.cyc 2875465865) (Cert.iso 1 151433942151696)) (Cert.cyc 2873630823) (Cert.fork (Cert.cyc 2876654088) (Cert.iso 1 151143025226256) (Cert.cyc 2873499785) (Cert.cyc 3076792457))) (Cert.cyc 2871550021) (Cert.fork (Cert.cyc 2874442246) (Cert.fork (Cert.cyc 2874434056) (Cert.iso 1 151141320634896) (Cert.cyc 2874417289) (Cert.cyc 3041271945)) (Cert.cyc 2874417255) (Cert.cyc 3041402983))) (Cert.cyc 2869453859) (Cert.fork (Cert.cyc 2872215044) (Cert.fork (Cert.cyc 2872214534) (Cert.fork (Cert.cyc 2872206344) (Cert.iso 1 151141311756816) (Cert.cyc 2875465865) (Cert.cyc 3005628553)) (Cert.cyc 2873630823) (Cert.cyc 3005759591)) (Cert.cyc 2872205381) (Cert.cyc 3005767749))) (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 167633986130106) (Cert.cyc 3121636392) (Cert.cyc 2701542025) (Cert.cyc 3127124105)) (Cert.cyc 3121644582) (Cert.cyc 2701673063) (Cert.cyc 3125289063)) (Cert.cyc 3121645092) (Cert.cyc 2701681221) (Cert.cyc 3123208261)) (Cert.cyc 3121645122) (Cert.cyc 2701681699) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986882) (Cert.fork (Cert.cyc 2869986852) (Cert.fork (Cert.cyc 2869986342) (Cert.fork (Cert.cyc 2869978152) (Cert.iso 1 151141311713466) (Cert.cyc 2875465865) (Cert.cyc 2969977481)) (Cert.cyc 2873630823) (Cert.cyc 2970108519)) (Cert.cyc 2871550021) (Cert.cyc 2970116677)) (Cert.cyc 2869978147) (Cert.cyc 2970117155)))
theorem covered_6_0 : Covers 6 bank6 0 (startFrom bank5[0]!) :=
  Cert.sound cert_6_0 (by decide)

def cert_6_1 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 130543791649296) (Cert.cyc 3124889240) (Cert.iso 2 167926616568336) (Cert.cyc 3125289065)) (Cert.cyc 3124889750) (Cert.cyc 2753595751) (Cert.cyc 3125289063)) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 3123185221)) (Cert.cyc 3121124930) (Cert.cyc 2693358627) (Cert.cyc 3121104419)) (Cert.fork (Cert.cyc 2869466690) (Cert.fork (Cert.cyc 2871563780) (Cert.fork (Cert.cyc 2873231510) (Cert.fork (Cert.cyc 2873231000) (Cert.iso 1 114051117232656) (Cert.cyc 2873630825) (Cert.iso 2 151433942151696)) (Cert.cyc 2873630823) (Cert.cyc 3022031207)) (Cert.cyc 2871526981) (Cert.cyc 2995347525)) (Cert.cyc 2869446179) (Cert.cyc 2961794083)) (Cert.fork (Cert.cyc 2701694530) (Cert.cyc 3121644642) (Cert.cyc 2701674019) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986402) (Cert.cyc 2970129986) (Cert.cyc 2869978147) (Cert.cyc 2970109475)))
theorem covered_6_1 : Covers 6 bank6 0 (startFrom bank5[1]!) :=
  Cert.sound cert_6_1 (by decide)

def cert_6_2 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2693363266) (Cert.cyc 3121125218) (Cert.cyc 2693363235) (Cert.cyc 3121104419)) (Cert.fork (Cert.cyc 2869466978) (Cert.cyc 2961798722) (Cert.cyc 2869446179) (Cert.cyc 2961798691)) (Cert.fork (Cert.cyc 2701694818) (Cert.cyc 3121644642) (Cert.cyc 2701674019) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986402) (Cert.cyc 2970130274) (Cert.cyc 2869978147) (Cert.cyc 2970109475)))
theorem covered_6_2 : Covers 6 bank6 0 (startFrom bank5[2]!) :=
  Cert.sound cert_6_2 (by decide)

def cert_6_3 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 2 93160398533136) (Cert.cyc 3127460360) (Cert.iso 2 93094256089206) (Cert.cyc 3127017545)) (Cert.cyc 3125379590) (Cert.cyc 2761433191) (Cert.cyc 3124920423)) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 3123185221)) (Cert.cyc 3121124930) (Cert.cyc 2693358627) (Cert.cyc 3120993315)) (Cert.fork (Cert.cyc 2869466690) (Cert.fork (Cert.cyc 2871563780) (Cert.fork (Cert.cyc 2873721350) (Cert.fork (Cert.cyc 2875802120) (Cert.iso 2 76667724116496) (Cert.cyc 2875359305) (Cert.iso 2 76601581672566)) (Cert.cyc 2873262183) (Cert.cyc 3029868647)) (Cert.cyc 2871526981) (Cert.cyc 2995347525)) (Cert.cyc 2869335075) (Cert.cyc 2961794083)) (Cert.fork (Cert.cyc 2701694530) (Cert.cyc 3121637698) (Cert.cyc 2701562915) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869979458) (Cert.cyc 2970129986) (Cert.cyc 2869978147) (Cert.cyc 2969998371)))
theorem covered_6_3 : Covers 6 bank6 0 (startFrom bank5[3]!) :=
  Cert.sound cert_6_3 (by decide)

def cert_6_4 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691139906) (Cert.cyc 3121116738) (Cert.cyc 2693227555) (Cert.cyc 3121124387)) (Cert.fork (Cert.cyc 2869458498) (Cert.cyc 2959575362) (Cert.cyc 2869466147) (Cert.cyc 2961663011)) (Cert.fork (Cert.cyc 2701686338) (Cert.cyc 3121645890) (Cert.cyc 2701693987) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869987650) (Cert.cyc 2970121794) (Cert.cyc 2869978147) (Cert.cyc 2970129443)))
theorem covered_6_4 : Covers 6 bank6 0 (startFrom bank5[4]!) :=
  Cert.sound cert_6_4 (by decide)

def cert_6_5 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2693363266) (Cert.cyc 3120986434) (Cert.cyc 2691142691) (Cert.cyc 3121124387)) (Cert.fork (Cert.cyc 2869328194) (Cert.cyc 2961798722) (Cert.cyc 2869466147) (Cert.cyc 2959578147)) (Cert.fork (Cert.cyc 2701556034) (Cert.cyc 3121645890) (Cert.cyc 2701693987) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869987650) (Cert.cyc 2969991490) (Cert.cyc 2869978147) (Cert.cyc 2970129443)))
theorem covered_6_5 : Covers 6 bank6 0 (startFrom bank5[5]!) :=
  Cert.sound cert_6_5 (by decide)

def cert_6_6 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691138882) (Cert.cyc 3121116738) (Cert.cyc 2693227555) (Cert.cyc 3121108003)) (Cert.fork (Cert.cyc 2869458498) (Cert.cyc 2959574338) (Cert.cyc 2869449763) (Cert.cyc 2961663011)) (Cert.fork (Cert.cyc 2701686338) (Cert.cyc 3121644866) (Cert.cyc 2701677603) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986626) (Cert.cyc 2970121794) (Cert.cyc 2869978147) (Cert.cyc 2970113059)))
theorem covered_6_6 : Covers 6 bank6 0 (startFrom bank5[6]!) :=
  Cert.sound cert_6_6 (by decide)

def cert_6_7 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691138882) (Cert.cyc 3121116738) (Cert.cyc 2693227555) (Cert.cyc 3121108003)) (Cert.fork (Cert.cyc 2869458498) (Cert.cyc 2959574338) (Cert.cyc 2869449763) (Cert.cyc 2961663011)) (Cert.fork (Cert.cyc 2701686338) (Cert.cyc 3121644866) (Cert.cyc 2701677603) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986626) (Cert.cyc 2970121794) (Cert.cyc 2869978147) (Cert.cyc 2970113059)))
theorem covered_6_7 : Covers 6 bank6 0 (startFrom bank5[7]!) :=
  Cert.sound cert_6_7 (by decide)

def cert_6_8 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2690930738) (Cert.cyc 3120846898) (Cert.cyc 2693227555) (Cert.cyc 3121108003)) (Cert.fork (Cert.cyc 2869188658) (Cert.cyc 2959366194) (Cert.cyc 2869449763) (Cert.cyc 2961663011)) (Cert.fork (Cert.cyc 2701416498) (Cert.cyc 3121644866) (Cert.cyc 2701677603) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869986626) (Cert.cyc 2969851954) (Cert.cyc 2869978147) (Cert.cyc 2970113059)))
theorem covered_6_8 : Covers 6 bank6 0 (startFrom bank5[8]!) :=
  Cert.sound cert_6_8 (by decide)

def cert_6_9 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2690930994) (Cert.cyc 3120847154) (Cert.cyc 2693354531) (Cert.cyc 3120711059)) (Cert.fork (Cert.cyc 2869188914) (Cert.cyc 2959366450) (Cert.cyc 2869052819) (Cert.cyc 2961789987)) (Cert.fork (Cert.cyc 2701416754) (Cert.cyc 3121645874) (Cert.cyc 2701280659) (Cert.cyc 3121636387)) (Cert.fork (Cert.cyc 2869987634) (Cert.cyc 2969852210) (Cert.cyc 2869978147) (Cert.cyc 2969716115)))
theorem covered_6_9 : Covers 6 bank6 0 (startFrom bank5[9]!) :=
  Cert.sound cert_6_9 (by decide)

def cert_6_10 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2690930738) (Cert.cyc 3120846898) (Cert.cyc 2685948963) (Cert.cyc 3120711043)) (Cert.fork (Cert.cyc 2869188658) (Cert.cyc 2959366194) (Cert.cyc 2869052803) (Cert.cyc 2954384419)) (Cert.fork (Cert.cyc 2710004738) (Cert.cyc 3122156546) (Cert.cyc 2709864483) (Cert.cyc 3122156579)) (Cert.fork (Cert.cyc 2870498306) (Cert.cyc 2978440194) (Cert.cyc 2870498339) (Cert.cyc 2978299939)))
theorem covered_6_10 : Covers 6 bank6 0 (startFrom bank5[10]!) :=
  Cert.sound cert_6_10 (by decide)

def cert_6_11 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2693359426) (Cert.fork (Cert.cyc 2871563780) (Cert.cyc 3121124900) (Cert.cyc 2693358149) (Cert.cyc 2995347525)) (Cert.fork (Cert.cyc 2737346052) (Cert.cyc 3121124900) (Cert.cyc 2693358149) (Cert.cyc 3123863621)) (Cert.cyc 3120985123)) (Cert.fork (Cert.fork (Cert.cyc 2869466660) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 2961793605)) (Cert.cyc 2961794882) (Cert.cyc 2869326883) (Cert.fork (Cert.cyc 2869466660) (Cert.cyc 3005781508) (Cert.cyc 2872205381) (Cert.cyc 2961793605))) (Cert.fork (Cert.fork (Cert.cyc 2701694500) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 3121635909)) (Cert.cyc 3121637186) (Cert.cyc 2701554723) (Cert.fork (Cert.cyc 2701694500) (Cert.cyc 3005781508) (Cert.cyc 2872205381) (Cert.cyc 3121635909))) (Cert.fork (Cert.cyc 2869978946) (Cert.fork (Cert.cyc 2871563780) (Cert.cyc 2970129956) (Cert.cyc 2869977669) (Cert.cyc 2995347525)) (Cert.fork (Cert.cyc 2737346052) (Cert.cyc 2970129956) (Cert.cyc 2869977669) (Cert.cyc 3123863621)) (Cert.cyc 2969990179)))
theorem covered_6_11 : Covers 6 bank6 0 (startFrom bank5[11]!) :=
  Cert.sound cert_6_11 (by decide)

def cert_6_12 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2693351266) (Cert.cyc 3121125186) (Cert.cyc 2693362723) (Cert.cyc 3120985123)) (Cert.fork (Cert.cyc 2869466946) (Cert.cyc 2961786722) (Cert.cyc 2869326883) (Cert.cyc 2961798179)) (Cert.fork (Cert.cyc 2701694786) (Cert.cyc 3121637186) (Cert.cyc 2701554723) (Cert.fork (Cert.cyc 2872182388) (Cert.cyc 3005744756) (Cert.cyc 2872205381) (Cert.cyc 3121635909))) (Cert.fork (Cert.cyc 2869978946) (Cert.cyc 2970130242) (Cert.fork (Cert.cyc 2737309300) (Cert.cyc 3123840628) (Cert.cyc 2869977669) (Cert.cyc 3123863621)) (Cert.cyc 2969990179)))
theorem covered_6_12 : Covers 6 bank6 0 (startFrom bank5[12]!) :=
  Cert.sound cert_6_12 (by decide)

def cert_6_13 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691269954) (Cert.fork (Cert.cyc 2871563780) (Cert.cyc 3121124900) (Cert.cyc 2693358149) (Cert.cyc 2995347525)) (Cert.fork (Cert.cyc 2737346052) (Cert.cyc 3121124900) (Cert.cyc 2693358149) (Cert.cyc 3123863621)) (Cert.cyc 3121108003)) (Cert.fork (Cert.fork (Cert.cyc 2869466660) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 2961793605)) (Cert.cyc 2959705410) (Cert.cyc 2869449763) (Cert.fork (Cert.cyc 2869466660) (Cert.cyc 3005781508) (Cert.cyc 2872205381) (Cert.cyc 2961793605))) (Cert.fork (Cert.fork (Cert.cyc 2701694500) (Cert.cyc 3123222020) (Cert.cyc 2726912069) (Cert.cyc 3121635909)) (Cert.cyc 3121644866) (Cert.cyc 2701677603) (Cert.fork (Cert.cyc 2701694500) (Cert.cyc 3005781508) (Cert.cyc 2872205381) (Cert.cyc 3121635909))) (Cert.fork (Cert.cyc 2869986626) (Cert.fork (Cert.cyc 2871563780) (Cert.cyc 2970129956) (Cert.cyc 2869977669) (Cert.cyc 2995347525)) (Cert.fork (Cert.cyc 2737346052) (Cert.cyc 2970129956) (Cert.cyc 2869977669) (Cert.cyc 3123863621)) (Cert.cyc 2970113059)))
theorem covered_6_13 : Covers 6 bank6 0 (startFrom bank5[13]!) :=
  Cert.sound cert_6_13 (by decide)

def cert_6_14 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691123346) (Cert.cyc 3121112898) (Cert.cyc 2693166115) (Cert.cyc 3120985123)) (Cert.fork (Cert.cyc 2869454658) (Cert.cyc 2959558802) (Cert.cyc 2869326883) (Cert.cyc 2961601571)) (Cert.fork (Cert.cyc 2701682498) (Cert.cyc 3121637186) (Cert.cyc 2701554723) (Cert.cyc 3121644579)) (Cert.fork (Cert.cyc 2869978946) (Cert.cyc 2970117954) (Cert.cyc 2869986339) (Cert.cyc 2969990179)))
theorem covered_6_14 : Covers 6 bank6 0 (startFrom bank5[14]!) :=
  Cert.sound cert_6_14 (by decide)

def cert_6_15 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2693359426) (Cert.cyc 3120994370) (Cert.cyc 2691269667) (Cert.cyc 3120985123)) (Cert.fork (Cert.cyc 2869336130) (Cert.cyc 2961794882) (Cert.cyc 2869326883) (Cert.cyc 2959705123)) (Cert.fork (Cert.cyc 2701563970) (Cert.cyc 3121637186) (Cert.cyc 2701554723) (Cert.cyc 3121644579)) (Cert.fork (Cert.cyc 2869978946) (Cert.cyc 2969999426) (Cert.cyc 2869986339) (Cert.cyc 2969990179)))
theorem covered_6_15 : Covers 6 bank6 0 (startFrom bank5[15]!) :=
  Cert.sound cert_6_15 (by decide)

def cert_6_16 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2691143746) (Cert.cyc 3121125186) (Cert.cyc 2693362723) (Cert.cyc 3120985123)) (Cert.fork (Cert.cyc 2869466946) (Cert.cyc 2959579202) (Cert.cyc 2869326883) (Cert.cyc 2961798179)) (Cert.fork (Cert.cyc 2701694786) (Cert.cyc 3121637186) (Cert.cyc 2701554723) (Cert.cyc 3121644579)) (Cert.fork (Cert.cyc 2869978946) (Cert.cyc 2970130242) (Cert.cyc 2869986339) (Cert.cyc 2969990179)))
theorem covered_6_16 : Covers 6 bank6 0 (startFrom bank5[16]!) :=
  Cert.sound cert_6_16 (by decide)

def cert_6_17 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2688911666) (Cert.cyc 3120985170) (Cert.cyc 2691122467) (Cert.cyc 3120715923)) (Cert.fork (Cert.cyc 2869326930) (Cert.cyc 2957347122) (Cert.cyc 2869057683) (Cert.cyc 2959557923)) (Cert.fork (Cert.cyc 2701554770) (Cert.cyc 3121645874) (Cert.cyc 2701285523) (Cert.cyc 3121628451)) (Cert.fork (Cert.cyc 2869987634) (Cert.cyc 2969990226) (Cert.cyc 2869970211) (Cert.cyc 2969720979)))
theorem covered_6_17 : Covers 6 bank6 0 (startFrom bank5[17]!) :=
  Cert.sound cert_6_17 (by decide)

def cert_6_18 : Cert := (Cert.fork (Cert.fork (Cert.cyc 2685965874) (Cert.cyc 3120854578) (Cert.cyc 2691122467) (Cert.cyc 3120662819)) (Cert.fork (Cert.cyc 2869196338) (Cert.cyc 2954401330) (Cert.cyc 2869004579) (Cert.cyc 2959557923)) (Cert.fork (Cert.cyc 2701424178) (Cert.cyc 3122172930) (Cert.cyc 2710126627) (Cert.cyc 3121628451)) (Cert.fork (Cert.cyc 2870514690) (Cert.cyc 2969859634) (Cert.cyc 2869970211) (Cert.cyc 2978562083)))
theorem covered_6_18 : Covers 6 bank6 0 (startFrom bank5[18]!) :=
  Cert.sound cert_6_18 (by decide)

def cert_7_0 : Cert := (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 62129658859368976) (Cert.cyc 3699786250) (Cert.cyc 3362005163) (Cert.cyc 3697549483)) (Cert.cyc 3697951240) (Cert.cyc 3332645001) (Cert.cyc 3697549449)) (Cert.cyc 3695870470) (Cert.cyc 3299352679) (Cert.cyc 3695714407)) (Cert.cyc 3693774340) (Cert.cyc 3265814597) (Cert.cyc 3693633605)) (Cert.cyc 3691677250) (Cert.cyc 3232261155) (Cert.cyc 3691537443)) (Cert.fork (Cert.cyc 3440019010) (Cert.fork (Cert.cyc 3442116100) (Cert.fork (Cert.cyc 3444212230) (Cert.fork (Cert.cyc 3446293000) (Cert.fork (Cert.cyc 3448128010) (Cert.iso 0 57907534208709136) (Cert.cyc 3445891243) (Cert.cyc 3630440619)) (Cert.cyc 3445891209) (Cert.cyc 3601080457)) (Cert.cyc 3444056167) (Cert.cyc 3567788135)) (Cert.cyc 3441975365) (Cert.cyc 3534250053)) (Cert.cyc 3439879203) (Cert.cyc 3500696611)) (Cert.fork (Cert.cyc 3238692418) (Cert.cyc 3692070466) (Cert.cyc 3238552611) (Cert.cyc 3692061731)) (Cert.fork (Cert.cyc 3440412226) (Cert.cyc 3507127874) (Cert.cyc 3440403491) (Cert.cyc 3506988067)))
theorem covered_7_0 : Covers 7 bank7 0 (startFrom bank6[0]!) :=
  Cert.sound cert_7_0 (by decide)

def cert_7_1 : Cert := (Cert.fork (Cert.fork (Cert.cyc 3232466498) (Cert.cyc 3691669570) (Cert.cyc 3232138275) (Cert.cyc 3691537443)) (Cert.fork (Cert.cyc 3440011330) (Cert.cyc 3500901954) (Cert.cyc 3439879203) (Cert.cyc 3500573731)) (Cert.fork (Cert.cyc 3238684738) (Cert.cyc 3692070466) (Cert.cyc 3238552611) (Cert.cyc 3692061731)) (Cert.fork (Cert.cyc 3440412226) (Cert.cyc 3507120194) (Cert.cyc 3440403491) (Cert.cyc 3506988067)))
theorem covered_7_1 : Covers 7 bank7 0 (startFrom bank6[1]!) :=
  Cert.sound cert_7_1 (by decide)

def cert_7_2 : Cert := (Cert.fork (Cert.fork (Cert.cyc 3232466498) (Cert.cyc 3691558466) (Cert.cyc 3230360611) (Cert.cyc 3691537443)) (Cert.fork (Cert.cyc 3439900226) (Cert.cyc 3500901954) (Cert.cyc 3439879203) (Cert.cyc 3498796067)) (Cert.fork (Cert.cyc 3238573634) (Cert.cyc 3692070466) (Cert.cyc 3238552611) (Cert.cyc 3692061731)) (Cert.fork (Cert.cyc 3440412226) (Cert.cyc 3507009090) (Cert.cyc 3440403491) (Cert.cyc 3506988067)))
theorem covered_7_2 : Covers 7 bank7 0 (startFrom bank6[2]!) :=
  Cert.sound cert_7_2 (by decide)

theorem stage_2 (i : Fin bank1.length) :
    Covers 2 bank2 0 (startFrom bank1[i.val]!) := by
  fin_cases i
  · exact covered_2_0

theorem stage_3 (i : Fin bank2.length) :
    Covers 3 bank3 0 (startFrom bank2[i.val]!) := by
  fin_cases i
  · exact covered_3_0

theorem stage_4 (i : Fin bank3.length) :
    Covers 4 bank4 0 (startFrom bank3[i.val]!) := by
  fin_cases i
  · exact covered_4_0
  · exact covered_4_1
  · exact covered_4_2
  · exact covered_4_3

theorem stage_5 (i : Fin bank4.length) :
    Covers 5 bank5 0 (startFrom bank4[i.val]!) := by
  fin_cases i
  · exact covered_5_0
  · exact covered_5_1
  · exact covered_5_2
  · exact covered_5_3
  · exact covered_5_4
  · exact covered_5_5
  · exact covered_5_6
  · exact covered_5_7
  · exact covered_5_8
  · exact covered_5_9
  · exact covered_5_10
  · exact covered_5_11
  · exact covered_5_12
  · exact covered_5_13
  · exact covered_5_14

theorem stage_6 (i : Fin bank5.length) :
    Covers 6 bank6 0 (startFrom bank5[i.val]!) := by
  fin_cases i
  · exact covered_6_0
  · exact covered_6_1
  · exact covered_6_2
  · exact covered_6_3
  · exact covered_6_4
  · exact covered_6_5
  · exact covered_6_6
  · exact covered_6_7
  · exact covered_6_8
  · exact covered_6_9
  · exact covered_6_10
  · exact covered_6_11
  · exact covered_6_12
  · exact covered_6_13
  · exact covered_6_14
  · exact covered_6_15
  · exact covered_6_16
  · exact covered_6_17
  · exact covered_6_18

theorem stage_7 (i : Fin bank6.length) :
    Covers 7 bank7 0 (startFrom bank6[i.val]!) := by
  fin_cases i
  · exact covered_7_0
  · exact covered_7_1
  · exact covered_7_2

theorem final_bank : bank7 = [[5462, 1, 5465, 4, 5477, 16, 5525, 64, 5717, 256, 6485, 1024, 9557, 4096]] := rfl

end C8Skeleton

#print axioms C8Skeleton.covered_2_0

#print axioms C8Skeleton.covered_4_0

#print axioms C8Skeleton.covered_5_0

#print axioms C8Skeleton.covered_6_0

#print axioms C8Skeleton.covered_7_0

#print axioms C8Skeleton.Covers.complete
#print axioms C8Skeleton.stage_7
