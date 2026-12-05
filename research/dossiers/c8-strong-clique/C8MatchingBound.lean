import Mathlib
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
  ∀ w, cycleWitness g w = false

def child (m p : Nat) (g : Graph) (c : Fin 4) : Graph :=
  add g (2*p + c.val/2) (2*m-2 + c.val%2)

inductive Covers (m : Nat) (bank : List Graph) : Nat → Graph → Prop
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
    | cycle w hw => simp [hg w] at hw
    | iso idx perm _ hi hiso => exact ⟨idx, perm, hi, hiso⟩
    | split ht' _ => omega
  | @push p g result ht hg c he ih =>
    cases hc with
    | cycle w hw => simp [hg w] at hw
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
  | .deg _ => false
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
  | deg v => simp [Cert.check] at h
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
  add ((g.map fun r => r % (2^g.length)) ++ [0, 0]) g.length (g.length + 1)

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

namespace C8Skeleton

theorem distinct_nodup {L : List Nat} (h : distinct L = true) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [distinct, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    simpa using h.1

theorem witness_ambient {V : Type*} (G : SimpleGraph V) {g : Graph} {w : Nat}
    (lab : Fin g.length ↪ V)
    (respect : ∀ i j : Fin g.length, adj g i.val j.val = true → G.Adj (lab i) (lab j))
    (h : cycleWitness g w = true) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by
  let P := decode 8 w
  change (distinct P && P.all (· < g.length) &&
    (List.range 8).all (fun i => adj g P[i]! P[(i+1)%8]!)) = true at h
  simp only [Bool.and_eq_true] at h
  have hlen : P.length = 8 := by simp [P, decode]
  let ix (i : Fin 8) : Fin P.length := ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have bounded (i : Fin 8) : P.get (ix i) < g.length := by
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 _ (List.get_mem P (ix i)))
  let label (i : Fin 8) : Fin g.length := ⟨P.get (ix i), bounded i⟩
  let v (i : Fin 8) : V := lab (label i)
  have inj : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    have hw : P.get (ix i) = P.get (ix j) := congrArg Fin.val (lab.injective hij)
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp (distinct_nodup h.1.1) hw)
  have bangs (i : Fin 8) : P[i.val]! = P.get (ix i) := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (ix i).isLt, ix]
  have adjacent (i : Fin 8) : G.Adj (v i) (v (i+1)) := by
    apply respect
    change adj g (P.get (ix i)) (P.get (ix (i+1))) = true
    rw [← bangs i, ← bangs (i+1), Fin.val_add]
    exact List.all_eq_true.mp h.2 _ (List.mem_range.mpr i.isLt)
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y hxy
  rcases SimpleGraph.cycleGraph_adj.mp hxy with hl | hr
  · have ex : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hl)
    rw [ex]
    exact (adjacent y).symm
  · have ey : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hr)
    rw [ey]
    exact adjacent x

#print axioms witness_ambient

theorem degree_le_of_one_per_pair {g : Graph} {m x : Nat}
    (hlen : g.length = 2*m)
    (one : ∀ y z : Nat, y < g.length → z < g.length →
      adj g x y = true → adj g x z = true → y / 2 = z / 2 → y = z) :
    degree g x ≤ m := by
  let L := (List.range g.length).filter (adj g x)
  have nod : L.Nodup := List.nodup_range.filter _
  have cardeq : L.toFinset.card = degree g x := by
    rw [List.toFinset_card_of_nodup nod, degree, List.countP_eq_length_filter]
  have mid : Set.InjOn (fun z : Nat => z / 2) ↑L.toFinset := by
    intro y hy z hz eq
    have hy' := List.mem_filter.mp (List.mem_toFinset.mp hy)
    have hz' := List.mem_filter.mp (List.mem_toFinset.mp hz)
    exact one y z (List.mem_range.mp hy'.1) (List.mem_range.mp hz'.1) hy'.2 hz'.2 eq
  have sub : L.toFinset.image (fun z => z / 2) ⊆ Finset.range m := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have h := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
    apply Finset.mem_range.mpr
    omega
  rw [← cardeq, ← Finset.card_image_of_injOn mid, ← Finset.card_range m]
  exact Finset.card_le_card sub

#print axioms degree_le_of_one_per_pair

end C8Skeleton


namespace C8Skeleton

theorem iso_distinct_nodup (P : List Nat) (h : distinct P = true) : P.Nodup := by
  induction P with
  | nil => simp
  | cons a P ih =>
    simp only [distinct, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have hp : P.contains a = true := List.contains_iff_mem.mpr hm
    rw [hp] at h
    simp at h

theorem getBang_eq_get (P : List Nat) (i : Fin P.length) :
    P[i.val]! = P.get i := by
  rw [List.getElem!_eq_getElem?_getD, getElem?_pos P i.val i.isLt]
  rfl

structure PairIso (g h : Graph) where
  same_length : g.length = h.length
  perm : Equiv.Perm (Fin g.length)
  keeps_edges : ∀ i j : Fin g.length, adj g i j = adj h (perm i) (perm j)
  keeps_pairs : ∀ k (hk : k < g.length / 2),
    (perm ⟨2*k, by omega⟩).val / 2 =
      (perm ⟨2*k+1, by omega⟩).val / 2

theorem isomorphic_sound {g h : Graph} {code : Nat}
    (hc : isomorphic g h code = true) : Nonempty (PairIso g h) := by
  let P := decode g.length code
  have hP : P.length = g.length := by simp [P, decode]
  change (g.length == h.length && distinct P && P.all (· < g.length) &&
    (List.range (g.length/2)).all (fun i => P[2*i]! / 2 == P[2*i+1]! / 2) &&
    (List.range g.length).all (fun i =>
      (List.range g.length).all (fun j => adj g i j == adj h P[i]! P[j]!))) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
  rcases hc with ⟨hlen, hdist, hlim, hpairs, hadjs⟩
  have memP (i : Fin g.length) : P[i.val]! ∈ P := by
    let ii : Fin P.length := Fin.cast hP.symm i
    rw [show P[i.val]! = P.get ii from getBang_eq_get P ii]
    exact List.get_mem P ii
  let f : Fin g.length → Fin g.length := fun i =>
    ⟨P[i.val]!, of_decide_eq_true (List.all_eq_true.mp hlim _ (memP i))⟩
  have inj : Function.Injective f := by
    intro i j hh
    have hh' : P[i.val]! = P[j.val]! := congrArg Fin.val hh
    let ii : Fin P.length := Fin.cast hP.symm i
    let jj : Fin P.length := Fin.cast hP.symm j
    have ee : P.get ii = P.get jj := by
      rw [← getBang_eq_get P ii, ← getBang_eq_get P jj]
      exact hh'
    have ee' := (iso_distinct_nodup P hdist).get_inj_iff.mp ee
    exact Fin.ext (show ii.val = jj.val from congrArg Fin.val ee')
  let p := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨⟨hlen, p, ?_, ?_⟩⟩
  · intro i j
    have e := List.all_eq_true.mp (List.all_eq_true.mp hadjs i.val (List.mem_range.mpr i.isLt))
      j.val (List.mem_range.mpr j.isLt)
    exact beq_iff_eq.mp e
  · intro k hk
    exact beq_iff_eq.mp (List.all_eq_true.mp hpairs k (List.mem_range.mpr hk))

end C8Skeleton

#print axioms C8Skeleton.isomorphic_sound

namespace C8Skeleton

@[simp] theorem length_add (g : Graph) (x y : Nat) : (add g x y).length = g.length := by
  simp [add]

theorem row_add (g : Graph) (x y i : Nat) (hi : i < g.length) :
    (add g x y)[i]! =
      if i == x then g[i]! ||| (2^y)
      else if i == y then g[i]! ||| (2^x)
      else g[i]! := by
  have hia : i < (add g x y).length := by simpa using hi
  have hr : i < (List.range g.length).length := by simpa using hi
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hia,
    List.getElem?_eq_getElem hr, add]

theorem adj_add_true {g : Graph} {x y i j : Nat} (hi : i < g.length)
    (ha : adj (add g x y) i j = true) :
    adj g i j = true ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  unfold adj at ha ⊢
  rw [row_add g x y i hi] at ha
  by_cases hx : i = x
  · have he : (i == x) = true := beq_iff_eq.mpr hx
    rw [he] at ha
    simp only [if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at ha
    rcases ha with hd | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl ⟨hx,(of_decide_eq_true hd).symm⟩)
  · have he : (i == x) = false := by
      cases hb : (i == x)
      · rfl
      · exact False.elim (hx (beq_iff_eq.mp hb))
    rw [he] at ha
    by_cases hy : i = y
    · have heb : (i == y) = true := beq_iff_eq.mpr hy
      rw [heb] at ha
      simp only [Bool.false_eq_true, if_false, if_true, Nat.testBit_or,
        Nat.testBit_two_pow, Bool.or_eq_true] at ha
      rcases ha with hd | hd
      · exact Or.inl hd
      · exact Or.inr (Or.inr ⟨hy,(of_decide_eq_true hd).symm⟩)
    · have heb : (i == y) = false := by
        cases hb : (i == y)
        · rfl
        · exact False.elim (hy (beq_iff_eq.mp hb))
      rw [heb] at ha
      exact Or.inl (by simpa using ha)

theorem row_append_old (g : Graph) (i : Nat) (hi : i < g.length) :
    (g ++ [0,0])[i]! = g[i]! := by
  have h2 : i < (g ++ [0,0]).length := by simp; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_append_left hi]

theorem row_append_zero (g : Graph) (i : Nat) (hi : g.length ≤ i)
    (hj : i < g.length+2) : (g ++ [0,0])[i]! = 0 := by
  have h2 : i < (g ++ [0,0]).length := by simpa using hj
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some, List.getElem_append_right hi]
  have h : i - g.length = 0 ∨ i - g.length = 1 := by omega
  rcases h with h | h
  · simp [h]
  · simp [h]

theorem row_clip (g : Graph) (i : Nat) (hi : i < g.length) :
    (g.map fun r => r % (2^g.length))[i]! = g[i]! % (2^g.length) := by
  have h2 : i < (g.map fun r => r % (2^g.length)).length := by simpa using hi
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

end C8Skeleton

#print axioms C8Skeleton.adj_add_true
#print axioms C8Skeleton.row_append_zero

namespace C8Skeleton

theorem PairIso.same_pair_iff {g h : Graph} (f : PairIso g h) {m : Nat}
    (hlen : g.length = 2*m) (i j : Fin g.length) :
    i.val/2 = j.val/2 ↔ (f.perm i).val/2 = (f.perm j).val/2 := by
  have eq0 (x : Fin g.length) :
      x.val = 2*(x.val/2) ∨ x.val = 2*(x.val/2)+1 := by omega
  have pairAt (k : Nat) (hk : k < m) :
      (f.perm ⟨2*k, by omega⟩).val/2 =
        (f.perm ⟨2*k+1, by omega⟩).val/2 :=
    f.keeps_pairs k (by omega)
  constructor
  · intro hi
    let a : Fin g.length := ⟨2*(i.val/2), by have := i.isLt; omega⟩
    let b : Fin g.length := ⟨2*(i.val/2)+1, by have := i.isLt; omega⟩
    have hab : (f.perm a).val/2 = (f.perm b).val/2 := pairAt _ (by have := i.isLt; omega)
    have hm (u : Fin g.length) (hu : u.val/2 = i.val/2) : u = a ∨ u = b := by
      rcases eq0 u with h | h
      · exact Or.inl (Fin.ext (by simp [a]; omega))
      · exact Or.inr (Fin.ext (by simp [b]; omega))
    have pairValue (u : Fin g.length) (hu : u.val/2 = i.val/2) :
        (f.perm u).val/2 = (f.perm a).val/2 := by
      rcases hm u hu with h | h
      · exact congrArg (fun v : Fin g.length => (f.perm v).val/2) h
      · exact (congrArg (fun v : Fin g.length => (f.perm v).val/2) h).trans hab.symm
    exact (pairValue i rfl).trans (pairValue j hi.symm).symm
  · intro hij
    let a : Fin g.length := ⟨2*(i.val/2), by have := i.isLt; omega⟩
    let b : Fin g.length := ⟨2*(i.val/2)+1, by have := i.isLt; omega⟩
    have hab : (f.perm a).val/2 = (f.perm b).val/2 := pairAt _ (by have := i.isLt; omega)
    have ab : a ≠ b := by
      intro he
      have hv := congrArg Fin.val he
      simp [a,b] at hv
    have nab : (f.perm a).val ≠ (f.perm b).val := by
      intro e
      exact ab (f.perm.injective (Fin.ext e))
    have ei : i = a ∨ i = b := by
      rcases eq0 i with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hj : (f.perm j).val/2 = (f.perm a).val/2 := by
      rcases ei with e | e
      · simpa [e] using hij.symm
      · simpa [e, hab] using hij.symm
    have hj' : (f.perm j).val = (f.perm a).val ∨ (f.perm j).val = (f.perm b).val := by omega
    rcases hj' with e | e
    · rw [f.perm.injective (Fin.ext e)]; change i.val/2 = (2*(i.val/2))/2; omega
    · rw [f.perm.injective (Fin.ext e)]; change i.val/2 = (2*(i.val/2)+1)/2; omega

abbrev InjectiveOnPrefix {V : Type*} (root : Nat → V) (n : Nat) : Prop :=
  ∀ i j, i < n → j < n → root i = root j → i = j

structure Realized {V : Type*} (G : SimpleGraph V) (spoke : Nat → V)
    (m : Nat) (g : Graph) where
  size : g.length = 2*m
  lab : Nat → V
  injective : InjectiveOnPrefix lab g.length
  edge : ∀ i j, i < g.length → j < g.length → adj g i j = true → G.Adj (lab i) (lab j)
  sameSpoke : ∀ k, k < m → ∃ i, i < m ∧
    ((lab (2*k) = spoke (2*i) ∧ lab (2*k+1) = spoke (2*i+1)) ∨
      (lab (2*k) = spoke (2*i+1) ∧ lab (2*k+1) = spoke (2*i)))

theorem Realized.in_range {V : Type*} {G : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g) {k : Nat} (hk : k < g.length) :
    ∃ j, j < g.length ∧ R.lab k = spoke j := by
  have hsize := R.size
  have hq : k/2 < m := by omega
  obtain ⟨i, hi, hp | hp⟩ := R.sameSpoke (k/2) hq
  · have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
    rcases h with h | h
    · exact ⟨2*i, by omega, h ▸ hp.1⟩
    · exact ⟨2*i+1, by omega, h ▸ hp.2⟩
  · have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
    rcases h with h | h
    · exact ⟨2*i+1, by omega, h ▸ hp.1⟩
    · exact ⟨2*i, by omega, h ▸ hp.2⟩

theorem Realized.before_adj {V : Type*} {G H : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g)
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    {k : Nat} (hk : k < m) : H.Adj (R.lab (2*k)) (R.lab (2*k+1)) := by
  obtain ⟨j,hj,hh | hh⟩ := R.sameSpoke k hk
  · rw [hh.1,hh.2]; exact spokeH j hj
  · rw [hh.1,hh.2]; exact (spokeH j hj).symm

end C8Skeleton

#print axioms C8Skeleton.PairIso.same_pair_iff
#print axioms C8Skeleton.Realized.before_adj

namespace C8Skeleton

noncomputable def Realized.insert {V : Type*} {G : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g) (x y : Nat)
    (hxy : G.Adj (R.lab x) (R.lab y)) : Realized G spoke m (add g x y) := by
  refine ⟨by simpa using R.size,R.lab,?_,?_,R.sameSpoke⟩
  · simpa [InjectiveOnPrefix] using R.injective
  · intro i j hi hj edge
    rw [length_add] at hi hj
    rcases adj_add_true hi edge with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact R.edge i j hi hj h
    · exact hxy
    · exact hxy.symm

theorem Realized.admissible {V : Type*} {G : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    admissible g := by
  intro w
  let E : Fin g.length ↪ V :=
    ⟨fun i => R.lab i.val,fun i j h => Fin.ext (R.injective _ _ i.isLt j.isLt h)⟩
  cases hc : cycleWitness g w with
  | false => rfl
  | true =>
    exact False.elim (free (witness_ambient G E
      (fun i j h => R.edge _ _ i.isLt j.isLt h) hc))

def Realized.appendLab {V : Type*} {G : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g) (i : Nat) : V :=
  if i < g.length then R.lab i else spoke i

noncomputable def Realized.append {V : Type*} {G : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g) (inj : InjectiveOnPrefix spoke (2*(m+1)))
    (last : G.Adj (spoke (2*m)) (spoke (2*m+1))) :
    Realized G spoke (m+1) (startFrom g) := by
  have sz := R.size
  have ss : (startFrom g).length = g.length+2 := by simp [startFrom]
  refine ⟨by omega,R.appendLab,?_,?_,?_⟩
  · intro i j hi hj hh
    rw [ss] at hi hj
    by_cases a : i < g.length <;> by_cases b : j < g.length
    · simp only [Realized.appendLab, if_pos a, if_pos b] at hh
      exact R.injective i j a b hh
    · simp only [Realized.appendLab, if_pos a, if_neg b] at hh
      obtain ⟨k,hk,he⟩ := R.in_range a
      rw [he] at hh
      have ee := inj k j (by omega) (by omega) hh
      omega
    · simp only [Realized.appendLab, if_neg a, if_pos b] at hh
      obtain ⟨k,hk,he⟩ := R.in_range b
      rw [he] at hh
      have ee := inj i k (by omega) (by omega) hh
      omega
    · simp only [Realized.appendLab, if_neg a, if_neg b] at hh
      exact inj i j (by omega) (by omega) hh
  · intro i j hi hj he
    let k := g.map fun r => r % (2^g.length)
    have kz : k.length = g.length := by simp [k]
    have hk : i < (k ++ [0,0]).length := by rw [ss] at hi; simp [kz]; omega
    change adj (add (k ++ [0,0]) g.length (g.length+1)) i j = true at he
    rcases adj_add_true hk he with ht | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · by_cases ix : i < g.length
      · have kr := row_append_old k i (by simpa [kz] using ix)
        unfold adj at ht
        rw [kr, show k[i]! = g[i]! % (2^g.length) from row_clip g i ix,
          Nat.testBit_mod_two_pow] at ht
        simp only [Bool.and_eq_true] at ht
        have ja : j < g.length := of_decide_eq_true ht.1
        have ex := R.edge i j ix ja ht.2
        simpa only [Realized.appendLab,if_pos ix,if_pos ja] using ex
      · unfold adj at ht
        rw [row_append_zero k i (by omega) (by rw [ss] at hi; omega)] at ht
        simp at ht
    · have h0 : ¬(2*m < 2*m) := by omega
      have h1 : ¬(2*m+1 < 2*m) := by omega
      simpa only [Realized.appendLab,sz,if_neg h0,if_neg h1] using last
    · have h0 : ¬(2*m < 2*m) := by omega
      have h1 : ¬(2*m+1 < 2*m) := by omega
      simpa only [Realized.appendLab,sz,if_neg h0,if_neg h1] using last.symm
  · intro k hk
    by_cases ho : k < m
    · obtain ⟨i,hi,hs⟩ := R.sameSpoke k ho
      have ha : 2*k < g.length := by omega
      have hb : 2*k+1 < g.length := by omega
      exact ⟨i,by omega,by simpa only [Realized.appendLab,if_pos ha,if_pos hb] using hs⟩
    · have h : k=m := by omega
      subst k
      have ha : ¬2*m < g.length := by omega
      have hb : ¬2*m+1 < g.length := by omega
      exact ⟨m,by omega,Or.inl ⟨by simp [Realized.appendLab,ha],by simp [Realized.appendLab,hb]⟩⟩

end C8Skeleton

namespace C8Skeleton

noncomputable def Realized.relabel {V : Type*} {G : SimpleGraph V} {spoke m g h}
    (R : Realized G spoke m g) (P : PairIso g h) :
    Realized G spoke m h := by
  have hz : h.length = 2*m := P.same_length.symm.trans R.size
  let pre (i : Nat) (hi : i < h.length) : Fin g.length :=
    P.perm.symm ⟨i,by simpa [P.same_length] using hi⟩
  let lab (i : Nat) : V :=
    if hi : i < h.length then R.lab (pre i hi).val else R.lab i
  have lab_at (i : Nat) (hi : i < h.length) : lab i = R.lab (pre i hi).val := by
    simp [lab, hi]
  have pre_back (i : Nat) (hi : i < h.length) : (P.perm (pre i hi)).val = i := by
    simp [pre]
  refine ⟨hz,lab,?_,?_,?_⟩
  · intro i j hi hj hh
    rw [lab_at i hi, lab_at j hj] at hh
    have eq := R.injective _ _ (pre i hi).isLt (pre j hj).isLt hh
    have e : pre i hi = pre j hj := Fin.ext eq
    rw [← pre_back i hi, ← pre_back j hj, e]
  · intro i j hi hj hh
    rw [lab_at i hi, lab_at j hj]
    have eq := P.keeps_edges (pre i hi) (pre j hj)
    rw [pre_back i hi,pre_back j hj] at eq
    exact R.edge _ _ (pre i hi).isLt (pre j hj).isLt (eq.trans hh)
  · intro k hk
    have ha : 2*k < h.length := by omega
    have hb : 2*k+1 < h.length := by omega
    let x := pre (2*k) ha
    let y := pre (2*k+1) hb
    have hx := x.isLt
    have hy := y.isLt
    have hsize := R.size
    have hpair : x.val/2 = y.val/2 := by
      apply (P.same_pair_iff hsize x y).mpr
      change (P.perm (pre (2*k) ha)).val/2 = (P.perm (pre (2*k+1) hb)).val/2
      rw [pre_back _ ha,pre_back _ hb]
      omega
    have hne : x.val ≠ y.val := by
      intro hn
      have he : x=y := Fin.ext hn
      have hv := congrArg (fun u : Fin g.length => (P.perm u).val) he
      change (P.perm (pre (2*k) ha)).val = (P.perm (pre (2*k+1) hb)).val at hv
      rw [pre_back _ ha,pre_back _ hb] at hv
      omega
    have d : x.val/2 < m := by omega
    have xy : (x.val = 2*(x.val/2) ∧ y.val = 2*(x.val/2)+1) ∨
      (x.val = 2*(x.val/2)+1 ∧ y.val = 2*(x.val/2)) := by omega
    obtain ⟨i,hi,hp | hp⟩ := R.sameSpoke (x.val/2) d
    all_goals
      refine ⟨i,hi,?_⟩
      rw [lab_at _ ha,lab_at _ hb]
      change (R.lab x.val = spoke (2*i) ∧ R.lab y.val = spoke (2*i+1)) ∨
        (R.lab x.val = spoke (2*i+1) ∧ R.lab y.val = spoke (2*i))
    · rcases xy with ⟨ex,ey⟩ | ⟨ex,ey⟩
      · exact Or.inl ⟨by simpa only [← ex] using hp.1,by simpa only [← ey] using hp.2⟩
      · exact Or.inr ⟨by simpa only [← ex] using hp.2,by simpa only [← ey] using hp.1⟩
    · rcases xy with ⟨ex,ey⟩ | ⟨ex,ey⟩
      · exact Or.inr ⟨by simpa only [← ex] using hp.1,by simpa only [← ey] using hp.2⟩
      · exact Or.inl ⟨by simpa only [← ex] using hp.2,by simpa only [← ey] using hp.1⟩

end C8Skeleton

#print axioms C8Skeleton.Realized.relabel

namespace C8Skeleton

def StrongEdges {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, H.Adj x y → H.Adj u v →
    x = u ∨ x = v ∨ y = u ∨ y = v ∨ G.Adj x u ∨ G.Adj x v ∨ G.Adj y u ∨ G.Adj y v

theorem Realized.bridge_choice {V : Type*} {G H : SimpleGraph V} {spoke m g}
    (R : Realized G spoke m g) (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (strong : StrongEdges G H) {p : Nat} (hp : p+1 < m) :
    ∃ c : Fin 4, G.Adj (R.lab (2*p+c.val/2)) (R.lab (2*m-2+c.val%2)) := by
  have sm := R.size
  have old := R.before_adj spokeH (k:=p) (by omega)
  have last := R.before_adj spokeH (k:=m-1) (by omega)
  have l0 : 2*(m-1)=2*m-2 := by omega
  have l1 : 2*(m-1)+1=2*m-2+1 := by omega
  rw [l1,l0] at last
  have ne (x y : Nat) (hx : x < g.length) (hy : y < g.length) (hxy : x≠y) :
      R.lab x ≠ R.lab y := fun h => hxy (R.injective x y hx hy h)
  rcases strong old last with h | h | h | h | h | h | h | h
  · exact (ne _ _ (by omega) (by omega) (by omega) h).elim
  · exact (ne _ _ (by omega) (by omega) (by omega) h).elim
  · exact (ne _ _ (by omega) (by omega) (by omega) h).elim
  · exact (ne _ _ (by omega) (by omega) (by omega) h).elim
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

theorem Realized.completes {V : Type*} {G H : SimpleGraph V} {spoke m}
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (r p : Nat) (g : Graph) (hp : p+1+r=m) (R : Realized G spoke m g) :
    ∃ h, Extension m p g h ∧ Nonempty (Realized G spoke m h) := by
  induction r generalizing p g with
  | zero =>
    exact ⟨g, .done (by omega) (R.admissible free), ⟨R⟩⟩
  | succ r ih =>
    have ho : p+1 < m := by omega
    obtain ⟨c,Hc⟩ := R.bridge_choice spokeH strong ho
    have X : Realized G spoke m (child m p g c) :=
      R.insert (2*p+c.val/2) (2*m-2+c.val%2) Hc
    obtain ⟨h,Eh,Rh⟩ := ih (p+1) (child m p g c) (by omega) X
    exact ⟨h, .push ho (R.admissible free) c Eh,Rh⟩

theorem nextStage {V : Type*} {G H : SimpleGraph V} {spoke m g bank}
    (R : Realized G spoke m g)
    (inj : InjectiveOnPrefix spoke (2*(m+1)))
    (spokeH : ∀ j, j < m+1 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (cv : Covers (m+1) bank 0 (startFrom g)) :
    ∃ i : Fin bank.length, Nonempty (Realized G spoke (m+1) bank[i.val]!) := by
  let initial := R.append inj (sub (spokeH m (by omega)))
  obtain ⟨h, ex, ⟨rh⟩⟩ := initial.completes spokeH strong free m 0 (startFrom g) (by omega)
  obtain ⟨j,perm,hj,his⟩ := cv.complete ex
  obtain ⟨E⟩ := isomorphic_sound his
  exact ⟨⟨j,hj⟩,⟨rh.relabel E⟩⟩

end C8Skeleton

namespace C8Skeleton

noncomputable def startOne {V : Type*} {G : SimpleGraph V} (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 2) (e : G.Adj (spoke 0) (spoke 1)) :
    Realized G spoke 1 (bank1[0]!) := by
  refine ⟨by decide,spoke,?_,?_,?_⟩
  · simpa [bank1] using inj
  · intro i j hi hj h
    have hi' : i=0 ∨ i=1 := by change i<2 at hi; omega
    have hj' : j=0 ∨ j=1 := by change j<2 at hj; omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rw [show adj bank1[0]! 0 0 = false by decide] at h
      contradiction
    · exact e
    · exact e.symm
    · rw [show adj bank1[0]! 1 1 = false by decide] at h
      contradiction
  · intro k hk
    have e : k=0 := by omega
    subst k
    exact ⟨0,by decide,Or.inl ⟨rfl,rfl⟩⟩

theorem actual_scaffold {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 14)
    (spokeH : ∀ j, j < 7 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ c l : Fin 7 → V,
      Function.Injective c ∧ Function.Injective l ∧
      (∀ i j, c i ≠ l j) ∧
      (∀ i j, i ≠ j → G.Adj (c i) (c j)) ∧
      (∀ i, H.Adj (c i) (l i)) := by
  have injTo (k : Nat) (hk : k ≤ 7) : InjectiveOnPrefix spoke (2*k) :=
    fun i j hi hj h => inj i j (by omega) (by omega) h
  have hTo (k : Nat) (hk : k ≤ 7) :
      ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
    fun j hj => spokeH j (by omega)
  let r1 := startOne spoke (injTo 1 (by decide)) (sub (spokeH 0 (by decide)))
  obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by decide)) (hTo 2 (by decide)) sub strong free
    (stage_2 ⟨0,by decide⟩)
  obtain ⟨i3,⟨r3⟩⟩ := nextStage r2 (injTo 3 (by decide)) (hTo 3 (by decide)) sub strong free (stage_3 i2)
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by decide)) (hTo 4 (by decide)) sub strong free (stage_4 i3)
  obtain ⟨i5,⟨r5⟩⟩ := nextStage r4 (injTo 5 (by decide)) (hTo 5 (by decide)) sub strong free (stage_5 i4)
  obtain ⟨i6,⟨r6⟩⟩ := nextStage r5 (injTo 6 (by decide)) (hTo 6 (by decide)) sub strong free (stage_6 i5)
  obtain ⟨i7,⟨r7⟩⟩ := nextStage r6 (injTo 7 (by decide)) (hTo 7 (by decide)) sub strong free (stage_7 i6)
  have hi : i7.val < 1 := i7.isLt
  have iz : i7.val=0 := by omega
  have r : Realized G spoke 7 bank7[0]! := by simpa only [iz] using r7
  let c (i : Fin 7) := r.lab (2*i.val)
  let l (i : Fin 7) := r.lab (2*i.val+1)
  have rs := r.size
  refine ⟨c,l,?_,?_,?_,?_,?_⟩
  · intro i j e
    have eq := r.injective _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) e
    exact Fin.ext (by omega)
  · intro i j e
    have eq := r.injective _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) e
    exact Fin.ext (by omega)
  · intro i j e
    have eq := r.injective _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) e
    omega
  · have checked : ∀ i j : Fin 7, i ≠ j →
        adj bank7[0]! (2*i.val) (2*j.val) = true := by decide
    intro i j e
    exact r.edge _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) (checked i j e)
  · intro i
    exact r.before_adj spokeH i.isLt

end C8Skeleton

#print axioms C8Skeleton.actual_scaffold

set_option linter.unusedSectionVars false

open Finset

namespace Hairy7Rigid

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj]
variable (c l : Fin 7 ↪ V)

def Core (v : V) : Prop := ∃ i, v = c i

theorem neighbors (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7) (i : Fin 7) :
    ∀ x, G.Adj (c i) x → x = l i ∨ ∃ j, j ≠ i ∧ x = c j := by
  let K := ((univ : Finset (Fin 7)).erase i).map c
  let B := insert (l i) K
  have hn : l i ∉ K := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    exact (sep j i) eq
  have hcard : B.card = 7 := by
    dsimp [B, K]
    rw [card_insert_of_notMem hn, card_map, card_erase_of_mem (mem_univ i)]
    simp
  have hsub : B ⊆ G.neighborFinset (c i) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (G.mem_neighborFinset _ _).mpr (spoke i)
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact (G.mem_neighborFinset _ _).mpr (clique i j (ne_of_mem_erase hj).symm)
  have hEq : B = G.neighborFinset (c i) := by
    exact eq_of_subset_of_card_le hsub (by simpa [hcard] using cap i)
  intro x hx
  have hh : x ∈ B := hEq ▸ (G.mem_neighborFinset _ _).mpr hx
  rcases mem_insert.mp hh with h | h
  · exact Or.inl h
  · obtain ⟨j, hj, rfl⟩ := mem_map.mp h
    exact Or.inr ⟨j, ne_of_mem_erase hj, rfl⟩

theorem edge_shape (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (cover : ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y) :
    ∀ ⦃x y⦄, H.Adj x y →
      (∃ i j, i ≠ j ∧ x = c i ∧ y = c j) ∨
      (∃ i, x = c i ∧ y = l i) ∨
      (∃ i, x = l i ∧ y = c i) := by
  intro x y h
  rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rcases neighbors G c l sep clique spoke cap i y (hHG h) with hh | ⟨j,hj,hh⟩
    · exact Or.inr (Or.inl ⟨i,rfl,hh⟩)
    · exact Or.inl ⟨i,j,hj.symm,rfl,hh⟩
  · rcases neighbors G c l sep clique spoke cap i x (hHG h).symm with hh | ⟨j,hj,hh⟩
    · exact Or.inr (Or.inr ⟨i,hh,rfl⟩)
    · exact Or.inl ⟨j,i,hj,hh,rfl⟩

#print axioms neighbors
#print axioms edge_shape

def Strong (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v

theorem cover_of_leaf_bound (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v)
    (leafBound : ∀ ⦃x⦄, ¬ Core c x → ∀ i j, G.Adj x (l i) → G.Adj x (l j) → i = j) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let same (z : V) := (univ : Finset (Fin 7)).filter fun i => z = l i
  let sees (z : V) := (univ : Finset (Fin 7)).filter fun i => G.Adj z (l i)
  have hsame (z : V) : (same z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact l.injective ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hsees (z : V) (hz : ¬ Core c z) : (sees z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact leafBound hz i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have endpoint (z : V) (hz : ¬ Core c z) (i : Fin 7) (hzi : G.Adj z (c i)) :
      z = l i := by
    rcases neighbors G c l sep clique (fun i => hHG (spoke i)) cap i z hzi.symm with hh | ⟨j, _, hj⟩
    · exact hh
    · exact (hz ⟨j,hj⟩).elim
  have hs : (univ : Finset (Fin 7)) ⊆ (same x ∪ sees x) ∪ (same y ∪ sees y) := by
    intro i _
    have hs := strong h (spoke i)
    simp only [mem_union, same, sees, mem_filter, mem_univ, true_and]
    rcases hs with hi | hi | hi | hi | hi | hi | hi | hi
    · exact (hx ⟨i,hi⟩).elim
    · exact Or.inl (Or.inl hi)
    · exact (hy ⟨i,hi⟩).elim
    · exact Or.inr (Or.inl hi)
    · exact Or.inl (Or.inl (endpoint x hx i hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl (endpoint y hy i hi))
    · exact Or.inr (Or.inr hi)
  have htot := card_le_card hs
  have hi := card_union_le (same x ∪ sees x) (same y ∪ sees y)
  have hj := card_union_le (same x) (sees x)
  have hk := card_union_le (same y) (sees y)
  have h1 := hsame x
  have h2 := hsame y
  have h3 := hsees x hx
  have h4 := hsees y hy
  rw [card_univ, Fintype.card_fin] at htot
  omega

#print axioms cover_of_leaf_bound

theorem core_perm (i j : Fin 7) (h : i ≠ j) :
    ∃ p : Fin 7 ≃ Fin 7, p 0 = i ∧ p 4 = j := by
  let a := Equiv.swap (0 : Fin 7) i
  let k := a.symm j
  have ha : a 0 = i := Equiv.swap_apply_left 0 i
  have hk : k ≠ 0 := by
    intro hh
    have hj : j = a 0 := by change a.symm j = 0 at hh; simpa using congrArg a hh
    exact h (ha.symm.trans hj.symm)
  have h40 : (0 : Fin 7) ≠ 4 := by decide
  refine ⟨(Equiv.swap 4 k).trans a, ?_, ?_⟩
  · change a (Equiv.swap 4 k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne h40 hk.symm, ha]
  · change a (Equiv.swap 4 k 4) = j
    rw [Equiv.swap_apply_left]
    exact a.apply_symm_apply j

theorem ambient_cycle (v : Fin 8 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

theorem sees_one_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (l i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0,h4⟩ := core_perm i j h
  let v : Fin 8 → V := ![x, l i, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), l j]
  have neq (k t : Fin 7) (hkt : k ≠ t) : c (p k) ≠ c (p t) := by
    intro he
    exact hkt (p.injective (c.injective he))
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxi : x ≠ l i := hi.ne
  have hxj : x ≠ l j := hj.ne
  have hl : l i ≠ l j := fun e => h (l.injective e)
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, hxi, hxj, hl, Ne.symm hxi, Ne.symm hxj, Ne.symm hl, nox, sep,
        fun k m => (sep k m).symm, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · exact hi
  · simpa [v, h0] using (spoke i).symm
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · simpa [v, h4] using spoke j
  · exact hj.symm

#print axioms sees_one_leaf

theorem cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (cap : ∀ i, G.degree (c i) ≤ 7)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y :=
  cover_of_leaf_bound G H c l hHG sep clique spoke cap strong
    (fun {_} => sees_one_leaf G c l sep clique (fun i => hHG (spoke i)) free)

#print axioms cover

theorem core_perm_at (i j t : Fin 7) (h : i ≠ j) (ht : t ≠ 0) :
    ∃ p : Fin 7 ≃ Fin 7, p 0 = i ∧ p t = j := by
  let a := Equiv.swap (0 : Fin 7) i
  let k := a.symm j
  have ha : a 0 = i := Equiv.swap_apply_left 0 i
  have hk : k ≠ 0 := by
    intro hh
    have hj : j = a 0 := by change a.symm j = 0 at hh; simpa using congrArg a hh
    exact h (ha.symm.trans hj.symm)
  refine ⟨(Equiv.swap t k).trans a, ?_, ?_⟩
  · change a (Equiv.swap t k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne ht.symm hk.symm, ha]
  · change a (Equiv.swap t k t) = j
    rw [Equiv.swap_apply_left]
    exact a.apply_symm_apply j

theorem two_cores (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (c i)) (hj : G.Adj x (c j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 6 h (by decide)
  let v : Fin 8 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), c (p 5), c (p 6)]
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · exact adjP 4 5 (by decide)
  · exact adjP 5 6 (by decide)
  · simpa [v, ht] using hj.symm

theorem core_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : G.Adj x (c i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 5 h (by decide)
  let v : Fin 8 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4), c (p 5), l j]
  have nox (k : Fin 7) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxj : x ≠ l j := hj.ne
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, hxj, Ne.symm hxj, sep, fun k m => (sep k m).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 7) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · exact adjP 4 5 (by decide)
  · simpa [v, ht] using spoke j
  · exact hj.symm

def Meets (x : V) (i : Fin 7) : Prop := G.Adj x (c i) ∨ G.Adj x (l i)

theorem at_most_one_pair (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    {x : V} (hx : ¬ Core c x) (i j : Fin 7)
    (hi : Meets G c l x i) (hj : Meets G c l x j) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact two_cores G c l sep clique spoke free hx i j hi hj
  · exact core_leaf G c l sep clique spoke free hx i j hi hj
  · exact (core_leaf G c l sep clique spoke free hx j i hj hi).symm
  · exact sees_one_leaf G c l sep clique spoke free hx i j hi hj

theorem unbounded_cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let C (z : V) := (univ : Finset (Fin 7)).filter (Meets G c l z)
  have cardC (z : V) (hz : ¬ Core c z) : (C z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact at_most_one_pair G c l sep clique (fun i => hHG (spoke i)) free hz i j
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hits : (univ : Finset (Fin 7)) ⊆ C x ∪ C y := by
    intro i _
    have hs := strong h (spoke i)
    simp only [mem_union, C, mem_filter, mem_univ, true_and]
    rcases hs with hi | hi | hi | hi | hi | hi | hi | hi
    · exact (hx ⟨i,hi⟩).elim
    · exact Or.inl (Or.inl (hi ▸ (hHG (spoke i)).symm))
    · exact (hy ⟨i,hi⟩).elim
    · exact Or.inr (Or.inl (hi ▸ (hHG (spoke i)).symm))
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hsize := card_le_card hits
  rw [card_univ, Fintype.card_fin] at hsize
  have hlim := card_union_le (C x) (C y)
  have hcx := cardC x hx
  have hcy := cardC y hy
  omega

#print axioms at_most_one_pair
#print axioms unbounded_cover

end Hairy7Rigid

namespace C8Skeleton

theorem vertex_cover_blocks_matching {V : Type} {k m : Nat}
    (core : Fin k → V) (endpoint : Fin m → Bool → V)
    (distinct : Function.Injective (fun z : Fin m × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin m, ∃ b : Bool, ∃ j : Fin k, endpoint i b = core j) :
    m ≤ k := by
  classical
  choose side row h using covers
  have inj : Function.Injective row := by
    intro a b hh
    have E : endpoint a (side a) = endpoint b (side b) := by rw [h a, h b, hh]
    have hpair : (a, side a) = (b, side b) := distinct E
    exact congrArg Prod.fst hpair
  simpa using Fintype.card_le_of_injective row inj

theorem seven_cover_blocks_eight {V : Type}
    (core : Fin 7 → V) (endpoint : Fin 8 → Bool → V)
    (distinct : Function.Injective (fun z : Fin 8 × Bool => endpoint z.1 z.2))
    (covers : ∀ i : Fin 8, ∃ b : Bool, ∃ j : Fin 7, endpoint i b = core j) :
    False := by
  have h := vertex_cover_blocks_matching core endpoint distinct covers
  norm_num at h

end C8Skeleton

#print axioms C8Skeleton.vertex_cover_blocks_matching
#print axioms C8Skeleton.seven_cover_blocks_eight

namespace C8Skeleton

theorem no_strong_matching_eight {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (endpoint : Fin 8 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 8 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true)) : False := by
  let pair (i : Nat) : Fin 8 × Bool :=
    (⟨(i/2)%8,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 14 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 8 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%8 = (j/2)%8 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<8),Nat.mod_eq_of_lt (by omega : j/2<8)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 7) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt (by omega : j < 8)] using hedge ⟨j,by omega⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 7 ↪ V := ⟨c,ci⟩
  let le : Fin 7 ↪ V := ⟨l,li⟩
  have cv := Hairy7Rigid.unbounded_cover G H ce le sub sep cl spoke free strong
  apply seven_cover_blocks_eight c endpoint disjoint
  intro i
  rcases cv (hedge i) with h | h
  · obtain ⟨j,h⟩ := h
    exact ⟨false,j,h⟩
  · obtain ⟨j,h⟩ := h
    exact ⟨true,j,h⟩

end C8Skeleton

#print axioms C8Skeleton.no_strong_matching_eight


namespace C8CoreCount
open Finset

/-- A seven-clique covering all edges of H yields the sharp C8 bound by counting
incident ambient edges, without requiring the seven-clique edges in H. -/
theorem card_edges_le {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 7 ↪ V) (Δ : ℕ)
    (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (hd : 6 ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = c i) ∨ (∃ i, y = c i)) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  classical
  let internal := ((univ : Finset (Fin 7)).product univ).filter fun ij => ij.1 < ij.2
  have h21 : internal.card = 21 := by decide
  let EI : Finset (Sym2 V) := internal.image fun ij => s(c ij.1, c ij.2)
  have cardI : EI.card ≤ 21 := Finset.card_image_le.trans_eq h21
  let outside (i : Fin 7) :=
    (G.neighborFinset (c i)).filter fun x => ¬ ∃ j, x = c j
  have countOutside (i : Fin 7) : (outside i).card ≤ Δ - 6 := by
    let inside := (G.neighborFinset (c i)).filter fun x => ∃ j, x = c j
    let K := ((univ : Finset (Fin 7)).erase i).map c
    have Kcard : K.card = 6 := by
      rw [show K = ((univ : Finset (Fin 7)).erase i).map c from rfl,
        card_map, card_erase_of_mem (mem_univ i)]
      simp
    have Ksub : K ⊆ inside := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (clique i j (ne_of_mem_erase hj).symm), ⟨j, rfl⟩⟩
    have hlow := card_le_card Ksub
    rw [Kcard] at hlow
    have hsum : inside.card + (outside i).card = G.degree (c i) :=
      card_filter_add_card_filter_not (fun x : V => ∃ j, x = c j)
    have hcap := cap i
    omega
  let Q := (univ : Finset (Fin 7)).sigma outside
  let EO : Finset (Sym2 V) := Q.image fun t => s(c t.1, t.2)
  have cardO : EO.card ≤ 7 * (Δ - 6) := by
    apply Finset.card_image_le.trans
    rw [show Q = (univ : Finset (Fin 7)).sigma outside from rfl, card_sigma]
    calc
      _ ≤ ∑ _i : Fin 7, (Δ - 6) := Finset.sum_le_sum fun i _ => countOutside i
      _ = _ := by simp
  have dist (x : V) (i : Fin 7) (hx : ¬ ∃ j, x = c j)
      (h : G.Adj (c i) x) : s(c i,x) ∈ EO := by
    exact mem_image.mpr ⟨⟨i,x⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hx⟩⟩, rfl⟩
  have both (i j : Fin 7) (h : G.Adj (c i) (c j)) : s(c i,c j) ∈ EI := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hlt⟩, rfl⟩
    · exact (h.ne rfl).elim
    · rw [Sym2.eq_swap]
      exact mem_image.mpr ⟨(j,i), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hgt⟩, rfl⟩
  have subset : H.edgeFinset ⊆ EI ∪ EO := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · by_cases hy : ∃ j, y = c j
        · obtain ⟨j,rfl⟩ := hy
          exact mem_union.mpr (Or.inl (both i j (sub h)))
        · exact mem_union.mpr (Or.inr (dist y i hy (sub h)))
      · by_cases hx : ∃ j, x = c j
        · obtain ⟨j,rfl⟩ := hx
          exact mem_union.mpr (Or.inl (both j i (sub h)))
        · rw [Sym2.eq_swap]
          exact mem_union.mpr (Or.inr (dist x i hx (sub h).symm))
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le EI EO
  omega

#print axioms card_edges_le
end C8CoreCount

namespace C8Skeleton

theorem card_edges_le_of_matching_seven {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (endpoint : Fin 7 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 7 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true))
    (Δ : ℕ) (hd : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  let pair (i : Nat) : Fin 7 × Bool :=
    (⟨(i/2)%7,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 14 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 7 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%7 = (j/2)%7 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<7),Nat.mod_eq_of_lt (by omega : j/2<7)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 7) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt hj] using hedge ⟨j,hj⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 7 ↪ V := ⟨c,ci⟩
  let le : Fin 7 ↪ V := ⟨l,li⟩
  have cv := Hairy7Rigid.unbounded_cover G H ce le sub sep cl spoke free strong
  exact C8CoreCount.card_edges_le G H ce Δ sub cl (fun i => cap (ce i)) hd
    (by intro x y h; exact cv h)

#print axioms card_edges_le_of_matching_seven
end C8Skeleton
namespace C8Skeleton

abbrev EdgeIndex := Nat × Nat

def addEdge (g : Graph) (e : EdgeIndex) : Graph := add g e.1 e.2

/-- A sequence of choices forming a C8-free support completion. At each
present choice the new prefix is C8-free; later this follows from being an
actual subgraph of the final ambient support. -/
inductive Completion : Graph → List EdgeIndex → Graph → Prop
  | endHere (g : Graph) : Completion g [] g
  | skip {g es h} (e : EdgeIndex) (rest : Completion g es h) :
      Completion g (e :: es) h
  | take {g es h} (e : EdgeIndex) (free : admissible (addEdge g e))
      (rest : Completion (addEdge g e) es h) : Completion g (e :: es) h

inductive CompletionCert
  | leaf (index perm : Nat)
  | cycleCut (cycle : Nat) (absent : CompletionCert)
  | split (absent present : CompletionCert)

def CompletionCert.check (bank : List Graph) (g : Graph) (es : List EdgeIndex)
    (cert : CompletionCert) : Bool :=
  match cert, es with
  | .leaf idx perm, [] =>
      decide (idx < bank.length) && isomorphic g bank[idx]! perm
  | .cycleCut w absent, e :: tail =>
      cycleWitness (addEdge g e) w && absent.check bank g tail
  | .split absent present, e :: tail =>
      absent.check bank g tail && present.check bank (addEdge g e) tail
  | _, _ => false

theorem CompletionCert.sound {bank g es h} (cert : CompletionCert)
    (checked : cert.check bank g es = true) (comp : Completion g es h) :
    ∃ idx perm, idx < bank.length ∧ isomorphic h bank[idx]! perm = true := by
  induction comp generalizing cert with
  | endHere g =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf idx perm => exact ⟨idx, perm, of_decide_eq_true checked.1, checked.2⟩
    all_goals contradiction
  | @skip g es h e tail ih =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf => contradiction
    case cycleCut w c => exact ih c checked.2
    case split c d => exact ih c checked.1
  | @take g es h e free tail ih =>
    cases cert <;> simp only [CompletionCert.check, Bool.and_eq_true] at checked
    case leaf => contradiction
    case cycleCut w c =>
      have C := checked.1
      rw [free w] at C
      contradiction
    case split c d => exact ih d checked.2

#print axioms CompletionCert.sound

end C8Skeleton

namespace C8Skeleton

@[simp] theorem addEdge_len (g : Graph) (e : EdgeIndex) :
    (addEdge g e).length = g.length := by
  simp [addEdge, add]

theorem remains_after_add {g : Graph} {e : EdgeIndex} {i j : Nat}
    (hi : i < g.length) (old : adj g i j = true) :
    adj (addEdge g e) i j = true := by
  unfold addEdge
  unfold adj at *
  rw [row_add _ _ _ _ hi]
  split
  · rw [Nat.testBit_or, old] <;> rfl
  · split
    · rw [Nat.testBit_or, old] <;> rfl
    · exact old

theorem add_hits {g : Graph} {i j : Nat} (hi : i < g.length) :
    adj (addEdge g (i,j)) i j = true := by
  unfold addEdge adj
  rw [row_add _ _ _ _ hi]
  simp [Nat.testBit_or, Nat.testBit_two_pow]

theorem add_hit_reverse {g : Graph} {i j : Nat} (hj : j < g.length) :
    adj (addEdge g (i,j)) j i = true := by
  by_cases same : i = j
  · subst j
    exact add_hits hj
  unfold addEdge adj
  rw [row_add _ _ _ _ hj]
  have hs : (j == i) = false := by simp [Ne.symm same]
  simp [hs, Nat.testBit_or, Nat.testBit_two_pow]

def AmbientBits {V : Type*} (G : SimpleGraph V) (v : Nat → V) (n : Nat)
    (g : Graph) : Prop :=
  g.length = n ∧
  ∀ i j, i < n → j < n → adj g i j = true → G.Adj (v i) (v j)

theorem AmbientBits.extend {V : Type*} {G : SimpleGraph V} {v : Nat → V} {n g}
    (hg : AmbientBits G v n g) (e : EdgeIndex) (he : G.Adj (v e.1) (v e.2)) :
    AmbientBits G v n (addEdge g e) := by
  refine ⟨(addEdge_len _ _).trans hg.1, ?_⟩
  intro i j hi hj h
  have hi' : i < g.length := by simpa [hg.1] using hi
  rcases adj_add_true hi' h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg.2 i j hi hj h
  · exact he
  · exact he.symm

theorem AmbientBits.cycle_free {V : Type*} {G : SimpleGraph V} {v : Nat → V} {n g}
    (hg : AmbientBits G v n g) (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    admissible g := by
  intro w
  by_cases h : cycleWitness g w = true
  · exfalso
    let lab : Fin g.length ↪ V := ⟨fun i => v i.val,
      by intro i j h; exact Fin.ext (inj i.val j.val (by simpa [hg.1] using i.isLt) (by simpa [hg.1] using j.isLt) h)⟩
    apply free (witness_ambient G lab ?_ h)
    intro i j e
    exact hg.2 i.val j.val (by simpa [hg.1] using i.isLt) (by simpa [hg.1] using j.isLt) e
  · cases c : cycleWitness g w <;> simp_all

#print axioms AmbientBits.extend
#print axioms AmbientBits.cycle_free

end C8Skeleton

namespace C8Skeleton

theorem Completion.from_ambient {V : Type*} {G : SimpleGraph V} {v : Nat → V}
    {n} (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (g : Graph) (es : List EdgeIndex) (hg : AmbientBits G v n g) :
    ∃ r, Completion g es r ∧ AmbientBits G v n r ∧
      (∀ i j, i < n → j < n → adj g i j = true → adj r i j = true) ∧
      (∀ i j, i < n → j < n → ((i,j) ∈ es ∨ (j,i) ∈ es) →
        G.Adj (v i) (v j) → adj r i j = true) := by
  classical
  induction es generalizing g with
  | nil =>
    refine ⟨g, .endHere g, hg, fun _ _ _ _ h => h, ?_⟩
    intro i j hi hj h
    simp at h
  | cons e es ih =>
    by_cases he : G.Adj (v e.1) (v e.2)
    · have hnew := hg.extend e he
      obtain ⟨r, cr, hr, keeps, picks⟩ := ih (addEdge g e) hnew
      refine ⟨r, .take e (hnew.cycle_free inj free) cr, hr, ?_, ?_⟩
      · intro i j hi hj h
        exact keeps i j hi hj (remains_after_add (by simpa [hg.1] using hi) h)
      · intro i j hi hj hm ha
        simp only [List.mem_cons] at hm
        rcases hm with (h | h) | (h | h)
        · apply keeps i j hi hj
          rw [← h]
          exact add_hits (by simpa [hg.1] using hi)
        · exact picks i j hi hj (Or.inl h) ha
        · apply keeps i j hi hj
          rw [← h]
          exact add_hit_reverse (by simpa [hg.1] using hi)
        · exact picks i j hi hj (Or.inr h) ha
    · obtain ⟨r, cr, hr, keeps, picks⟩ := ih g hg
      refine ⟨r, .skip e cr, hr, keeps, ?_⟩
      intro i j hi hj hm ha
      simp only [List.mem_cons] at hm
      rcases hm with (h | h) | (h | h)
      · exfalso
        apply he
        rw [← h]
        exact ha
      · exact picks i j hi hj (Or.inl h) ha
      · exfalso
        apply he
        rw [← h]
        exact ha.symm
      · exact picks i j hi hj (Or.inr h) ha

theorem CompletionCert.covers_ambient {V : Type*} {G : SimpleGraph V}
    {v : Nat → V} {n : Nat} {g : Graph} {es : List EdgeIndex} {bank : List Graph}
    (hg : AmbientBits G v n g) (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (listing : ∀ i j, i < n → j < n → i ≠ j →
      (adj g i j = true ∨ (i,j) ∈ es ∨ (j,i) ∈ es))
    (cert : CompletionCert) (checked : cert.check bank g es = true) :
    ∃ r, r.length = n ∧
      (∀ i j, i < n → j < n → (adj r i j = true ↔ G.Adj (v i) (v j))) ∧
      ∃ idx perm, idx < bank.length ∧ isomorphic r bank[idx]! perm = true := by
  obtain ⟨r, cr, hr, keeps, picks⟩ := Completion.from_ambient inj free g es hg
  refine ⟨r, hr.1, ?_, cert.sound checked cr⟩
  intro i j hi hj
  refine ⟨hr.2 i j hi hj, ?_⟩
  intro h
  have ne : i ≠ j := fun e => h.ne (congrArg v e)
  rcases listing i j hi hj ne with hp | hp
  · exact keeps i j hi hj hp
  · exact picks i j hi hj hp h

#print axioms Completion.from_ambient
#print axioms CompletionCert.covers_ambient

end C8Skeleton

namespace C8Skeleton

def middleBank (m : Nat) : List Graph :=
  if m = 4 then bank4 else if m = 5 then bank5 else bank6

theorem middle_realized_bank {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (m : Nat) (lo : 4 ≤ m) (hi : m ≤ 6)
    (inj : InjectiveOnPrefix spoke (2*m))
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ i : Fin (middleBank m).length, Nonempty (Realized G spoke m (middleBank m)[i.val]!) := by
  have injTo (k : Nat) (hk : k ≤ m) : InjectiveOnPrefix spoke (2*k) :=
    fun i j hi hj h => inj i j (by omega) (by omega) h
  have hTo (k : Nat) (hk : k ≤ m) :
      ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
    fun j hj => spokeH j (by omega)
  let r1 := startOne spoke (injTo 1 (by omega)) (sub (spokeH 0 (by omega)))
  obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by omega)) (hTo 2 (by omega)) sub strong free
    (stage_2 ⟨0,by decide⟩)
  obtain ⟨i3,⟨r3⟩⟩ := nextStage r2 (injTo 3 (by omega)) (hTo 3 (by omega)) sub strong free (stage_3 i2)
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by omega)) (hTo 4 (by omega)) sub strong free (stage_4 i3)
  by_cases hm4 : m = 4
  · subst m
    simpa [middleBank] using
      (show ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) from ⟨i4,⟨r4⟩⟩)
  obtain ⟨i5,⟨r5⟩⟩ := nextStage r4 (injTo 5 (by omega)) (hTo 5 (by omega)) sub strong free (stage_5 i4)
  by_cases hm5 : m = 5
  · subst m
    simpa [middleBank] using
      (show ∃ i : Fin bank5.length, Nonempty (Realized G spoke 5 bank5[i.val]!) from ⟨i5,⟨r5⟩⟩)
  obtain ⟨i6,⟨r6⟩⟩ := nextStage r5 (injTo 6 (by omega)) (hTo 6 (by omega)) sub strong free (stage_6 i5)
  have hm6 : m = 6 := by omega
  subst m
  simpa [middleBank] using
    (show ∃ i : Fin bank6.length, Nonempty (Realized G spoke 6 bank6[i.val]!) from ⟨i6,⟨r6⟩⟩)

#print axioms middle_realized_bank

end C8Skeleton

namespace C8Skeleton

def missingEdges (g : Graph) : List EdgeIndex :=
  (List.range g.length).flatMap fun i =>
    (List.range g.length).filterMap fun j =>
      if i < j ∧ adj g i j = false then some (i,j) else none

theorem missingEdges_listed {g : Graph}
    (symmetric : ∀ i j, i < g.length → j < g.length → adj g i j = adj g j i)
    (i j : Nat) (hi : i < g.length) (hj : j < g.length) (hne : i ≠ j) :
    adj g i j = true ∨ (i,j) ∈ missingEdges g ∨ (j,i) ∈ missingEdges g := by
  have put (a b : Nat) (ha : a < g.length) (hb : b < g.length) (ord : a < b)
      (no : adj g a b = false) : (a,b) ∈ missingEdges g := by
    unfold missingEdges
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr ha,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨b,List.mem_range.mpr hb,by simp [ord,no]⟩
  cases h : adj g i j with
  | true => exact Or.inl rfl
  | false =>
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inr (Or.inl (put i j hi hj hij h))
    · exact Or.inr (Or.inr (put j i hj hi hji ((symmetric i j hi hj).symm.trans h)))

#print axioms missingEdges_listed
end C8Skeleton

namespace C8Skeleton

/-- A zero marks a fork; a positive nonterminal word encodes a cycle plus
one. At depth zero a word stores a 12-bit chart index and a relabeling. -/
def unpackCompletion : Nat → List Nat → Option (CompletionCert × List Nat)
  | 0, word :: tail => some (.leaf (word % 4096) (word / 4096), tail)
  | d+1, word :: tail => do
    let (absent, rest) ← unpackCompletion d tail
    if word = 0 then
      let (present, rest') ← unpackCompletion d rest
      return (.split absent present, rest')
    else
      return (.cycleCut (word-1) absent, rest)
  | _, [] => none

def acceptPacked (bank : List Graph) (seed : Graph) (words : List Nat) : Bool :=
  let es := missingEdges seed
  match unpackCompletion es.length words with
  | some (cert, []) => cert.check bank seed es
  | _ => false

theorem acceptPacked_ok {bank : List Graph} {seed : Graph} {words : List Nat}
    (hc : acceptPacked bank seed words = true) :
    ∃ cert : CompletionCert, cert.check bank seed (missingEdges seed) = true := by
  unfold acceptPacked at hc
  cases h : unpackCompletion (missingEdges seed).length words with
  | none => simp [h] at hc
  | some ans =>
    rcases ans with ⟨cert,rest⟩
    cases rest with
    | nil => exact ⟨cert, by simpa [h] using hc⟩
    | cons => simp [h] at hc

#print axioms acceptPacked_ok
end C8Skeleton

namespace C8Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def supportBank6 : List Graph := [[1366, 1, 1369, 4, 1381, 16, 1429, 64, 1621, 256, 2389, 1024], [1374, 1, 1369, 5, 1381, 16, 1429, 64, 1621, 256, 2389, 1024], [1374, 5, 1371, 5, 1381, 16, 1429, 64, 1621, 256, 2389, 1024], [1374, 1, 1369, 21, 1389, 16, 1429, 64, 1621, 256, 2389, 1024], [1374, 1, 1369, 85, 1389, 16, 1437, 64, 1621, 256, 2389, 1024], [1374, 1, 1369, 341, 1389, 16, 1437, 64, 1629, 256, 2389, 1024], [1374, 1, 1369, 1365, 1389, 16, 1437, 64, 1629, 256, 2397, 1024], [1366, 1, 1369, 4, 1381, 16, 1429, 64, 2645, 256, 2133, 1280], [3414, 1, 1369, 4, 1381, 16, 1429, 64, 2645, 256, 2133, 1281], [3414, 1, 3417, 4, 1381, 16, 1429, 64, 2645, 256, 2133, 1285], [3414, 1, 3417, 4, 3429, 16, 1429, 64, 2645, 256, 2133, 1301], [1366, 1, 1369, 4, 1381, 16, 1429, 64, 2645, 1280, 2645, 1280], [1366, 1, 1369, 4, 1381, 16, 2453, 64, 2645, 256, 2069, 1344], [3414, 1, 1369, 4, 1381, 16, 2453, 64, 2645, 256, 2069, 1345]]
def support6Words0 : List Nat :=
[0, 0, 0, 0, 0, 0, 849896450, 0, 1420321282, 
0, 1990738434, 0, 2561032706, 0, 3129360898, 0, 0, 0, 
0, 0, 1420320804, 0, 1990737956, 0, 2561032228, 0, 3129360420, 
0, 0, 0, 0, 1990729798, 0, 2561024070, 0, 3129352262, 
0, 0, 0, 2560893032, 0, 3129221224, 0, 0, 3127124106, 
840351674468990976, 3127124106, 72950026089086977, 0, 3127124106, 225474279094173697, 3127124106, 225474279094173698, 3129221224, 
3128312329, 2808357002, 3127124106, 75333217542291457, 2560893032, 0, 3129221224, 3124889209, 2753587082, 
3127124106, 837954482567725057, 3129221224, 3128312329, 2808357002, 3127124106, 378587329738530819, 2216733544, 2560893032, 
0, 3129221224, 0, 2875465866, 3127124106, 228453268410679297, 2875465866, 3127124106, 226658874596745219, 
3129221224, 3128312329, 2808357002, 3127124106, 228453268410679298, 3124889751, 0, 2560893032, 2753595752, 
3129221224, 3124889241, 0, 3129221226, 838550280431026177, 3129221226, 379183127601831939, 2560893032, 2753595752, 
3129221224, 3124889209, 2753595242, 3129221226, 838550280431026178, 3129352262, 2560967175, 3126100487, 2320769128, 
2560893032, 2772967528, 3126075496, 3126092297, 2772836490, 3126075530, 75340199548502017, 2561024070, 0, 
3129352262, 2555683335, 3129295367, 2236227688, 2555650152, 2824085608, 3129221224, 3126985817, 2787132810, 
3127124106, 837961464573935617, 3129352262, 2560967175, 3129295367, 2320769128, 2555650152, 2824085608, 3126075496, 
3126092297, 2772836490, 3126075530, 378596639080144899, 1990729798, 0, 2561024070, 0, 3129352262, 
2560754775, 3129082967, 2317370728, 2560893032, 2820687208, 3129221224, 3127198217, 2790531210, 3127124106, 
840344656027140097, 3129352262, 2560967175, 3126100487, 2320769128, 2560893032, 2772967528, 3126075496, 3127198217, 
2790531210, 3126075530, 381575628396650499, 2561024070, 0, 3129352262, 2555683335, 3129295367, 2236227688, 
2555650152, 2824085608, 3129221224, 3127198217, 2790531210, 3127124106, 839148387411910659, 3129352262, 2560967175, 
3129295367, 2320769128, 2555650152, 2824085608, 3126075496, 3127198217, 2790531210, 3126075530, 532903612786507780, 
1746971462, 1990729798, 2250287942, 2561024070, 0, 3129352262, 2561360391, 0, 2327060584, 
2560893032, 2873630824, 3129221224, 0, 2873499786, 3127124106, 228462577752293377, 2873499786, 3127124106, 
226670511273762819, 2327060584, 2560893032, 2873630824, 3129221224, 0, 2875465866, 3127124106, 228457904863666179, 
2875465866, 3127124106, 227261636248436740, 3129352262, 2560967175, 3126100487, 2320769128, 2560893032, 2772967528, 
3126075496, 3126092297, 2772836490, 3126075530, 228462577752293378, 3126986901, 1780517190, 1990729798, 0, 
2561024070, 2787150150, 3129352262, 0, 3129557511, 2303336552, 2560893032, 2828279912, 3129221224, 
3126985881, 0, 3129352266, 838559589772640257, 3129352266, 379194764278849539, 3129557511, 2303336552, 2560893032, 
2828279912, 3129221224, 3127460361, 0, 3129352266, 838554916884013059, 3129352266, 532310142258610180, 2561024070, 
2787150150, 3129352262, 2555683335, 3129295367, 2236227688, 2555650152, 2824085608, 3129221224, 3126985817, 
2787149130, 3129352266, 838559589772640258, 2560755317, 3129083509, 0, 1990729798, 2317379398, 2561024070, 
2820695878, 3129352262, 2560754807, 3129082999, 0, 2561024072, 0, 3129352264, 3127329289, 
2792628362, 3127124106, 840346983362543617, 3129352264, 3128312329, 2808357002, 3127124106, 381577955732054019, 2561024072, 
0, 3129352264, 3127329289, 2792628362, 3127124106, 839150714747314179, 3129352264, 3128312329, 2808357002, 
3127124106, 532905940121911300, 1990729798, 2317379398, 2561024070, 2820695878, 3129352262, 2560754775, 3129082967, 
2317378888, 2561024072, 2820695368, 3129352264, 3127198217, 2790531210, 3127124106, 840346983362543618, 3129360420, 
1988768261, 2557096453, 3123873285, 1755521094, 1990402118, 2258837574, 2560827462, 2737332294, 3129352262, 
2554999303, 3123872775, 2225283176, 2560827496, 2737324136, 3129221224, 3123864585, 2737193098, 3127124106, 
75340217730809857, 2561032228, 0, 3129360420, 1990734341, 2553456133, 3127390725, 1786978374, 1988304966, 
2200592454, 2561024070, 2793611334, 3129155654, 2553455623, 3125293575, 2200584296, 2560893032, 2760056936, 
3129155688, 3127116345, 2789221258, 3127124106, 837961482756243457, 3129360420, 1990734341, 2557096453, 3127390725, 
1786978374, 1988304966, 2258837574, 2560827462, 2793611334, 3129155654, 2554999303, 3125293575, 2225283176, 
2560827496, 2760056936, 3129155688, 3123864585, 2737193098, 3127124106, 378596666353606659, 1990737956, 0, 
2561032228, 0, 3129360420, 1983031301, 2561028613, 3129356805, 1663729734, 1990729798, 2321752134, 
2556633158, 2825068614, 3127058502, 2560885303, 3129213495, 2319459176, 2560893032, 2822775656, 3129221224, 
3125162505, 2757959818, 3127058570, 840344674209447937, 3129360420, 1988768261, 2561028613, 3129356805, 1755521094, 
1990402118, 2321752134, 2556633158, 2825068614, 3127058502, 2554999303, 3123872775, 2225283176, 2560827496, 
2737324136, 3129221224, 3125162505, 2757959818, 3127058570, 381575655670112259, 2561032228, 0, 3129360420, 
1990734341, 2561028613, 3129356805, 1786978374, 1988304966, 2321752134, 2556633158, 2825068614, 3127058502, 
2553455623, 3125293575, 2200584296, 2560893032, 2760056936, 3129155688, 3125162505, 2757959818, 3127058570, 
839148414685372419, 3129360420, 1990734341, 2561028613, 3129356805, 1786978374, 1988304966, 2321752134, 2556633158, 
2825068614, 3127058502, 2554999303, 3125293575, 2225283176, 2560827496, 2760056936, 3129155688, 3125162505, 
2757959818, 3127058570, 532903649151123460, 1420320804, 0, 1990737956, 0, 2561032228, 0, 
3129360420, 1990722101, 2561016373, 3129344565, 1786782534, 1990729798, 2321556294, 2561024070, 2824872774, 
3129352262, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 
3124961418, 840351656215658497, 3129360420, 1988768261, 2557096453, 3123873285, 1755521094, 1990402118, 2258837574, 
2560827462, 2737332294, 3129352262, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 
3127128585, 2789417098, 3124961418, 381584965011726339, 2561032228, 0, 3129360420, 1990734341, 2553456133, 
3127390725, 1786978374, 1988304966, 2200592454, 2561024070, 2793611334, 3129155654, 2560897543, 3129225735, 
2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 839157724026986499, 3129360420, 
1990734341, 2557096453, 3127390725, 1786978374, 1988304966, 2258837574, 2560827462, 2793611334, 3129155654, 
2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 
532915285828141060, 1990737956, 0, 2561032228, 0, 3129360420, 1983031301, 2561028613, 3129356805, 
1663729734, 1990729798, 2321752134, 2556633158, 2825068614, 3127058502, 2560897543, 3129225735, 2319655016, 
2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 840349319753588739, 3129360420, 1988768261, 
2561028613, 3129356805, 1755521094, 1990402118, 2321752134, 2556633158, 2825068614, 3127058502, 2560897543, 
3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 534702679418044420, 
2561032228, 0, 3129360420, 1990734341, 2561028613, 3129356805, 1786978374, 1988304966, 2321752134, 
2556633158, 2825068614, 3127058502, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 
3127128585, 2789417098, 3124961418, 839751185428217860, 3129360420, 1990734341, 2561028613, 3129356805, 1786978374, 
1988304966, 2321752134, 2556633158, 2825068614, 3127058502, 2560897543, 3129225735, 2319655016, 2554536040, 
2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 686628798097760261, 1214294820, 1420320804, 1749068580, 
1990737956, 2252385060, 2561032228, 0, 3129360420, 1988801029, 2557129221, 0, 1756045382, 
1990729798, 2259361862, 2561024070, 2871550022, 3129352262, 2555032071, 0, 2225807464, 2560893032, 
2871541864, 3129221224, 0, 2871410826, 3127124106, 228462605025755137, 2871410826, 3127124106, 226670547638378499, 
2225807464, 2560893032, 2871541864, 3129221224, 0, 2875465866, 3127124106, 228457941228281859, 2875465866, 
3127124106, 227261681704206340, 1756045382, 1990729798, 2259361862, 2561024070, 2871550022, 3129352262, 2561360391, 
0, 2327060584, 2560893032, 2873630824, 3129221224, 0, 2873499786, 3127124106, 228462595899088899, 
2873499786, 3127124106, 227268663710416900, 2327060584, 2560893032, 2873630824, 3129221224, 0, 2875465866, 
3127124106, 228460259437019140, 2875465866, 3127124106, 227862125111648261, 3129360420, 1988768261, 2557096453, 3123873285, 
1755521094, 1990402118, 2258837574, 2560827462, 2737332294, 3129352262, 2554999303, 3123872775, 2225283176, 
2560827496, 2737324136, 3129221224, 3123864585, 2737193098, 3127124106, 228462605025755138, 3127117971, 1247840548, 
1420320804, 1782614308, 1990737956, 0, 2561032228, 2789247268, 3129360420, 1990758917, 0, 
3127415301, 1787371590, 1990729798, 2301255750, 2561024070, 2794004550, 3129352262, 0, 3125318151, 
2301247592, 2560893032, 2760450152, 3129221224, 3127116441, 0, 3129360426, 838559617046102017, 3129360426, 
379194800643465219, 3125318151, 2301247592, 2560893032, 2760450152, 3129221224, 3125187081, 0, 3129360426, 
838554953248628739, 3129360426, 532310187714379780, 3127415301, 1787371590, 1990729798, 2301255750, 2561024070, 2794004550, 
3129352262, 0, 3129557511, 2320048232, 2560893032, 2828279912, 3129221224, 3127153161, 0, 
3129360426, 838559607919435779, 3129360426, 532317169720590340, 3129557511, 2320048232, 2560893032, 2828279912, 3129221224, 
3127460361, 0, 3129360426, 838557271457366020, 3129360426, 685434884126908421, 2561032228, 2789247268, 3129360420, 
1990734341, 2553456133, 3127390725, 1786978374, 1988304966, 2200592454, 2561024070, 2793611334, 3129155654, 
2553455623, 3125293575, 2200584296, 2560893032, 2760056936, 3129155688, 3127116345, 2789245738, 3129360426, 
838559617046102018, 2560886387, 3129214579, 1249928996, 1420320804, 0, 1990737956, 2319476516, 2561032228, 
2822792996, 3129360420, 0, 2561044997, 3129373189, 1730838598, 1990729798, 2322014278, 2561024070, 
2825330758, 3129352262, 2560885367, 3129213559, 0, 2561032232, 0, 3129360424, 3125178889, 
2758221962, 3127124106, 840347010636005377, 3129360424, 3128312329, 2808357002, 3127124106, 381577992096669699, 2561032232, 
0, 3129360424, 3125178889, 2758221962, 3127124106, 839150751111929859, 3129360424, 3128312329, 2808357002, 
3127124106, 532905985577680900, 2561044997, 3129373189, 1730838598, 1990729798, 2322014278, 2561024070, 2825330758, 
3129352262, 2560913927, 3129242119, 0, 2561032232, 0, 3129360424, 3127329289, 2792628362, 
3127124106, 840347001509339139, 3129360424, 3128312329, 2808357002, 3127124106, 534700361173794820, 2561032232, 0, 
3129360424, 3127329289, 2792628362, 3127124106, 839748867183968260, 3129360424, 3128312329, 2808357002, 3127124106, 
686626479853510661, 1990737956, 2319476516, 2561032228, 2822792996, 3129360420, 1983031301, 2561028613, 3129356805, 
1663729734, 1990729798, 2321752134, 2556633158, 2825068614, 3127058502, 2560885303, 3129213495, 2319475496, 
2561032232, 2822791976, 3129360424, 3125162505, 2757959818, 3127058570, 840347010636005378, 1990722643, 2561016915, 
3129345107, 0, 1420320804, 1786791204, 1990737956, 2321564964, 2561032228, 2824881444, 3129360420, 
1990722133, 2561016405, 3129344597, 0, 1990737958, 0, 2561032230, 0, 3129360422, 
2560905735, 3129233927, 2319786088, 2560893032, 2823102568, 3129221224, 3127136777, 2789548170, 3127124106, 
840351665306812417, 3129360422, 2560967175, 3129233927, 2320769128, 2560893032, 2823102568, 3126075496, 3127136777, 
2789548170, 3126075530, 381584974102880259, 2561032230, 0, 3129360422, 2560905735, 3129295367, 2319786088, 
2555650152, 2824085608, 3129221224, 3127136777, 2789548170, 3127124106, 839157733118140419, 3129360422, 2560967175, 
3129295367, 2320769128, 2555650152, 2824085608, 3126075496, 3127136777, 2789548170, 3126075530, 532915294919294980, 
1990737958, 0, 2561032230, 0, 3129360422, 2560905735, 3129233927, 2319786088, 2560893032, 
2823102568, 3129221224, 3127198217, 2790531210, 3127124106, 840349328844742659, 3129360422, 2560967175, 3129233927, 
2320769128, 2560893032, 2823102568, 3126075496, 3127198217, 2790531210, 3126075530, 534702688509198340, 2561032230, 
0, 3129360422, 2560905735, 3129295367, 2319786088, 2555650152, 2824085608, 3129221224, 3127198217, 
2790531210, 3127124106, 839751194519371780, 3129360422, 2560967175, 3129295367, 2320769128, 2555650152, 2824085608, 
3126075496, 3127198217, 2790531210, 3126075530, 686628807188914181, 1420320804, 1786791204, 1990737956, 2321564964, 
2561032228, 2824881444, 3129360420, 1990722101, 2561016373, 3129344565, 1786790694, 1990737958, 2321564454, 
2561032230, 2824880934, 3129360422, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 
3127128585, 2789417098, 3124961418, 840351665306812418, 3129360898, 1418109187, 1988403459, 2556731651, 3121645123, 
1214910500, 1416237092, 1749684260, 1984565284, 2253000740, 2554990628, 2701681700, 3129360420, 1988272389, 
2556600581, 3121645093, 1747587142, 1982468166, 2250903622, 2552893510, 2701681222, 3129352262, 2554503431, 
3121644583, 2217349224, 2552893544, 2701673064, 3129221224, 3121636393, 2701542026, 3127124106, 75340217766322177, 
2561032706, 0, 3129360898, 1420198147, 1990492419, 2551227971, 3127148803, 1248333860, 1416106020, 
1783107620, 1984434212, 2164941860, 2561032228, 2789740580, 3125284900, 1990361349, 2551227941, 3127017733, 
1781010502, 1982337094, 2164941382, 2561024070, 2787643462, 3123187782, 2551227431, 3124920583, 2164933224, 
2560893032, 2754089064, 3123187816, 3127123993, 2789343626, 3127124106, 837961482791755777, 3129360898, 1420198147, 
1990492419, 2556731651, 3127148803, 1248333860, 1416106020, 1783107620, 1984434212, 2253000740, 2554990628, 
2789740580, 3125284900, 1990361349, 2556600581, 3127017733, 1781010502, 1982337094, 2250903622, 2552893510, 
2787643462, 3123187782, 2554503431, 3124920583, 2217349224, 2552893544, 2754089064, 3123187816, 3127123993, 
2789343626, 3127124106, 378596666424631299, 1990738434, 0, 2561032706, 0, 3129360898, 1420321027, 
1980803139, 2560909571, 3129237763, 1250299940, 1418072100, 1628079140, 1990737956, 2319847460, 2554728484, 
2823163940, 3125153828, 1980803109, 2560778501, 3129106693, 1628078662, 1990729798, 2317750342, 2552631366, 
2821066822, 3123056710, 2560892951, 3129221143, 2319581544, 2560893032, 2822898024, 3129221224, 3124912393, 
2753958026, 3123056778, 840344674244960257, 3129360898, 1420321027, 1988403459, 2560909571, 3129237763, 1250299940, 
1418072100, 1749684260, 1984565284, 2319847460, 2554728484, 2823163940, 3125153828, 1988272389, 2560778501, 
3129106693, 1747587142, 1982468166, 2317750342, 2552631366, 2821066822, 3123056710, 2554503431, 3129221143, 
2217349224, 2552893544, 2822898024, 3129221224, 3124912393, 2753958026, 3123056778, 381575655741136899, 2561032706, 
0, 3129360898, 1420321027, 1990492419, 2560909571, 3129237763, 1250299940, 1418072100, 1783107620, 
1984434212, 2319847460, 2554728484, 2823163940, 3125153828, 1990361349, 2560778501, 3129106693, 1781010502, 
1982337094, 2317750342, 2552631366, 2821066822, 3123056710, 2560892951, 3124920583, 2319581544, 2560893032, 
2754089064, 3123187816, 3124912393, 2753958026, 3123056778, 839148414756397059, 3129360898, 1420321027, 1990492419, 
2560909571, 3129237763, 1250299940, 1418072100, 1783107620, 1984434212, 2319847460, 2554728484, 2823163940, 
3125153828, 1990361349, 2560778501, 3129106693, 1781010502, 1982337094, 2317750342, 2552631366, 2821066822, 
3123056710, 2554503431, 3124920583, 2217349224, 2552893544, 2754089064, 3123187816, 3124912393, 2753958026, 
3123056778, 532903649257660420, 1420321282, 0, 1990738434, 0, 2561032706, 0, 3129360898, 
1410377827, 1990738179, 2561032451, 3129360643, 1091208740, 1420320804, 1787039780, 1988366372, 2321813540, 
2556694564, 2825130020, 3127119908, 1990729749, 2561024021, 3129352213, 1786904902, 1990729798, 2321678662, 
2561024070, 2824995142, 3129352262, 2560770311, 3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 
3127001353, 2787381386, 3122925706, 840351656251170817, 3129360898, 1418109187, 1990738179, 2561032451, 3129360643, 
1214910500, 1416237092, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1988272389, 
2556600581, 3129352213, 1747587142, 1982468166, 2250903622, 2552893510, 2824995142, 3129352262, 2560770311, 
3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 2787381386, 3122925706, 381584965082750979, 
2561032706, 0, 3129360898, 1420198147, 1990738179, 2561032451, 3129360643, 1248333860, 1416106020, 
1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1990361349, 2561024021, 3127017733, 
1781010502, 1982337094, 2321678662, 2561024070, 2787643462, 3123187782, 2560770311, 3129098503, 2317619304, 
2552500328, 2820935784, 3122925672, 3127001353, 2787381386, 3122925706, 839157724098011139, 3129360898, 1420198147, 
1990738179, 2561032451, 3129360643, 1248333860, 1416106020, 1787039780, 1988366372, 2321813540, 2556694564, 
2825130020, 3127119908, 1990361349, 2556600581, 3127017733, 1781010502, 1982337094, 2250903622, 2552893510, 
2787643462, 3123187782, 2560770311, 3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 
2787381386, 3122925706, 532915285934678020, 1990738434, 0, 2561032706, 0, 3129360898, 1420321027, 
1990738179, 2561032451, 3129360643, 1250299940, 1418072100, 1787039780, 1988366372, 2321813540, 2556694564, 
2825130020, 3127119908, 1990729749, 2560778501, 3129106693, 1786904902, 1990729798, 2317750342, 2552631366, 
2821066822, 3123056710, 2560770311, 3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 
2787381386, 3122925706, 840349319824613379, 3129360898, 1420321027, 1990738179, 2561032451, 3129360643, 1250299940, 
1418072100, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1988272389, 2560778501, 
3129106693, 1747587142, 1982468166, 2317750342, 2552631366, 2821066822, 3123056710, 2560770311, 3129098503, 
2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 2787381386, 3122925706, 534702679524581380, 2561032706, 
0, 3129360898, 1420321027, 1990738179, 2561032451, 3129360643, 1250299940, 1418072100, 1787039780, 
1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1990361349, 2560778501, 3129106693, 1781010502, 
1982337094, 2317750342, 2552631366, 2821066822, 3123056710, 2560770311, 3129098503, 2317619304, 2552500328, 
2820935784, 3122925672, 3127001353, 2787381386, 3122925706, 839751185534754820, 3129360898, 1420321027, 1990738179, 
2561032451, 3129360643, 1250299940, 1418072100, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 
3127119908, 1990361349, 2560778501, 3129106693, 1781010502, 1982337094, 2317750342, 2552631366, 2821066822, 
3123056710, 2560770311, 3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 2787381386, 
3122925706, 686628798239809541, 849896450, 0, 1420321282, 0, 1990738434, 0, 2561032706, 
0, 3129360898, 1420320787, 1990737939, 2561032211, 3129360403, 1250296100, 1420320804, 1787035940, 
1990737956, 2321809700, 2561032228, 2825126180, 3129360420, 1990729989, 2561024261, 3129352453, 1786908742, 
1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 
2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 840351674433478657, 3129360898, 1418109187, 1988403459, 
2556731651, 3129360403, 1214910500, 1416237092, 1749684260, 1984565284, 2253000740, 2554990628, 2825126180, 
3129360420, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 
3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 
3124891786, 381584992356212739, 2561032706, 0, 3129360898, 1420198147, 1990492419, 2561032211, 3127148803, 
1248333860, 1416106020, 1783107620, 1984434212, 2321809700, 2561032228, 2789740580, 3125284900, 1990729989, 
2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 
3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 839157751371472899, 
3129360898, 1420198147, 1990492419, 2556731651, 3127148803, 1248333860, 1416106020, 1783107620, 1984434212, 
2253000740, 2554990628, 2789740580, 3125284900, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 
2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 
3124891752, 3127124233, 2789347466, 3124891786, 532915322299293700, 1990738434, 0, 2561032706, 0, 
3129360898, 1420321027, 1990737939, 2560909571, 3129237763, 1250299940, 1418072100, 1787035940, 1990737956, 
2319847460, 2554728484, 2823163940, 3125153828, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 
2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 
3124891752, 3127124233, 2789347466, 3124891786, 840349347098075139, 3129360898, 1420321027, 1988403459, 2560909571, 
3129237763, 1250299940, 1418072100, 1749684260, 1984565284, 2319847460, 2554728484, 2823163940, 3125153828, 
1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 
2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 
534702715889197060, 2561032706, 0, 3129360898, 1420321027, 1990492419, 2560909571, 3129237763, 1250299940, 
1418072100, 1783107620, 1984434212, 2319847460, 2554728484, 2823163940, 3125153828, 1990729989, 2561024261, 
3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 
2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 839751221899370500, 3129360898, 
1420321027, 1990492419, 2560909571, 3129237763, 1250299940, 1418072100, 1783107620, 1984434212, 2319847460, 
2554728484, 2823163940, 3125153828, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 
2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 
3127124233, 2789347466, 3124891786, 686628843695579141, 1420321282, 0, 1990738434, 0, 2561032706, 
0, 3129360898, 1420320787, 1990738179, 2561032451, 3129360643, 1250296100, 1420320804, 1787039780, 
1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1990729989, 2561024261, 3129352453, 1786908742, 
1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 
2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 840351674433478659, 3129360898, 1418109187, 1990738179, 
2561032451, 3129360643, 1214910500, 1416237092, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 
3127119908, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 
3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 
3124891786, 534707370560004100, 2561032706, 0, 3129360898, 1420198147, 1990738179, 2561032451, 3129360643, 
1248333860, 1416106020, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1990729989, 
2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 
3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 839755876570177540, 
3129360898, 1420198147, 1990738179, 2561032451, 3129360643, 1248333860, 1416106020, 1787039780, 1988366372, 
2321813540, 2556694564, 2825130020, 3127119908, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 
2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 
3124891752, 3127124233, 2789347466, 3124891786, 686635825701789701, 1990738434, 0, 2561032706, 0, 
3129360898, 1420321027, 1990738179, 2561032451, 3129360643, 1250299940, 1418072100, 1787039780, 1988366372, 
2321813540, 2556694564, 2825130020, 3127119908, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 
2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 
3124891752, 3127124233, 2789347466, 3124891786, 840351674433478660, 3129360898, 1420321027, 1990738179, 2561032451, 
3129360643, 1250299940, 1418072100, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 
1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 
2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 
687827421428391941, 2561032706, 0, 3129360898, 1420321027, 1990738179, 2561032451, 3129360643, 1250299940, 
1418072100, 1787039780, 1988366372, 2321813540, 2556694564, 2825130020, 3127119908, 1990729989, 2561024261, 
3129352453, 1786908742, 1988235334, 2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 
2319585384, 2554466408, 2822901864, 3124891752, 3127124233, 2789347466, 3124891786, 840351674433478661, 3129360898, 
1420321027, 1990738179, 2561032451, 3129360643, 1250299940, 1418072100, 1787039780, 1988366372, 2321813540, 
2556694564, 2825130020, 3127119908, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 2321682502, 
2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 3124891752, 
3127124233, 2789347466, 3124891786, 840351674433478662, 677686018, 849896450, 1214425858, 1420321282, 1749199618, 
1990738434, 2252516098, 2561032706, 0, 3129360898, 1418111747, 1988406019, 2556734211, 0, 
1214951460, 1420320804, 1749725220, 1990737956, 2253041700, 2561032228, 2869453860, 3129360420, 1988274949, 
2556603141, 0, 1747628102, 1990729798, 2250944582, 2561024070, 2869453382, 3129352262, 2554505991, 
0, 2217390184, 2560893032, 2869445224, 3129221224, 0, 2869314186, 3127124106, 228462605096779777, 
2869314186, 3127124106, 226670547744915459, 2217390184, 2560893032, 2869445224, 3129221224, 0, 2875465866, 
3127124106, 228457941334818819, 2875465866, 3127124106, 227261681846255620, 1747628102, 1990729798, 2250944582, 2561024070, 
2869453382, 3129352262, 2561360391, 0, 2327060584, 2560893032, 2873630824, 3129221224, 0, 
2873499786, 3127124106, 228462596005625859, 2873499786, 3127124106, 227268663852466180, 2327060584, 2560893032, 2873630824, 
3129221224, 0, 2875465866, 3127124106, 228460259579068420, 2875465866, 3127124106, 227862125289209861, 1214951460, 
1420320804, 1749725220, 1990737956, 2253041700, 2561032228, 2869453860, 3129360420, 1988801029, 2557129221, 
0, 1756045382, 1990729798, 2259361862, 2561024070, 2871550022, 3129352262, 2555032071, 0, 
2225807464, 2560893032, 2871541864, 3129221224, 0, 2871410826, 3127124106, 228462605096779779, 2871410826, 
3127124106, 227268682034774020, 2225807464, 2560893032, 2871541864, 3129221224, 0, 2875465866, 3127124106, 
228460277761376260, 2875465866, 3127124106, 227862152562671621, 1756045382, 1990729798, 2259361862, 2561024070, 2871550022, 
3129352262, 2561360391, 0, 2327060584, 2560893032, 2873630824, 3129221224, 0, 2873499786, 
3127124106, 228462605096779780, 2873499786, 3127124106, 227866807233478661, 2327060584, 2560893032, 2873630824, 3129221224, 
0, 2875465866, 3127124106, 228462605096779781, 2875465866, 3127124106, 228462605096779782, 3129360898, 1418109187, 
1988403459, 2556731651, 3121645123, 1214910500, 1416237092, 1749684260, 1984565284, 2253000740, 2554990628, 
2701681700, 3129360420, 1988272389, 2556600581, 3121645093, 1747587142, 1982468166, 2250903622, 2552893510, 
2701681222, 3129352262, 2554503431, 3121644583, 2217349224, 2552893544, 2701673064, 3129221224, 3121636393, 
2701542026, 3127124106, 228462605096779778, 3127126161, 711231746, 849896450, 1247971586, 1420321282, 1782745346, 
1990738434, 0, 2561032706, 2789378306, 3129360898, 1420200195, 1990494467, 0, 3127150851, 
1248366628, 1420320804, 1783140388, 1990737956, 2299159588, 2561032228, 2789773348, 3129360420, 1990363397, 
0, 3127019781, 1781043270, 1990729798, 2299159110, 2561024070, 2787676230, 3129352262, 0, 
3124922631, 2299150952, 2560893032, 2754121832, 3129221224, 3127124121, 0, 3129360906, 838559617117126657, 
3129360906, 379194800750002179, 3124922631, 2299150952, 2560893032, 2754121832, 3129221224, 3124914441, 0, 
3129360906, 838554953355165699, 3129360906, 532310187856429060, 3127019781, 1781043270, 1990729798, 2299159110, 2561024070, 
2787676230, 3129352262, 0, 3129557511, 2303336552, 2560893032, 2828279912, 3129221224, 3127003401, 
0, 3129360906, 838559608025972739, 3129360906, 532317169862639620, 3129557511, 2303336552, 2560893032, 2828279912, 
3129221224, 3127460361, 0, 3129360906, 838557271599415300, 3129360906, 685434884304470021, 3127150851, 1248366628, 
1420320804, 1783140388, 1990737956, 2299159588, 2561032228, 2789773348, 3129360420, 1990758917, 0, 
3127415301, 1787371590, 1990729798, 2301255750, 2561024070, 2794004550, 3129352262, 0, 3125318151, 
2301247592, 2560893032, 2760450152, 3129221224, 3127126281, 0, 3129360906, 838559617117126659, 3129360906, 
532317188044947460, 3125318151, 2301247592, 2560893032, 2760450152, 3129221224, 3125187081, 0, 3129360906, 
838557289781723140, 3129360906, 685434911577931781, 3127415301, 1787371590, 1990729798, 2301255750, 2561024070, 2794004550, 
3129352262, 0, 3129557511, 2320048232, 2560893032, 2828279912, 3129221224, 3127153161, 0, 
3129360906, 838559617117126660, 3129360906, 685439566248738821, 3129557511, 2320048232, 2560893032, 2828279912, 3129221224, 
3127460361, 0, 3129360906, 838559617117126661, 3129360906, 838559617117126662, 2561032706, 2789378306, 3129360898, 
1420198147, 1990492419, 2551227971, 3127148803, 1248333860, 1416106020, 1783107620, 1984434212, 2164941860, 
2561032228, 2789740580, 3125284900, 1990361349, 2551227941, 3127017733, 1781010502, 1982337094, 2164941382, 
2561024070, 2787643462, 3123187782, 2551227431, 3124920583, 2164933224, 2560893032, 2754089064, 3123187816, 
3127123993, 2789376266, 3124920586, 838559617117126658, 2560894577, 3129222769, 713320194, 849896450, 1250060034, 
1420321282, 0, 1990738434, 2319607554, 2561032706, 2822924034, 3129360898, 1420322563, 0, 
2560911107, 3129239299, 1250324516, 1420320804, 1728742436, 1990737956, 2319872036, 2561032228, 2823188516, 
3129360420, 0, 2560780037, 3129108229, 1728741958, 1990729798, 2317774918, 2561024070, 2821091398, 
3129352262, 2560893047, 3129221239, 0, 2561032712, 0, 3129360904, 3124913929, 2753982602, 
3127124106, 840347010707030017, 3129360904, 3128312329, 2808357002, 3127124106, 381577992203206659, 2561032712, 0, 
3129360904, 3124913929, 2753982602, 3127124106, 839150751218466819, 3129360904, 3128312329, 2808357002, 3127124106, 
532905985719730180, 2560780037, 3129108229, 1728741958, 1990729798, 2317774918, 2561024070, 2821091398, 3129352262, 
2560771847, 3129100039, 0, 2561032712, 0, 3129360904, 3127329289, 2792628362, 3127124106, 
840347001615876099, 3129360904, 3128312329, 2808357002, 3127124106, 534700361315844100, 2561032712, 0, 3129360904, 
3127329289, 2792628362, 3127124106, 839748867326017540, 3129360904, 3128312329, 2808357002, 3127124106, 686626480031072261, 
2560911107, 3129239299, 1250324516, 1420320804, 1728742436, 1990737956, 2319872036, 2561032228, 2823188516, 
3129360420, 0, 2561044997, 3129373189, 1786933318, 1990729798, 2322014278, 2561024070, 2825330758, 
3129352262, 2560894727, 3129222919, 0, 2561032712, 0, 3129360904, 3125178889, 2758221962, 
3127124106, 840347010707030019, 3129360904, 3128312329, 2808357002, 3127124106, 534700379498151940, 2561032712, 0, 
3129360904, 3125178889, 2758221962, 3127124106, 839748885508325380, 3129360904, 3128312329, 2808357002, 3127124106, 
686626507304534021, 2561044997, 3129373189, 1786933318, 1990729798, 2322014278, 2561024070, 2825330758, 3129352262, 
2560913927, 3129242119, 0, 2561032712, 0, 3129360904, 3127329289, 2792628362, 3127124106, 
840347010707030020, 3129360904, 3128312329, 2808357002, 3127124106, 687822757701943301, 2561032712, 0, 3129360904, 
3127329289, 2792628362, 3127124106, 840347010707030021, 3129360904, 3128312329, 2808357002, 3127124106, 840347010707030022, 
1990738434, 2319607554, 2561032706, 2822924034, 3129360898, 1420321027, 1980803139, 2560909571, 3129237763, 
1250299940, 1418072100, 1628079140, 1990737956, 2319847460, 2554728484, 2823163940, 3125153828, 1980803109, 
2560778501, 3129106693, 1628078662, 1990729798, 2317750342, 2552631366, 2821066822, 3123056710, 2560892951, 
3129221143, 2319606024, 2554487048, 2822922504, 3124912392, 3124912393, 2753958026, 3123056778, 840347010707030018, 
1990730833, 2561025105, 3129353297, 713442562, 849896450, 0, 1420321282, 1786922242, 1990738434, 
2321696002, 2561032706, 2825012482, 3129360898, 0, 1990739203, 2561033475, 3129361667, 1158317604, 
1420320804, 1787056164, 1990737956, 2321829924, 2561032228, 2825146404, 3129360420, 1990729813, 2561024085, 
3129352277, 0, 1990738438, 0, 2561032710, 0, 3129360902, 2560771335, 3129099527, 
2317635688, 2560893032, 2820952168, 3129221224, 3127002377, 2787397770, 3127124106, 840351665377837057, 3129360902, 
2560967175, 3126100487, 2320769128, 2560893032, 2772967528, 3126075496, 3126092297, 2772836490, 3126075530, 
381584974209417219, 2561032710, 0, 3129360902, 2555683335, 3129295367, 2236227688, 2555650152, 2824085608, 
3129221224, 3127002377, 2787397770, 3127124106, 839157733224677379, 3129360902, 2560967175, 3129295367, 2320769128, 
2555650152, 2824085608, 3126075496, 3126092297, 2772836490, 3126075530, 532915295061344260, 1990738438, 0, 
2561032710, 0, 3129360902, 2560771335, 3129099527, 2317635688, 2560893032, 2820952168, 3129221224, 
3127198217, 2790531210, 3127124106, 840349328951279619, 3129360902, 2560967175, 3126100487, 2320769128, 2560893032, 
2772967528, 3126075496, 3127198217, 2790531210, 3126075530, 534702688651247620, 2561032710, 0, 3129360902, 
2555683335, 3129295367, 2236227688, 2555650152, 2824085608, 3129221224, 3127198217, 2790531210, 3127124106, 
839751194661421060, 3129360902, 2560967175, 3129295367, 2320769128, 2555650152, 2824085608, 3126075496, 3127198217, 
2790531210, 3126075530, 686628807366475781, 1990739203, 2561033475, 3129361667, 1250297124, 1420320804, 1787056164, 
1990737956, 2321829924, 2561032228, 2825146404, 3129360420, 1990731013, 2561025285, 3129353477, 0, 
1990738438, 0, 2561032710, 0, 3129360902, 2560905735, 3129233927, 2319786088, 2560893032, 
2823102568, 3129221224, 3127136777, 2789548170, 3127124106, 840351665377837059, 3129360902, 2560967175, 3129233927, 
2320769128, 2560893032, 2823102568, 3126075496, 3127136777, 2789548170, 3126075530, 534707361504362500, 2561032710, 
0, 3129360902, 2560905735, 3129295367, 2319786088, 2555650152, 2824085608, 3129221224, 3127136777, 
2789548170, 3127124106, 839755867514535940, 3129360902, 2560967175, 3129295367, 2320769128, 2555650152, 2824085608, 
3126075496, 3127136777, 2789548170, 3126075530, 686635816646148101, 1990738438, 0, 2561032710, 0, 
3129360902, 2560905735, 3129233927, 2319786088, 2560893032, 2823102568, 3129221224, 3127198217, 2790531210, 
3127124106, 840351665377837060, 3129360902, 2560967175, 3129233927, 2320769128, 2560893032, 2823102568, 3126075496, 
3127198217, 2790531210, 3126075530, 687827412372750341, 2561032710, 0, 3129360902, 2560905735, 3129295367, 
2319786088, 2555650152, 2824085608, 3129221224, 3127198217, 2790531210, 3127124106, 840351665377837061, 3129360902, 
2560967175, 3129295367, 2320769128, 2555650152, 2824085608, 3126075496, 3127198217, 2790531210, 3126075530, 
840351665377837062, 1420321282, 1786922242, 1990738434, 2321696002, 2561032706, 2825012482, 3129360898, 1410377827, 
1990738179, 2561032451, 3129360643, 1091208740, 1420320804, 1787039780, 1988366372, 2321813540, 2556694564, 
2825130020, 3127119908, 1990729749, 2561024021, 3129352213, 1786921222, 1988247814, 2321694982, 2556576006, 
2825011462, 3127001350, 2560770311, 3129098503, 2317619304, 2552500328, 2820935784, 3122925672, 3127001353, 
2787381386, 3122925706, 840351665377837058, 1420321329, 1990738481, 2561032753, 3129360945, 0, 849896450, 
1250304770, 1420321282, 1787044610, 1990738434, 2321818370, 2561032706, 2825134850, 3129360898, 1420320819, 
1990737971, 2561032243, 3129360435, 0, 1420321284, 0, 1990738436, 0, 2561032708, 
0, 3129360900, 1990730501, 2561024773, 3129352965, 1786916934, 1990729798, 2321690694, 2561024070, 
2825007174, 3129352262, 2560893703, 3129221895, 2319593576, 2560893032, 2822910056, 3129221224, 3127124745, 
2789355658, 3127124106, 840351674468990977, 3129360900, 1988768261, 2557096453, 3129352965, 1755521094, 1990402118, 
2258837574, 2560827462, 2825007174, 3129352262, 2554999303, 3129221895, 2225283176, 2560827496, 2822910056, 
3129221224, 3127124745, 2789355658, 3127124106, 381584992391725059, 2561032708, 0, 3129360900, 1990734341, 
2561024773, 3127390725, 1786978374, 1988304966, 2321690694, 2561024070, 2793611334, 3129155654, 2560893703, 
3125293575, 2319593576, 2560893032, 2760056936, 3129155688, 3127124745, 2789355658, 3127124106, 839157751406985219, 
3129360900, 1990734341, 2557096453, 3127390725, 1786978374, 1988304966, 2258837574, 2560827462, 2793611334, 
3129155654, 2554999303, 3125293575, 2225283176, 2560827496, 2760056936, 3129155688, 3127124745, 2789355658, 
3127124106, 532915322334806020, 1990738436, 0, 2561032708, 0, 3129360900, 1990730501, 2561028613, 
3129356805, 1786916934, 1990729798, 2321752134, 2556633158, 2825068614, 3127058502, 2560893703, 3129221895, 
2319593576, 2560893032, 2822910056, 3129221224, 3125162505, 2757959818, 3127058570, 840349347133587459, 3129360900, 
1988768261, 2561028613, 3129356805, 1755521094, 1990402118, 2321752134, 2556633158, 2825068614, 3127058502, 
2554999303, 3129221895, 2225283176, 2560827496, 2822910056, 3129221224, 3125162505, 2757959818, 3127058570, 
534702715924709380, 2561032708, 0, 3129360900, 1990734341, 2561028613, 3129356805, 1786978374, 1988304966, 
2321752134, 2556633158, 2825068614, 3127058502, 2560893703, 3125293575, 2319593576, 2560893032, 2760056936, 
3129155688, 3125162505, 2757959818, 3127058570, 839751221934882820, 3129360900, 1990734341, 2561028613, 3129356805, 
1786978374, 1988304966, 2321752134, 2556633158, 2825068614, 3127058502, 2554999303, 3125293575, 2225283176, 
2560827496, 2760056936, 3129155688, 3125162505, 2757959818, 3127058570, 686628843731091461, 1420321284, 0, 
1990738436, 0, 2561032708, 0, 3129360900, 1990730501, 2561024773, 3129352965, 1786916934, 
1990729798, 2321690694, 2561024070, 2825007174, 3129352262, 2560897543, 3129225735, 2319655016, 2554536040, 
2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 840351674468990979, 3129360900, 1988768261, 2557096453, 
3129352965, 1755521094, 1990402118, 2258837574, 2560827462, 2825007174, 3129352262, 2560897543, 3129225735, 
2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 534707370595516420, 2561032708, 
0, 3129360900, 1990734341, 2561024773, 3127390725, 1786978374, 1988304966, 2321690694, 2561024070, 
2793611334, 3129155654, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 
2789417098, 3124961418, 839755876605689860, 3129360900, 1990734341, 2557096453, 3127390725, 1786978374, 1988304966, 
2258837574, 2560827462, 2793611334, 3129155654, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 
3124961384, 3127128585, 2789417098, 3124961418, 686635825737302021, 1990738436, 0, 2561032708, 0, 
3129360900, 1990730501, 2561028613, 3129356805, 1786916934, 1990729798, 2321752134, 2556633158, 2825068614, 
3127058502, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 
3124961418, 840351674468990980, 3129360900, 1988768261, 2561028613, 3129356805, 1755521094, 1990402118, 2321752134, 
2556633158, 2825068614, 3127058502, 2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 
3127128585, 2789417098, 3124961418, 687827421463904261, 2561032708, 0, 3129360900, 1990734341, 2561028613, 
3129356805, 1786978374, 1988304966, 2321752134, 2556633158, 2825068614, 3127058502, 2560897543, 3129225735, 
2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 840351674468990981, 3129360900, 
1990734341, 2561028613, 3129356805, 1786978374, 1988304966, 2321752134, 2556633158, 2825068614, 3127058502, 
2560897543, 3129225735, 2319655016, 2554536040, 2822971496, 3124961384, 3127128585, 2789417098, 3124961418, 
840351674468990982, 849896450, 1250304770, 1420321282, 1787044610, 1990738434, 2321818370, 2561032706, 2825134850, 
3129360898, 1420320787, 1990737939, 2561032211, 3129360403, 1250304260, 1418076420, 1787044100, 1988370692, 
2321817860, 2556698884, 2825134340, 3127124228, 1990729989, 2561024261, 3129352453, 1786908742, 1988235334, 
2321682502, 2556563526, 2824998982, 3126988870, 2560893191, 3129221383, 2319585384, 2554466408, 2822901864, 
3124891752, 3127124233, 2789347466, 3124891786, 840351674468990978]
theorem support6Case0 : acceptPacked supportBank6 bank6[0]! support6Words0 = true := by decide +kernel
#print axioms support6Case0
def support6Words1 : List Nat :=
[850101825, 1420527137, 1990951969, 2562352161, 0, 716727298, 849773570, 1253597698, 1420198402, 
1790460418, 1990492674, 2342928898, 2557100546, 2877702658, 3127394818, 1420527107, 1990951939, 2562352131, 
0, 1253597220, 1420197924, 1790459940, 1990492196, 2342928420, 2557100068, 2877702180, 3127394340, 
1990951429, 2562351621, 0, 1790451782, 1990361158, 2342920262, 2557091910, 2877694022, 3127386182, 
2562343431, 0, 2342789224, 2554994792, 2877562984, 3125289064, 0, 0, 3127124106, 
840351674468990983, 3127124106, 840351674468990987, 0, 3127124106, 225474279094173697, 3127124106, 225474279094173698, 2342789224, 
2554994792, 2877562984, 3125289064, 0, 2875465866, 3127124106, 840344674244960264, 2875465866, 3127124106, 
226658874596745219, 1790451782, 1990361158, 2342920262, 2557091910, 2877694022, 3127386182, 2562343431, 0, 
2342789224, 2561941608, 2877562984, 3125289064, 0, 2873499786, 3127124106, 840351656251170824, 2873499786, 
3127124106, 226670511273762819, 2342789224, 2561941608, 2877562984, 3125289064, 0, 2875465866, 3127124106, 
840346983362543625, 2875465866, 3127124106, 227261636248436740, 1253597220, 1420197924, 1790459940, 1990492196, 2342928420, 
2557100068, 2877702180, 3127394340, 1990951429, 2562351621, 0, 1790451782, 1988829254, 2342920262, 
2557091910, 2877694022, 3127386182, 2562343431, 0, 2342789224, 2554994792, 2877562984, 3125289064, 
0, 2871410826, 3127124106, 840351674433478664, 2871410826, 3127124106, 226670547638378499, 2342789224, 2554994792, 
2877562984, 3125289064, 0, 2875465866, 3127124106, 840347010636005385, 2875465866, 3127124106, 227261681704206340, 
1790451782, 1988829254, 2342920262, 2557091910, 2877694022, 3127386182, 2562343431, 0, 2342789224, 
2561941608, 2877562984, 3125289064, 0, 2873499786, 3127124106, 840351665306812425, 2873499786, 3127124106, 
227268663710416900, 2342789224, 2561941608, 2877562984, 3125289064, 0, 2875465866, 3127124106, 840349328844742666, 
2875465866, 3127124106, 227862125111648261, 716727298, 849773570, 1253597698, 1420198402, 1790460418, 1990492674, 
2342928898, 2557100546, 2877702658, 3127394818, 1420527107, 1990951939, 2562352131, 0, 1253597220, 
1420197924, 1790459940, 1990492196, 2342928420, 2557100068, 2877702180, 3127394340, 1990951429, 2562351621, 
0, 1790451782, 1990361158, 2342920262, 2557091910, 2877694022, 3127386182, 2562343431, 0, 
2342789224, 2554994792, 2877562984, 3125289064, 0, 2869314186, 3127124106, 840351674468990984, 2869314186, 
3127124106, 226670547744915459, 2342789224, 2554994792, 2877562984, 3125289064, 0, 2875465866, 3127124106, 
840347010707030025, 2875465866, 3127124106, 227261681846255620, 1790451782, 1990361158, 2342920262, 2557091910, 2877694022, 
3127386182, 2562343431, 0, 2342789224, 2561941608, 2877562984, 3125289064, 0, 2873499786, 
3127124106, 840351665377837065, 2873499786, 3127124106, 227268663852466180, 2342789224, 2561941608, 2877562984, 3125289064, 
0, 2875465866, 3127124106, 840349328951279626, 2875465866, 3127124106, 227862125289209861, 1253597220, 1420197924, 
1790459940, 1990492196, 2342928420, 2557100068, 2877702180, 3127394340, 1990951429, 2562351621, 0, 
1790451782, 1988829254, 2342920262, 2557091910, 2877694022, 3127386182, 2562343431, 0, 2342789224, 
2554994792, 2877562984, 3125289064, 0, 2871410826, 3127124106, 840351674468990985, 2871410826, 3127124106, 
227268682034774020, 2342789224, 2554994792, 2877562984, 3125289064, 0, 2875465866, 3127124106, 840349347133587466, 
2875465866, 3127124106, 227862152562671621, 1790451782, 1988829254, 2342920262, 2557091910, 2877694022, 3127386182, 
2562343431, 0, 2342789224, 2561941608, 2877562984, 3125289064, 0, 2873499786, 3127124106, 
840351674468990986, 2873499786, 3127124106, 227866807233478661, 2342789224, 2561941608, 2877562984, 3125289064, 0, 
2875465866, 3127124106, 160908610686222341, 2875465866, 3127124106, 228462605096779782]
theorem support6Case1 : acceptPacked supportBank6 bank6[1]! support6Words1 = true := by decide +kernel
#print axioms support6Case1
def support6Words2 : List Nat :=
[850101825, 1420527137, 1988863009, 2557191201, 0, 716727298, 847995906, 1253597698, 1418420738, 
1757037058, 1991787010, 2260353538, 2562081282, 2877702658, 3125305858, 1420527107, 1988862979, 2557191171, 
0, 1253597220, 1418420260, 1757036580, 1991786532, 2260353060, 2562080804, 2877702180, 3125305380, 
1988862469, 2557190661, 0, 1757028422, 1991778374, 2260344902, 2562072646, 2877694022, 3123208262, 
2562343431, 0, 2342789224, 2554994792, 2877562984, 3125289064, 0, 2875465866, 3125158026, 
840351674468990988, 2875465866, 3125158026, 837961482791755784, 2342789224, 2554994792, 2877562984, 3125289064, 0, 
2875465866, 3127124106, 840344674244960264, 2875465866, 3127124106, 226658874596745219, 1757028422, 1991778374, 2260344902, 
2562072646, 2877694022, 3123208262, 2562343431, 0, 2342789224, 2561941608, 2877562984, 3125289064, 
0, 2875465866, 3125158026, 840351656251170829, 2875465866, 3125158026, 838559589772640265, 2342789224, 2561941608, 
2877562984, 3125289064, 0, 2875465866, 3127124106, 840346983362543625, 2875465866, 3127124106, 227261636248436740, 
1253597220, 1418420260, 1757036580, 1991786532, 2260353060, 2562080804, 2877702180, 3125305380, 1988862469, 
2557190661, 0, 1757028422, 1991778374, 2260344902, 2562072646, 2877694022, 3123208262, 2562343431, 
0, 2342789224, 2554994792, 2877562984, 3125289064, 0, 2875465866, 3125158026, 840351674433478669, 
2875465866, 3125158026, 838559617046102025, 2342789224, 2554994792, 2877562984, 3125289064, 0, 2875465866, 
3127124106, 840347010636005385, 2875465866, 3127124106, 227261681704206340, 1757028422, 1991778374, 2260344902, 2562072646, 
2877694022, 3123208262, 2562343431, 0, 2342789224, 2561941608, 2877562984, 3125289064, 0, 
2875465866, 3125158026, 772197200108814345, 2875465866, 3125158026, 839157733118140426, 2342789224, 2561941608, 2877562984, 
3125289064, 0, 2875465866, 3127124106, 840349328844742666, 2875465866, 3127124106, 227862125111648261, 716727298, 
847995906, 1253597698, 1418420738, 1757037058, 1991787010, 2260353538, 2562081282, 2877702658, 3125305858, 
1420527107, 1988862979, 2557191171, 0, 1253597220, 1418420260, 1757036580, 1991786532, 2260353060, 
2562080804, 2877702180, 3125305380, 1988862469, 2557190661, 0, 1757028422, 1991778374, 2260344902, 
2562072646, 2877694022, 3123208262, 2562343431, 0, 2342789224, 2554994792, 2877562984, 3125289064, 
0, 2875465866, 3125158026, 840351674468990989, 2875465866, 3125158026, 838559617117126665, 2342789224, 2554994792, 
2877562984, 3125289064, 0, 2875465866, 3127124106, 840347010707030025, 2875465866, 3127124106, 227261681846255620, 
1757028422, 1991778374, 2260344902, 2562072646, 2877694022, 3123208262, 2562343431, 0, 2342789224, 
2561941608, 2877562984, 3125289064, 0, 2875465866, 3125158026, 772197200250863625, 2875465866, 3125158026, 
839157733224677386, 2342789224, 2561941608, 2877562984, 3125289064, 0, 2875465866, 3127124106, 840349328951279626, 
2875465866, 3127124106, 227862125289209861, 1253597220, 1418420260, 1757036580, 1991786532, 2260353060, 2562080804, 
2877702180, 3125305380, 1988862469, 2557190661, 0, 1757028422, 1991778374, 2260344902, 2562072646, 
2877694022, 3123208262, 2562343431, 0, 2342789224, 2554994792, 2877562984, 3125289064, 0, 
2875465866, 3125158026, 772197227524325385, 2875465866, 3125158026, 839157751406985226, 2342789224, 2554994792, 2877562984, 
3125289064, 0, 2875465866, 3127124106, 840349347133587466, 2875465866, 3127124106, 227862152562671621, 1757028422, 
1991778374, 2260344902, 2562072646, 2877694022, 3123208262, 2562343431, 0, 2342789224, 2561941608, 
2877562984, 3125289064, 0, 2875465866, 3125158026, 160908610686222340, 2875465866, 3125158026, 160312812822921221, 
2342789224, 2561941608, 2877562984, 3125289064, 0, 2875465866, 3127124106, 160908610686222341, 2875465866, 
3127124106, 228462605096779782]
theorem support6Case2 : acceptPacked supportBank6 bank6[2]! support6Words2 = true := by decide +kernel
#print axioms support6Case2
end C8Skeleton

namespace C8Skeleton

theorem support6_cases (i : Fin bank6.length) :
    ∃ cert : CompletionCert,
      cert.check supportBank6 bank6[i.val]! (missingEdges bank6[i.val]!) = true := by
  have li : i.val < 3 := i.isLt
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with h | h | h
  · simpa only [h] using acceptPacked_ok support6Case0
  · simpa only [h] using acceptPacked_ok support6Case1
  · simpa only [h] using acceptPacked_ok support6Case2

theorem bank6_symm (i : Fin bank6.length) :
    ∀ a b, a < bank6[i.val]!.length → b < bank6[i.val]!.length →
      adj bank6[i.val]! a b = adj bank6[i.val]! b a := by
  have li : i.val < 3 := i.isLt
  intro a b ha hb
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with h | h | h
  · rw [h] at ha hb ⊢
    have test : ∀ a b : Fin 12, adj bank6[0]! a.val b.val = adj bank6[0]! b.val a.val := by decide +kernel
    exact test ⟨a,ha⟩ ⟨b,hb⟩
  · rw [h] at ha hb ⊢
    have test : ∀ a b : Fin 12, adj bank6[1]! a.val b.val = adj bank6[1]! b.val a.val := by decide +kernel
    exact test ⟨a,ha⟩ ⟨b,hb⟩
  · rw [h] at ha hb ⊢
    have test : ∀ a b : Fin 12, adj bank6[2]! a.val b.val = adj bank6[2]! b.val a.val := by decide +kernel
    exact test ⟨a,ha⟩ ⟨b,hb⟩

theorem support6_atlas {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 12)
    (spokeH : ∀ j, j < 6 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ∃ (i : Fin bank6.length) (R : Realized G spoke 6 bank6[i.val]!),
      ∃ r, r.length = 12 ∧
        (∀ a b, a < 12 → b < 12 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < supportBank6.length ∧ isomorphic r supportBank6[j]! perm = true := by
  have ex : ∃ i : Fin bank6.length, Nonempty (Realized G spoke 6 bank6[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 6 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := support6_cases i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank6_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

#print axioms support6_cases
#print axioms support6_atlas

end C8Skeleton
