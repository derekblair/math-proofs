import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! Minimal paired scaffolds, their finite certificates and transport through six matched edges. -/

namespace C6Skeleton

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
  let P := decode 6 w
  distinct P && P.all (· < g.length) &&
    (List.range 6).all (fun i => adj g P[i]! P[(i+1)%6]!)

def isomorphic (g h : Graph) (p : Nat) : Bool :=
  let n := g.length
  let P := decode n p
  n == h.length && distinct P && P.all (· < n) &&
    (List.range (n/2)).all (fun i => P[2*i]! / 2 == P[2*i+1]! / 2) &&
    (List.range n).all (fun i =>
      (List.range n).all (fun j => adj g i j == adj h P[i]! P[j]!))

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton

namespace C6Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def bank1 : List Graph := [[2, 1]]

def startFrom (g : Graph) : Graph :=
  add ((g.map fun r => r % (2^g.length)) ++ [0, 0]) g.length (g.length + 1)

def bank2 : List Graph := [[2, 5, 10, 4]]
def bank3 : List Graph := [[2, 21, 10, 20, 42, 16], [2, 21, 10, 36, 34, 24], [2, 21, 26, 4, 38, 16]]
def bank4 : List Graph := [[2, 85, 10, 84, 42, 144, 138, 96], [2, 85, 10, 84, 106, 16, 154, 64], [2, 85, 90, 4, 102, 16, 150, 64], [6, 81, 9, 84, 42, 144, 138, 96]]
def bank5 : List Graph := [[342, 1, 345, 4, 357, 16, 405, 64, 597, 256]]
def bank6 : List Graph := []
theorem covered_2_0 : Covers 2 bank2 0 (startFrom bank1[0]!) :=
  Cert.sound (Cert.fork (Cert.iso 0 12801) (Cert.iso 0 8961) (Cert.iso 0 12816) (Cert.iso 0 8976)) (by decide +kernel)
theorem stage_2 (i : Fin bank1.length) : Covers 2 bank2 0 (startFrom bank1[i.val]!) := by
  have bound : i.val < 1 := i.isLt
  have h0 : i.val=0 := by omega
  simpa only [h0] using covered_2_0
theorem covered_3_0 : Covers 3 bank3 0 (startFrom bank2[0]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.iso 0 5505315) (Cert.iso 1 4522275) (Cert.iso 1 83250) (Cert.cyc 4534800)) (Cert.fork (Cert.iso 1 5505315) (Cert.iso 0 4522275) (Cert.cyc 5517840) (Cert.iso 1 1066290)) (Cert.fork (Cert.iso 2 5517840) (Cert.iso 0 3298320) (Cert.iso 0 5517840) (Cert.iso 1 5517840)) (Cert.fork (Cert.iso 0 2315280) (Cert.iso 2 4534800) (Cert.iso 1 4534800) (Cert.iso 0 4534800))) (by decide +kernel)
theorem stage_3 (i : Fin bank2.length) : Covers 3 bank3 0 (startFrom bank2[i.val]!) := by
  have bound : i.val < 1 := i.isLt
  have h0 : i.val=0 := by omega
  simpa only [h0] using covered_3_0
theorem covered_4_0 : Covers 4 bank4 0 (startFrom bank3[0]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 6435856) (Cert.fork (Cert.cyc 6566416) (Cert.iso 0 1728127813) (Cert.cyc 4548385) (Cert.cyc 6771728)) (Cert.fork (Cert.cyc 6566416) (Cert.cyc 4678433) (Cert.cyc 4547361) (Cert.cyc 6771728)) (Cert.cyc 6763024)) (Cert.fork (Cert.fork (Cert.iso 0 1979786053) (Cert.cyc 7614992) (Cert.cyc 7754768) (Cert.cyc 4552225)) (Cert.cyc 7484432) (Cert.cyc 7746064) (Cert.fork (Cert.cyc 4616993) (Cert.cyc 7614992) (Cert.cyc 7754768) (Cert.cyc 4551457))) (Cert.fork (Cert.fork (Cert.iso 1 1979786053) (Cert.cyc 6767393) (Cert.cyc 6636321) (Cert.cyc 4552225)) (Cert.cyc 6759233) (Cert.fork (Cert.iso 1 1985229328) (Cert.cyc 6767393) (Cert.cyc 6636321) (Cert.iso 0 1985229328)) (Cert.fork (Cert.cyc 4616993) (Cert.cyc 6767393) (Cert.cyc 6636321) (Cert.cyc 4551457))) (Cert.fork (Cert.cyc 7742273) (Cert.fork (Cert.cyc 7750433) (Cert.iso 1 1728127813) (Cert.cyc 4548385) (Cert.cyc 7684897)) (Cert.fork (Cert.cyc 7750433) (Cert.cyc 4678433) (Cert.cyc 4547361) (Cert.cyc 7684897)) (Cert.fork (Cert.cyc 7750433) (Cert.iso 1 1733571088) (Cert.iso 0 1733571088) (Cert.cyc 7684897)))) (by decide +kernel)
theorem covered_4_1 : Covers 4 bank4 0 (startFrom bank3[1]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 24532018) (Cert.cyc 6767922) (Cert.cyc 6631952) (Cert.cyc 6771728)) (Cert.fork (Cert.cyc 7750962) (Cert.iso 3 846615568) (Cert.cyc 6631952) (Cert.cyc 6771728)) (Cert.cyc 6509584) (Cert.cyc 6763024)) (Cert.fork (Cert.fork (Cert.iso 3 594957328) (Cert.cyc 6767922) (Cert.cyc 7754768) (Cert.cyc 7680528)) (Cert.fork (Cert.cyc 7750962) (Cert.iso 0 276190258) (Cert.cyc 7754768) (Cert.cyc 7680528)) (Cert.cyc 7746064) (Cert.cyc 7558160)) (Cert.fork (Cert.cyc 6436161) (Cert.fork (Cert.cyc 6574881) (Cert.iso 0 846615568) (Cert.cyc 4548385) (Cert.cyc 6771489)) (Cert.fork (Cert.cyc 6574881) (Cert.cyc 4678433) (Cert.cyc 4547361) (Cert.cyc 6771489)) (Cert.cyc 6763841)) (Cert.fork (Cert.fork (Cert.iso 0 594957328) (Cert.cyc 7623457) (Cert.cyc 7754529) (Cert.cyc 4552225)) (Cert.cyc 7484737) (Cert.cyc 7746881) (Cert.fork (Cert.cyc 4616993) (Cert.cyc 7623457) (Cert.cyc 7754529) (Cert.cyc 4551457)))) (by decide +kernel)
theorem covered_4_2 : Covers 4 bank4 0 (startFrom bank3[2]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.fork (Cert.iso 1 24532018) (Cert.cyc 6767120) (Cert.cyc 6636048) (Cert.cyc 6771728)) (Cert.cyc 6759440) (Cert.cyc 6497296) (Cert.cyc 6763024)) (Cert.fork (Cert.cyc 7742480) (Cert.fork (Cert.cyc 7750160) (Cert.iso 1 276190258) (Cert.cyc 7754768) (Cert.cyc 7684624)) (Cert.cyc 7746064) (Cert.cyc 7545872)) (Cert.fork (Cert.fork (Cert.iso 2 1985229328) (Cert.iso 1 587298373) (Cert.iso 1 19101253) (Cert.cyc 6771745)) (Cert.fork (Cert.iso 1 594936133) (Cert.iso 1 846615568) (Cert.cyc 4548385) (Cert.cyc 6771745)) (Cert.fork (Cert.iso 1 24519493) (Cert.cyc 4678433) (Cert.cyc 4547361) (Cert.cyc 6771745)) (Cert.cyc 6763073)) (Cert.fork (Cert.fork (Cert.iso 1 594957328) (Cert.iso 1 846594373) (Cert.cyc 7754785) (Cert.cyc 4552225)) (Cert.fork (Cert.iso 1 838956613) (Cert.iso 2 1733571088) (Cert.cyc 7754785) (Cert.iso 1 270759493)) (Cert.cyc 7746113) (Cert.fork (Cert.cyc 4616993) (Cert.iso 1 276177733) (Cert.cyc 7754785) (Cert.cyc 4551457)))) (by decide +kernel)
theorem stage_4 (i : Fin bank3.length) : Covers 4 bank4 0 (startFrom bank3[i.val]!) := by
  have bound : i.val < 3 := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h0 | h1 | h2
  · simpa only [h0] using covered_4_0
  · simpa only [h1] using covered_4_1
  · simpa only [h2] using covered_4_2
theorem covered_5_0 : Covers 5 bank5 0 (startFrom bank4[0]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 8533008) (Cert.fork (Cert.cyc 8663568) (Cert.cyc 6506785) (Cert.cyc 8746512) (Cert.cyc 8999952)) (Cert.fork (Cert.cyc 8663568) (Cert.cyc 4817697) (Cert.cyc 8746512) (Cert.cyc 8999952)) (Cert.cyc 8991248)) (Cert.fork (Cert.fork (Cert.cyc 6506529) (Cert.cyc 9712144) (Cert.cyc 9982992) (Cert.cyc 9795088)) (Cert.cyc 9581584) (Cert.cyc 9974288) (Cert.fork (Cert.cyc 4756257) (Cert.cyc 9712144) (Cert.cyc 9982992) (Cert.cyc 9795088))) (Cert.fork (Cert.fork (Cert.cyc 6506529) (Cert.cyc 8995617) (Cert.cyc 8733473) (Cert.cyc 4560929)) (Cert.cyc 8987457) (Cert.fork (Cert.cyc 8673121) (Cert.cyc 8995617) (Cert.cyc 8733473) (Cert.cyc 9000801)) (Cert.fork (Cert.cyc 4756257) (Cert.cyc 8995617) (Cert.cyc 8733473) (Cert.cyc 4559649))) (Cert.fork (Cert.cyc 9970497) (Cert.fork (Cert.cyc 9978657) (Cert.cyc 6506785) (Cert.cyc 4557089) (Cert.cyc 9782049)) (Cert.fork (Cert.cyc 9978657) (Cert.cyc 4817697) (Cert.cyc 4555553) (Cert.cyc 9782049)) (Cert.fork (Cert.cyc 9978657) (Cert.cyc 9721697) (Cert.cyc 9983841) (Cert.cyc 9782049)))) (by decide +kernel)
theorem covered_5_1 : Covers 5 bank5 0 (startFrom bank4[1]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 8533008) (Cert.fork (Cert.cyc 8663568) (Cert.cyc 8996368) (Cert.cyc 8734224) (Cert.cyc 8999952)) (Cert.cyc 8610832) (Cert.cyc 8991248)) (Cert.fork (Cert.fork (Cert.cyc 9979408) (Cert.cyc 9712144) (Cert.cyc 9982992) (Cert.cyc 9782800)) (Cert.cyc 9581584) (Cert.cyc 9974288) (Cert.cyc 9659408)) (Cert.fork (Cert.cyc 8533569) (Cert.cyc 8987457) (Cert.fork (Cert.cyc 8676129) (Cert.cyc 8995617) (Cert.cyc 8733473) (Cert.cyc 9000033)) (Cert.cyc 8992321)) (Cert.fork (Cert.cyc 9970497) (Cert.cyc 9582145) (Cert.cyc 9975361) (Cert.fork (Cert.cyc 9978657) (Cert.cyc 9724705) (Cert.cyc 9983073) (Cert.cyc 9782049)))) (by decide +kernel)
theorem covered_5_2 : Covers 5 bank5 0 (startFrom bank4[2]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 8545296) (Cert.cyc 8987664) (Cert.cyc 8594448) (Cert.cyc 8991248)) (Cert.fork (Cert.cyc 9970704) (Cert.cyc 9593872) (Cert.cyc 9974288) (Cert.cyc 9643024)) (Cert.fork (Cert.fork (Cert.fork (Cert.iso 0 654820258305) (Cert.cyc 9004065) (Cert.cyc 8872993) (Cert.cyc 9008673)) (Cert.cyc 8996385) (Cert.cyc 8734241) (Cert.cyc 8999969)) (Cert.cyc 8988225) (Cert.cyc 8595009) (Cert.cyc 8991297)) (Cert.fork (Cert.cyc 9971265) (Cert.fork (Cert.cyc 9979425) (Cert.fork (Cert.cyc 9987105) (Cert.iso 0 590395748865) (Cert.cyc 9991713) (Cert.cyc 9921569)) (Cert.cyc 9983009) (Cert.cyc 9782817)) (Cert.cyc 9974337) (Cert.cyc 9643585))) (by decide +kernel)
theorem covered_5_3 : Covers 5 bank5 0 (startFrom bank4[3]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 8533008) (Cert.fork (Cert.cyc 2720784) (Cert.cyc 8995616) (Cert.cyc 8746512) (Cert.cyc 2708496)) (Cert.fork (Cert.cyc 2327568) (Cert.cyc 8995616) (Cert.cyc 8746512) (Cert.cyc 8999952)) (Cert.cyc 8991760)) (Cert.fork (Cert.fork (Cert.cyc 9978656) (Cert.cyc 2659344) (Cert.cyc 2642960) (Cert.cyc 9795088)) (Cert.cyc 9581584) (Cert.cyc 9974800) (Cert.fork (Cert.cyc 9978656) (Cert.cyc 2331664) (Cert.cyc 9982992) (Cert.cyc 9795088))) (Cert.fork (Cert.fork (Cert.cyc 2312208) (Cert.cyc 2659344) (Cert.cyc 2642960) (Cert.cyc 9000801)) (Cert.cyc 8987457) (Cert.fork (Cert.cyc 2327568) (Cert.cyc 6523201) (Cert.cyc 6522177) (Cert.cyc 9000801)) (Cert.cyc 2332688)) (Cert.fork (Cert.cyc 9970497) (Cert.fork (Cert.cyc 2720784) (Cert.cyc 2312464) (Cert.cyc 9983841) (Cert.cyc 2708496)) (Cert.cyc 2328848) (Cert.fork (Cert.cyc 6527041) (Cert.cyc 2331664) (Cert.cyc 9983841) (Cert.cyc 6526273)))) (by decide +kernel)
theorem stage_5 (i : Fin bank4.length) : Covers 5 bank5 0 (startFrom bank4[i.val]!) := by
  have bound : i.val < 4 := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h0 | h1 | h2 | h3
  · simpa only [h0] using covered_5_0
  · simpa only [h1] using covered_5_1
  · simpa only [h2] using covered_5_2
  · simpa only [h3] using covered_5_3
theorem covered_6_0 : Covers 6 bank6 0 (startFrom bank5[0]!) :=
  Cert.sound (Cert.fork (Cert.fork (Cert.cyc 10651200) (Cert.cyc 11216448) (Cert.cyc 10692160) (Cert.cyc 11219520)) (Cert.fork (Cert.cyc 12199488) (Cert.cyc 11699776) (Cert.cyc 12202560) (Cert.cyc 11740736)) (Cert.fork (Cert.cyc 6564368) (Cert.cyc 4373008) (Cert.cyc 4340240) (Cert.cyc 2341392)) (Cert.fork (Cert.cyc 4369168) (Cert.cyc 6564624) (Cert.cyc 2337552) (Cert.cyc 4340496))) (by decide +kernel)
theorem stage_6 (i : Fin bank5.length) : Covers 6 bank6 0 (startFrom bank5[i.val]!) := by
  have bound : i.val < 1 := i.isLt
  have h0 : i.val=0 := by omega
  simpa only [h0] using covered_6_0
end C6Skeleton
namespace C6Skeleton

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
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6 := by
  let P := decode 6 w
  change (distinct P && P.all (· < g.length) &&
    (List.range 6).all (fun i => adj g P[i]! P[(i+1)%6]!)) = true at h
  simp only [Bool.and_eq_true] at h
  have hlen : P.length = 6 := by simp [P, decode]
  let ix (i : Fin 6) : Fin P.length := ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have bounded (i : Fin 6) : P.get (ix i) < g.length := by
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 _ (List.get_mem P (ix i)))
  let label (i : Fin 6) : Fin g.length := ⟨P.get (ix i), bounded i⟩
  let v (i : Fin 6) : V := lab (label i)
  have inj : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    have hw : P.get (ix i) = P.get (ix j) := congrArg Fin.val (lab.injective hij)
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp (distinct_nodup h.1.1) hw)
  have bangs (i : Fin 6) : P[i.val]! = P.get (ix i) := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (ix i).isLt, ix]
  have adjacent (i : Fin 6) : G.Adj (v i) (v (i+1)) := by
    apply respect
    change adj g (P.get (ix i)) (P.get (ix (i+1))) = true
    rw [← bangs i, ← bangs (i+1), Fin.val_add]
    exact List.all_eq_true.mp h.2 _ (List.mem_range.mpr i.isLt)
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 6)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y hxy
  rcases SimpleGraph.cycleGraph_adj.mp hxy with hl | hr
  · have ex : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hl)
    rw [ex]
    exact (adjacent y).symm
  · have ey : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hr)
    rw [ey]
    exact adjacent x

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

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton

namespace C6Skeleton

@[simp] theorem length_add (g : Graph) (x y : Nat) : (add g x y).length = g.length := by
  simp [add]

theorem row_add (g : Graph) (x y i : Nat) (hi : i < g.length) :
    (add g x y)[i]! =
      if i == x then g[i]! ||| (2^y)
      else if i == y then g[i]! ||| (2^x)
      else g[i]! := by
  have hr : i < (List.range g.length).length := by simpa using hi
  simp [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hr, add]

theorem adj_add_true {g : Graph} {x y i j : Nat} (hi : i < g.length)
    (ha : adj (add g x y) i j = true) :
    adj g i j = true ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  unfold adj at ha ⊢
  rw [row_add g x y i hi] at ha
  by_cases hx : i = x
  · have he : (i == x) = true := beq_iff_eq.mpr hx
    rw [he] at ha
    simp only [ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at ha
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
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.testBit_or,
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

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton

namespace C6Skeleton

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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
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
    · simp only [Realized.appendLab, ite_eq_left a, ite_eq_left b] at hh
      exact R.injective i j a b hh
    · simp only [Realized.appendLab, ite_eq_left a, ite_eq_right b] at hh
      obtain ⟨k,hk,he⟩ := R.in_range a
      rw [he] at hh
      have ee := inj k j (by omega) (by omega) hh
      omega
    · simp only [Realized.appendLab, ite_eq_right a, ite_eq_left b] at hh
      obtain ⟨k,hk,he⟩ := R.in_range b
      rw [he] at hh
      have ee := inj i k (by omega) (by omega) hh
      omega
    · simp only [Realized.appendLab, ite_eq_right a, ite_eq_right b] at hh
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
        simpa only [Realized.appendLab,ite_eq_left ix,ite_eq_left ja] using ex
      · unfold adj at ht
        rw [row_append_zero k i (by omega) (by rw [ss] at hi; omega)] at ht
        simp at ht
    · have h0 : ¬(2*m < 2*m) := by omega
      have h1 : ¬(2*m+1 < 2*m) := by omega
      simpa only [Realized.appendLab,sz,ite_eq_right h0,ite_eq_right h1] using last
    · have h0 : ¬(2*m < 2*m) := by omega
      have h1 : ¬(2*m+1 < 2*m) := by omega
      simpa only [Realized.appendLab,sz,ite_eq_right h0,ite_eq_right h1] using last.symm
  · intro k hk
    by_cases ho : k < m
    · obtain ⟨i,hi,hs⟩ := R.sameSpoke k ho
      have ha : 2*k < g.length := by omega
      have hb : 2*k+1 < g.length := by omega
      exact ⟨i,by omega,by simpa only [Realized.appendLab,ite_eq_left ha,ite_eq_left hb] using hs⟩
    · have h : k=m := by omega
      subst k
      have ha : ¬2*m < g.length := by omega
      have hb : ¬2*m+1 < g.length := by omega
      exact ⟨m,by omega,Or.inl ⟨by simp [Realized.appendLab,ha],by simp [Realized.appendLab,hb]⟩⟩

end C6Skeleton

namespace C6Skeleton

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

end C6Skeleton

namespace C6Skeleton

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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    (cv : Covers (m+1) bank 0 (startFrom g)) :
    ∃ i : Fin bank.length, Nonempty (Realized G spoke (m+1) bank[i.val]!) := by
  let initial := R.append inj (sub (spokeH m (by omega)))
  obtain ⟨h, ex, ⟨rh⟩⟩ := initial.completes spokeH strong free m 0 (startFrom g) (by omega)
  obtain ⟨j,perm,hj,his⟩ := cv.complete ex
  obtain ⟨E⟩ := isomorphic_sound his
  exact ⟨⟨j,hj⟩,⟨rh.relabel E⟩⟩

end C6Skeleton

namespace C6Skeleton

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
    (inj : InjectiveOnPrefix spoke 10)
    (spokeH : ∀ j, j < 5 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ c l : Fin 5 → V,
      Function.Injective c ∧ Function.Injective l ∧
      (∀ i j, c i ≠ l j) ∧
      (∀ i j, i ≠ j → G.Adj (c i) (c j)) ∧
      (∀ i, H.Adj (c i) (l i)) := by
  have injTo (k : Nat) (hk : k ≤ 5) : InjectiveOnPrefix spoke (2*k) :=
    fun i j hi hj h => inj i j (by omega) (by omega) h
  have hTo (k : Nat) (hk : k ≤ 5) :
      ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
    fun j hj => spokeH j (by omega)
  let r1 := startOne spoke (injTo 1 (by decide)) (sub (spokeH 0 (by decide)))
  obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by decide)) (hTo 2 (by decide)) sub strong free
    (stage_2 ⟨0,by decide⟩)
  obtain ⟨i3,⟨r3⟩⟩ := nextStage r2 (injTo 3 (by decide)) (hTo 3 (by decide)) sub strong free (stage_3 i2)
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by decide)) (hTo 4 (by decide)) sub strong free (stage_4 i3)
  obtain ⟨i5,⟨r5⟩⟩ := nextStage r4 (injTo 5 (by decide)) (hTo 5 (by decide)) sub strong free (stage_5 i4)
  have hi : i5.val < 1 := i5.isLt
  have iz : i5.val=0 := by omega
  have r : Realized G spoke 5 bank5[0]! := by simpa only [iz] using r5
  let c (i : Fin 5) := r.lab (2*i.val)
  let l (i : Fin 5) := r.lab (2*i.val+1)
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
  · have checked : ∀ i j : Fin 5, i ≠ j →
        adj bank5[0]! (2*i.val) (2*j.val) = true := by decide
    intro i j e
    exact r.edge _ _ (by have := i.isLt; omega) (by have := j.isLt; omega) (checked i j e)
  · intro i
    exact r.before_adj spokeH i.isLt

end C6Skeleton

namespace C6Skeleton

theorem no_six_pairs {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 12)
    (spokeH : ∀ j, j < 6 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) : False := by
  have injTo (k : Nat) (hk : k ≤ 6) : InjectiveOnPrefix spoke (2*k) :=
    fun i j hi hj h => inj i j (by omega) (by omega) h
  have hTo (k : Nat) (hk : k ≤ 6) :
      ∀ j, j < k → H.Adj (spoke (2*j)) (spoke (2*j+1)) :=
    fun j hj => spokeH j (by omega)
  let r1 := startOne spoke (injTo 1 (by decide)) (sub (spokeH 0 (by decide)))
  obtain ⟨i2,⟨r2⟩⟩ := nextStage r1 (injTo 2 (by decide)) (hTo 2 (by decide)) sub strong free
    (stage_2 ⟨0,by decide⟩)
  obtain ⟨i3,⟨r3⟩⟩ := nextStage r2 (injTo 3 (by decide)) (hTo 3 (by decide)) sub strong free (stage_3 i2)
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by decide)) (hTo 4 (by decide)) sub strong free (stage_4 i3)
  obtain ⟨i5,⟨r5⟩⟩ := nextStage r4 (injTo 5 (by decide)) (hTo 5 (by decide)) sub strong free (stage_5 i4)
  obtain ⟨i6,_⟩ := nextStage r5 inj spokeH sub strong free (stage_6 i5)
  have ni : i6.val < 0 := i6.isLt
  omega

end C6Skeleton
