import Mathlib
import Mathlib.Tactic.FinCases
import Lean
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise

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

#print axioms C6Skeleton.isomorphic_sound

namespace C6Skeleton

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

end C6Skeleton

#print axioms C6Skeleton.adj_add_true
#print axioms C6Skeleton.row_append_zero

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

#print axioms C6Skeleton.PairIso.same_pair_iff
#print axioms C6Skeleton.Realized.before_adj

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

#print axioms C6Skeleton.Realized.relabel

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
#print axioms C6Skeleton.actual_scaffold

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

#print axioms no_six_pairs
end C6Skeleton

set_option linter.unusedSectionVars false

open Finset

namespace C6HairyFiveCover

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj]
variable (c l : Fin 5 ↪ V)

def Core (v : V) : Prop := ∃ i, v = c i
def Strong (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v
theorem ambient_cycle (v : Fin 6 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 6, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 6)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

theorem core_perm_at (i j t : Fin 5) (h : i ≠ j) (ht : t ≠ 0) :
    ∃ p : Fin 5 ≃ Fin 5, p 0 = i ∧ p t = j := by
  let a := Equiv.swap (0 : Fin 5) i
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

theorem sees_one_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (l i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0,h2⟩ := core_perm_at i j 2 h (by decide)
  let v : Fin 6 → V := ![x, l i, c (p 0), c (p 1), c (p 2), l j]
  have neq (k t : Fin 5) (hkt : k ≠ t) : c (p k) ≠ c (p t) := by
    intro he
    exact hkt (p.injective (c.injective he))
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩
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
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · exact hi
  · simpa [v, h0] using (spoke i).symm
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · simpa [v, h2] using spoke j
  · exact hj.symm

#print axioms sees_one_leaf

theorem two_cores (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (c i)) (hj : G.Adj x (c j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 4 h (by decide)
  let v : Fin 6 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), c (p 4)]
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩
  
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · exact adjP 3 4 (by decide)
  · simpa [v, ht] using hj.symm

theorem core_leaf (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : G.Adj x (c i)) (hj : G.Adj x (l j)) : i = j := by
  by_contra h
  obtain ⟨p, h0, ht⟩ := core_perm_at i j 3 h (by decide)
  let v : Fin 6 → V := ![x, c (p 0), c (p 1), c (p 2), c (p 3), l j]
  have nox (k : Fin 5) : x ≠ c k := fun e => hx ⟨k,e⟩
  have hxj : x ≠ l j := hj.ne
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, nox, fun k => (nox k).symm, hxj, Ne.symm hxj, sep, fun k m => (sep k m).symm, c.injective.eq_iff,
        p.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v inj
  have adjP (k t : Fin 5) (ht : k ≠ t) : G.Adj (c (p k)) (c (p t)) :=
    clique (p k) (p t) (fun e => ht (p.injective e))
  intro k
  fin_cases k
  · simpa [v, h0] using hi
  · exact adjP 0 1 (by decide)
  · exact adjP 1 2 (by decide)
  · exact adjP 2 3 (by decide)
  · simpa [v, ht] using spoke j
  · exact hj.symm

def Meets (x : V) (i : Fin 5) : Prop := G.Adj x (c i) ∨ G.Adj x (l i)

theorem at_most_one_pair (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {x : V} (hx : ¬ Core c x) (i j : Fin 5)
    (hi : Meets G c l x i) (hj : Meets G c l x j) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact two_cores G c l sep clique spoke free hx i j hi hj
  · exact core_leaf G c l sep clique spoke free hx i j hi hj
  · exact (core_leaf G c l sep clique spoke free hx j i hj hi).symm
  · exact sees_one_leaf G c l sep clique spoke free hx i j hi hj

theorem unbounded_cover (hHG : H ≤ G) (sep : ∀ i j, c i ≠ l j)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    (strong : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → Strong G.Adj x y u v) :
    ∀ ⦃x y⦄, H.Adj x y → Core c x ∨ Core c y := by
  classical
  intro x y h
  by_contra hno
  have hx : ¬ Core c x := fun e => hno (Or.inl e)
  have hy : ¬ Core c y := fun e => hno (Or.inr e)
  let C (z : V) := (univ : Finset (Fin 5)).filter (Meets G c l z)
  have cardC (z : V) (hz : ¬ Core c z) : (C z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact at_most_one_pair G c l sep clique (fun i => hHG (spoke i)) free hz i j
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hits : (univ : Finset (Fin 5)) ⊆ C x ∪ C y := by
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

end C6HairyFiveCover
namespace C6CoreCount
open Finset

/-- A five-clique covering all edges of H yields the sharp C6 bound by counting
incident ambient edges, without requiring the five-clique edges in H. -/
theorem card_edges_le {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 5 ↪ V) (Δ : ℕ)
    (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (hd : 4 ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = c i) ∨ (∃ i, y = c i)) :
    H.edgeFinset.card ≤ 5 * Δ - 10 := by
  classical
  let internal := ((univ : Finset (Fin 5)).product univ).filter fun ij => ij.1 < ij.2
  have h10 : internal.card = 10 := by decide
  let EI : Finset (Sym2 V) := internal.image fun ij => s(c ij.1, c ij.2)
  have cardI : EI.card ≤ 10 := Finset.card_image_le.trans_eq h10
  let outside (i : Fin 5) :=
    (G.neighborFinset (c i)).filter fun x => ¬ ∃ j, x = c j
  have countOutside (i : Fin 5) : (outside i).card ≤ Δ - 4 := by
    let inside := (G.neighborFinset (c i)).filter fun x => ∃ j, x = c j
    let K := ((univ : Finset (Fin 5)).erase i).map c
    have Kcard : K.card = 4 := by
      rw [show K = ((univ : Finset (Fin 5)).erase i).map c from rfl,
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
  let Q := (univ : Finset (Fin 5)).sigma outside
  let EO : Finset (Sym2 V) := Q.image fun t => s(c t.1, t.2)
  have cardO : EO.card ≤ 5 * (Δ - 4) := by
    apply Finset.card_image_le.trans
    rw [show Q = (univ : Finset (Fin 5)).sigma outside from rfl, card_sigma]
    calc
      _ ≤ ∑ _i : Fin 5, (Δ - 4) := Finset.sum_le_sum fun i _ => countOutside i
      _ = _ := by simp
  have dist (x : V) (i : Fin 5) (hx : ¬ ∃ j, x = c j)
      (h : G.Adj (c i) x) : s(c i,x) ∈ EO := by
    exact mem_image.mpr ⟨⟨i,x⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, hx⟩⟩, rfl⟩
  have both (i j : Fin 5) (h : G.Adj (c i) (c j)) : s(c i,c j) ∈ EI := by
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
end C6CoreCount

namespace C6Skeleton

theorem card_edges_le_of_matching_five {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    (endpoint : Fin 5 → Bool → V)
    (disjoint : Function.Injective (fun e : Fin 5 × Bool => endpoint e.1 e.2))
    (hedge : ∀ i, H.Adj (endpoint i false) (endpoint i true))
    (Δ : ℕ) (hd : 4 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ) :
    H.edgeFinset.card ≤ 5 * Δ - 10 := by
  let pair (i : Nat) : Fin 5 × Bool :=
    (⟨(i/2)%5,Nat.mod_lt _ (by decide)⟩,decide (i%2=1))
  let s (i : Nat) := endpoint (pair i).1 (pair i).2
  have inj : InjectiveOnPrefix s 10 := by
    intro i j hi hj h
    have he : pair i = pair j := disjoint h
    have p := congrArg (fun x : Fin 5 × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%5 = (j/2)%5 at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<5),Nat.mod_eq_of_lt (by omega : j/2<5)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  have sp (j : Nat) (hj : j < 5) : H.Adj (s (2*j)) (s (2*j+1)) := by
    have a : 2*j/2=j := by omega
    have b : (2*j+1)/2=j := by omega
    have c : (2*j)%2=0 := by omega
    have d : (2*j+1)%2=1 := by omega
    simpa [s,pair,a,b,c,d,Nat.mod_eq_of_lt hj] using hedge ⟨j,hj⟩
  obtain ⟨c,l,ci,li,sep,cl,spoke⟩ := actual_scaffold G H s inj sp sub strong free
  let ce : Fin 5 ↪ V := ⟨c,ci⟩
  let le : Fin 5 ↪ V := ⟨l,li⟩
  have cv := C6HairyFiveCover.unbounded_cover G H ce le sub sep cl spoke free strong
  exact C6CoreCount.card_edges_le G H ce Δ sub cl (fun i => cap (ce i)) hd
    (by intro x y h; exact cv h)

#print axioms card_edges_le_of_matching_five
end C6Skeleton

namespace C6Skeleton

abbrev EdgeIndex := Nat × Nat

def addEdge (g : Graph) (e : EdgeIndex) : Graph := add g e.1 e.2

/-- A sequence of choices forming a C6-free support completion. At each
present choice the new prefix is C6-free; later this follows from being an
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

end C6Skeleton

namespace C6Skeleton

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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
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

end C6Skeleton
namespace C6Skeleton

theorem Completion.from_ambient {V : Type*} {G : SimpleGraph V} {v : Nat → V}
    {n} (inj : InjectiveOnPrefix v n)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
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
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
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

end C6Skeleton
namespace C6Skeleton

def middleBank (m : Nat) : List Graph :=
  if m = 3 then bank3 else bank4

theorem middle_realized_bank {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (m : Nat) (lo : 3 ≤ m) (hi : m ≤ 4)
    (inj : InjectiveOnPrefix spoke (2*m))
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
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
  by_cases h3 : m = 3
  · subst m
    simpa [middleBank] using
      (show ∃ i : Fin bank3.length, Nonempty (Realized G spoke 3 bank3[i.val]!) from ⟨i3,⟨r3⟩⟩)
  have h4 : m = 4 := by omega
  subst m
  obtain ⟨i4,⟨r4⟩⟩ := nextStage r3 (injTo 4 (by omega)) (hTo 4 (by omega)) sub strong free (stage_4 i3)
  simpa [middleBank] using
    (show ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) from ⟨i4,⟨r4⟩⟩)

#print axioms middle_realized_bank

end C6Skeleton

namespace C6Skeleton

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
end C6Skeleton
namespace C6Skeleton

def Certifies (bank : List Graph) (g : Graph) (es : List EdgeIndex) : Prop :=
  ∃ c : CompletionCert, c.check bank g es = true

theorem certifiedCycle {bank g e es} (w : Nat)
    (h : cycleWitness (addEdge g e) w = true)
    (a : Certifies bank g es) : Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨.cycleCut w c, by simpa [CompletionCert.check, h] using hc⟩

theorem certifiedSplit {bank g e es}
    (a : Certifies bank g es) (b : Certifies bank (addEdge g e) es) :
    Certifies bank g (e::es) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨.split c d, by simp [CompletionCert.check,hc,hd]⟩

end C6Skeleton
namespace C6Skeleton
def supportBank3 : List Graph := [[2, 41, 24, 6, 36, 18], [18, 41, 24, 6, 37, 18], [10, 45, 10, 23, 40, 18], [34, 41, 40, 54, 40, 31], [34, 61, 42, 38, 34, 31], [34, 41, 40, 22, 40, 23], [18, 45, 26, 22, 45, 18], [2, 45, 10, 22, 40, 18], [2, 61, 10, 38, 34, 26], [2, 61, 10, 54, 42, 26], [2, 61, 42, 54, 42, 30], [2, 61, 58, 54, 46, 30], [2, 61, 26, 38, 38, 26], [2, 57, 40, 38, 34, 30], [2, 57, 56, 38, 38, 30], [2, 57, 56, 54, 46, 30], [2, 57, 40, 54, 42, 30], [2, 45, 26, 22, 44, 18], [2, 57, 24, 38, 38, 26], [2, 41, 24, 22, 44, 18], [2, 41, 56, 22, 44, 22], [2, 41, 56, 54, 44, 30], [2, 41, 24, 54, 44, 26], [2, 41, 24, 38, 36, 26], [2, 41, 8, 22, 40, 18], [2, 41, 40, 22, 40, 22], [2, 41, 40, 54, 40, 30], [2, 41, 8, 54, 40, 26], [2, 57, 8, 54, 42, 26], [2, 41, 8, 38, 32, 26]]
def supportCert3_0 : CompletionCert := (.split (.split (.split (.cycleCut 5517840 (.split (.split (.split (.split (.split (.leaf 24 2311440) (.leaf 19 2311440)) (.split (.leaf 25 4530960) (.leaf 20 4530960))) (.split (.split (.leaf 27 2311440) (.leaf 22 2311440)) (.split (.leaf 26 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 7 2311440) (.leaf 17 3294480)) (.split (.leaf 18 5514000) (.leaf 14 5514000))) (.split (.split (.leaf 13 4530960) (.leaf 14 4530960)) (.split (.leaf 16 4530960) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 27 87090) (.leaf 13 2315280)) (.split (.leaf 18 2315280) (.leaf 14 2315280))) (.split (.split (.leaf 28 2315280) (.leaf 16 2315280)) (.split (.leaf 16 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 4534800) (.leaf 9 5517840)) (.split (.leaf 12 4534800) (.leaf 10 5517840))) (.split (.split (.leaf 9 2315280) (.leaf 10 4534800)) (.split (.leaf 10 4530960) (.leaf 11 5517840))))))) (.cycleCut 5517840 (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 7 87090)) (.cycleCut 4534800 (.leaf 5 4530960))) (.split (.cycleCut 4534800 (.leaf 8 83250)) (.cycleCut 4534800 (.leaf 3 4530960)))) (.split (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 2 2311440))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 3 4522290))))) (.split (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 13 78420))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 9 87090)))) (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 3 2297940))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 4 4534800)))))))) (.split (.cycleCut 5517840 (.split (.split (.split (.cycleCut 3428880 (.split (.leaf 25 87090) (.leaf 5 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 18 83250)))) (.cycleCut 3294480 (.cycleCut 3428880 (.split (.leaf 5 78420) (.leaf 6 3294480))))) (.split (.split (.cycleCut 3428880 (.split (.leaf 26 87090) (.leaf 3 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 16 87090)))) (.cycleCut 3294480 (.cycleCut 3428880 (.split (.leaf 3 78420) (.leaf 4 3298320))))))) (.cycleCut 5517840 (.split (.cycleCut 4526640 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 18 78405))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 12 83250))))) (.cycleCut 4526640 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 16 78420))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 10 87090))))))))) (.split (.split (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.split (.cycleCut 2315280 (.leaf 19 87090)) (.cycleCut 2438160 (.leaf 5 2311440))) (.split (.cycleCut 2315280 (.leaf 13 83250)) (.cycleCut 2438160 (.leaf 3 2311440))))) (.cycleCut 2311440 (.split (.cycleCut 2442000 (.cycleCut 2315280 (.leaf 22 87090))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 16 83250))))))) (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.split (.cycleCut 4534800 (.leaf 17 87090)) (.cycleCut 4534800 (.leaf 6 5505330))) (.split (.cycleCut 4534800 (.leaf 9 74580)) (.cycleCut 4534800 (.leaf 4 4522290))))) (.cycleCut 2311440 (.split (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 14 78420))) (.cycleCut 4530960 (.cycleCut 4534800 (.leaf 10 83250)))))))) (.split (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 2315280 (.leaf 20 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 14 83250))))) (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 2315280 (.leaf 21 87090))) (.cycleCut 3428880 (.cycleCut 3490320 (.leaf 15 87090))))))) (.cycleCut 5517840 (.split (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 14 78405))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 10 83235))))) (.cycleCut 2311440 (.split (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 15 78420))) (.cycleCut 3428880 (.cycleCut 4534800 (.leaf 11 87090))))))))))
theorem supportChecked3_0 : Certifies supportBank3 bank3[0]! (missingEdges bank3[0]!) := ⟨supportCert3_0, by decide +kernel⟩
def supportCert3_1 : CompletionCert := (.cycleCut 2315280 (.split (.cycleCut 4534800 (.split (.split (.split (.split (.split (.split (.leaf 0 4530960) (.leaf 19 2311440)) (.split (.leaf 19 4530960) (.leaf 20 4530960))) (.split (.split (.leaf 23 4530960) (.leaf 22 2311440)) (.split (.leaf 22 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 7 3294480) (.leaf 17 3294480)) (.split (.leaf 13 5514000) (.leaf 14 5514000))) (.split (.split (.leaf 18 4530960) (.leaf 14 4530960)) (.split (.leaf 16 5514000) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 7 4534800) (.leaf 13 2315280)) (.split (.leaf 17 4534800) (.leaf 14 2315280))) (.split (.split (.leaf 18 2311440) (.leaf 16 2315280)) (.split (.leaf 14 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 5517840) (.leaf 9 5517840)) (.split (.leaf 9 3298320) (.leaf 10 5517840))) (.split (.split (.leaf 12 5517840) (.leaf 10 4534800)) (.split (.leaf 10 5514000) (.leaf 11 5517840)))))) (.split (.split (.cycleCut 5448720 (.split (.cycleCut 5517840 (.leaf 1 4530960)) (.cycleCut 5517840 (.leaf 5 5505330)))) (.cycleCut 5448720 (.split (.cycleCut 5517840 (.leaf 2 3294480)) (.cycleCut 5517840 (.leaf 3 5505330))))) (.split (.cycleCut 5514000 (.split (.cycleCut 5517840 (.leaf 5 3280980)) (.cycleCut 5517840 (.leaf 6 4534800)))) (.cycleCut 5514000 (.split (.cycleCut 5517840 (.leaf 3 3280980)) (.cycleCut 5517840 (.leaf 4 5517840)))))))) (.cycleCut 4534800 (.cycleCut 5509680 (.split (.split (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 1 2311440) (.leaf 5 87090)))) (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 5 1061460) (.leaf 6 3294480))))) (.split (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 2 4534800) (.leaf 3 87090)))) (.cycleCut 3490320 (.cycleCut 3298320 (.split (.leaf 3 1061460) (.leaf 4 3298320))))))))))
theorem supportChecked3_1 : Certifies supportBank3 bank3[1]! (missingEdges bank3[1]!) := ⟨supportCert3_1, by decide +kernel⟩
def supportCert3_2 : CompletionCert := (.split (.split (.split (.split (.split (.split (.split (.split (.split (.leaf 29 4530960) (.leaf 23 4530960)) (.split (.leaf 27 2311440) (.leaf 22 2311440))) (.split (.split (.leaf 27 4530960) (.leaf 22 4530960)) (.split (.leaf 26 4530960) (.leaf 21 4530960)))) (.split (.split (.split (.leaf 27 4522290) (.leaf 18 4530960)) (.split (.leaf 13 4530960) (.leaf 14 4530960))) (.split (.split (.leaf 28 5514000) (.leaf 16 5514000)) (.split (.leaf 16 4530960) (.leaf 15 5514000))))) (.split (.split (.split (.split (.leaf 27 83250) (.leaf 18 2311440)) (.split (.leaf 28 2315280) (.leaf 16 2315280))) (.split (.split (.leaf 13 2311440) (.leaf 14 2311440)) (.split (.leaf 16 2311440) (.leaf 15 2315280)))) (.split (.split (.split (.leaf 8 4530960) (.leaf 12 5517840)) (.split (.leaf 9 2315280) (.leaf 10 4534800))) (.split (.split (.leaf 9 5514000) (.leaf 10 5514000)) (.split (.leaf 10 4530960) (.leaf 11 5517840)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 23 4522290))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 18 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 22 4522290))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 16 5505330))))))) (.split (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 27 2294100)) (.cycleCut 4534800 (.leaf 8 83250))) (.split (.cycleCut 4534800 (.leaf 13 4522290)) (.cycleCut 4534800 (.leaf 3 4530960)))) (.split (.split (.cycleCut 4534800 (.leaf 26 4522290)) (.cycleCut 4534800 (.leaf 3 4522290))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 16 4522290))))) (.split (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 13 74580)) (.cycleCut 4534800 (.leaf 9 87090)))) (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 3 2294100)) (.cycleCut 4534800 (.leaf 4 4534800)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 22 2294100))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 14 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 21 4522290))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 15 5505330)))))))) (.split (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 23 83250)) (.cycleCut 3490320 (.leaf 18 83250))))) (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 22 83250)) (.cycleCut 3490320 (.leaf 16 87090))))))) (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 4534800 (.leaf 18 74580)) (.cycleCut 4534800 (.leaf 12 83250))))) (.cycleCut 3294480 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 14 74580)) (.cycleCut 4534800 (.leaf 10 87090))))))))) (.split (.split (.split (.split (.split (.split (.split (.cycleCut 2315280 (.leaf 27 74580)) (.cycleCut 2315280 (.leaf 13 83250))) (.split (.cycleCut 2315280 (.leaf 8 4522290)) (.cycleCut 2438160 (.leaf 3 2311440)))) (.split (.cycleCut 2311440 (.cycleCut 2315280 (.leaf 13 2294100))) (.cycleCut 2311440 (.cycleCut 2315280 (.leaf 9 5505330))))) (.split (.split (.split (.cycleCut 2380560 (.leaf 26 83250)) (.cycleCut 2380560 (.leaf 16 83250))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 3 83250)))) (.split (.cycleCut 2311440 (.cycleCut 2380560 (.leaf 3 74580))) (.cycleCut 2442000 (.cycleCut 2380560 (.leaf 4 3294480)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 18 2294100))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 12 4522290)))) (.split (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 14 2294100))) (.cycleCut 5517840 (.cycleCut 5448720 (.leaf 10 5505330))))))) (.split (.split (.split (.split (.split (.cycleCut 4534800 (.leaf 28 2294100)) (.cycleCut 4534800 (.leaf 9 74580))) (.split (.cycleCut 4534800 (.leaf 9 2294100)) (.cycleCut 4534800 (.leaf 4 4522290)))) (.split (.cycleCut 2311440 (.cycleCut 4534800 (.leaf 16 2294100))) (.cycleCut 4400400 (.cycleCut 4534800 (.leaf 10 4522290))))) (.cycleCut 4526880 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 16 74580)) (.cycleCut 4534800 (.leaf 10 83250)))))) (.cycleCut 5514000 (.split (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 16 2294085))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 10 4522275)))) (.split (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 15 2294100))) (.cycleCut 5517840 (.cycleCut 4534800 (.leaf 11 5505330)))))))) (.split (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 22 74580)) (.cycleCut 3490320 (.leaf 14 83250))))) (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 3490320 (.leaf 21 83250)) (.cycleCut 3490320 (.leaf 15 87090))))))) (.cycleCut 5509680 (.split (.cycleCut 3294480 (.cycleCut 3298320 (.split (.cycleCut 4534800 (.leaf 16 74565)) (.cycleCut 4534800 (.leaf 10 83235))))) (.cycleCut 3294480 (.cycleCut 4530960 (.split (.cycleCut 4534800 (.leaf 15 74580)) (.cycleCut 4534800 (.leaf 11 87090))))))))))
theorem supportChecked3_2 : Certifies supportBank3 bank3[2]! (missingEdges bank3[2]!) := ⟨supportCert3_2, by decide +kernel⟩
theorem supports3 (i : Fin bank3.length) : Certifies supportBank3 bank3[i.val]! (missingEdges bank3[i.val]!) := by
  fin_cases i
  · exact supportChecked3_0
  · exact supportChecked3_1
  · exact supportChecked3_2
#print axioms supports3
def supportBank4 : List Graph := [[2, 169, 72, 22, 168, 18, 132, 82], [18, 169, 72, 22, 169, 18, 132, 82], [130, 41, 56, 86, 44, 86, 168, 65], [6, 169, 9, 166, 160, 90, 160, 90], [130, 41, 24, 86, 44, 82, 168, 65], [6, 169, 9, 166, 32, 90, 160, 74], [130, 41, 24, 70, 36, 82, 168, 65], [2, 169, 8, 166, 32, 90, 160, 74], [2, 169, 8, 230, 32, 90, 168, 74], [2, 169, 8, 230, 32, 218, 168, 106], [2, 233, 8, 230, 32, 218, 170, 106], [2, 169, 8, 166, 160, 90, 160, 90], [2, 169, 8, 166, 160, 218, 160, 122], [2, 169, 8, 166, 32, 218, 160, 106], [2, 169, 8, 166, 32, 154, 128, 106]]
def supportCert4_0 : CompletionCert := (.split (.split (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 5727009 (.cycleCut 7684897 (.cycleCut 6771745 (.cycleCut 6505761 (.cycleCut 4552225 (.cycleCut 4417313 (.cycleCut 6771489 (.cycleCut 4551457 (.split (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 0 1730364688))) (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 5 587298388))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 3568912 (.cycleCut 3430160 (.cycleCut 6771745 (.cycleCut 3428880 (.cycleCut 4552225 (.cycleCut 3568144 (.cycleCut 3503632 (.cycleCut 3626000 (.split (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 1 1730364688))) (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 3 587298388)))))))))))))))))) (.split (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 4 1979798578))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5517840 (.cycleCut 6771728 (.cycleCut 7746064 (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3428880 (.cycleCut 2503696 (.cycleCut 3568144 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 2 1979798578)))))))))))))))))))
theorem supportChecked4_0 : Certifies supportBank4 bank4[0]! (missingEdges bank4[0]!) := ⟨supportCert4_0, by decide +kernel⟩
def supportCert4_1 : CompletionCert := (.cycleCut 2319376 (.split (.cycleCut 4600336 (.cycleCut 5517840 (.cycleCut 6566416 (.cycleCut 7746064 (.split (.cycleCut 5530401 (.cycleCut 7750433 (.split (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.split (.leaf 7 587298388) (.leaf 5 587298388))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 4552225 (.leaf 8 591750928))))))))) (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 8 1159948048))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 1159948048)))))))))))) (.cycleCut 5530401 (.cycleCut 7750433 (.split (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771761 (.leaf 13 587298388))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 4552225 (.leaf 9 1157723698))))))))) (.cycleCut 6505761 (.split (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 21329458))))))) (.cycleCut 4417313 (.cycleCut 6574881 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 10 1159951888))))))))))))))))) (.cycleCut 4600336 (.cycleCut 5517840 (.cycleCut 6566416 (.cycleCut 7746064 (.split (.cycleCut 3556624 (.cycleCut 3434256 (.cycleCut 3555856 (.cycleCut 3428880 (.cycleCut 3432976 (.cycleCut 3568144 (.cycleCut 3491344 (.cycleCut 3630096 (.cycleCut 3568656 (.cycleCut 3560464 (.split (.leaf 11 587298388) (.leaf 3 587298388)))))))))))) (.cycleCut 3556624 (.cycleCut 3434256 (.cycleCut 3555856 (.cycleCut 3428880 (.cycleCut 3432976 (.cycleCut 3568144 (.cycleCut 3491344 (.cycleCut 3630096 (.cycleCut 3568656 (.cycleCut 3560464 (.cycleCut 6771761 (.leaf 12 587298388)))))))))))))))))))
theorem supportChecked4_1 : Certifies supportBank4 bank4[1]! (missingEdges bank4[1]!) := ⟨supportCert4_1, by decide +kernel⟩
def supportCert4_2 : CompletionCert := (.split (.cycleCut 3302416 (.split (.cycleCut 5530128 (.split (.cycleCut 7750160 (.split (.split (.split (.split (.split (.split (.cycleCut 6574881 (.split (.cycleCut 4616993 (.split (.split (.cycleCut 6771745 (.leaf 14 1732584208)) (.cycleCut 6771745 (.leaf 13 1164387088))) (.split (.cycleCut 6771745 (.leaf 13 1732584208)) (.cycleCut 6771745 (.leaf 12 1732584208))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 13 1159948048))))))) (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 13 591750928))))) (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 1159948048)))))))) (.cycleCut 6759233 (.cycleCut 6574881 (.split (.cycleCut 4616993 (.split (.cycleCut 4548385 (.cycleCut 6771745 (.leaf 13 1730364688))) (.cycleCut 6637345 (.cycleCut 6771745 (.leaf 9 1732584208))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 12 1730364688))))))))) (.cycleCut 6759745 (.split (.cycleCut 6574881 (.cycleCut 6497601 (.cycleCut 4616993 (.cycleCut 6767905 (.split (.cycleCut 6771745 (.leaf 13 593970448)) (.cycleCut 6771745 (.leaf 9 1164387088))))))) (.cycleCut 6574881 (.cycleCut 6505761 (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 12 593970448)))))))))) (.cycleCut 7750945 (.split (.cycleCut 7750433 (.cycleCut 6574881 (.cycleCut 7746113 (.cycleCut 4616993 (.split (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 13 1730347348))) (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 9 1732575538)))))))) (.cycleCut 7750433 (.cycleCut 6574881 (.cycleCut 7746113 (.cycleCut 4616993 (.split (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 9 1728136498))) (.cycleCut 7754785 (.cycleCut 6771745 (.leaf 10 1984242448))))))))))) (.cycleCut 7742545 (.split (.cycleCut 5531425 (.cycleCut 6435921 (.cycleCut 6574881 (.cycleCut 5530401 (.cycleCut 4616993 (.cycleCut 5535265 (.split (.cycleCut 6771745 (.leaf 13 593953108)) (.cycleCut 6771745 (.leaf 9 1164378418))))))))) (.cycleCut 5531425 (.cycleCut 6566481 (.cycleCut 6574881 (.cycleCut 5530401 (.cycleCut 4616993 (.cycleCut 6767905 (.split (.cycleCut 6771745 (.leaf 9 23545138)) (.cycleCut 6771745 (.leaf 10 1165370128)))))))))))) (.cycleCut 5530161 (.cycleCut 7750193 (.cycleCut 6574641 (.cycleCut 4616753 (.split (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767153 (.cycleCut 6636081 (.cycleCut 6771745 (.leaf 13 587294548))))) (.cycleCut 4616993 (.cycleCut 4678433 (.cycleCut 4547361 (.cycleCut 6771745 (.leaf 9 1157719858))))))) (.cycleCut 6574881 (.split (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 9 21325618))))) (.cycleCut 4616993 (.cycleCut 6767393 (.cycleCut 6636321 (.cycleCut 6771745 (.leaf 10 1159951888)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.split (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 6574881 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 13 1159922038)))))))))) (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 6574881 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 12 1730347348)))))))))))))))) (.cycleCut 5530128 (.split (.cycleCut 7750160 (.cycleCut 4596496 (.split (.cycleCut 4351760 (.cycleCut 4531728 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 4616993 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4552208 (.leaf 13 591724918))))))))))) (.cycleCut 4351760 (.cycleCut 4597008 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 4616993 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4617488 (.leaf 12 593953108)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 4351760 (.cycleCut 6574608 (.cycleCut 4616720 (.cycleCut 6566416 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 9 1159922038)))))))))))))))))) (.cycleCut 3302416 (.split (.cycleCut 5530128 (.split (.cycleCut 7750160 (.split (.cycleCut 2508048 (.cycleCut 2385680 (.cycleCut 2442768 (.cycleCut 2581520 (.cycleCut 2311696 (.cycleCut 2315280 (.cycleCut 2319376 (.cycleCut 2323984 (.cycleCut 2520080 (.cycleCut 2511888 (.cycleCut 6771745 (.leaf 13 587285878)))))))))))) (.cycleCut 2508048 (.cycleCut 2385680 (.cycleCut 2442768 (.cycleCut 2581520 (.cycleCut 2507536 (.cycleCut 2380560 (.cycleCut 2384656 (.cycleCut 2519824 (.cycleCut 2520080 (.cycleCut 2511888 (.cycleCut 6771745 (.leaf 12 587294548)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 2385680 (.cycleCut 6574608 (.cycleCut 6759440 (.cycleCut 6566416 (.cycleCut 2315280 (.cycleCut 6497296 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 9 1157702518)))))))))))))))) (.cycleCut 5530128 (.split (.cycleCut 7750160 (.cycleCut 4596496 (.cycleCut 2508048 (.cycleCut 4351760 (.cycleCut 4531728 (.cycleCut 4616720 (.cycleCut 4400656 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 2323984 (.cycleCut 4678160 (.cycleCut 4547088 (.cycleCut 4552208 (.leaf 9 21308278)))))))))))))) (.cycleCut 7750160 (.cycleCut 6562576 (.cycleCut 6440208 (.cycleCut 4351760 (.cycleCut 6574608 (.cycleCut 4616720 (.cycleCut 6566416 (.cycleCut 4534800 (.cycleCut 4600336 (.cycleCut 6763024 (.cycleCut 6767120 (.cycleCut 6636048 (.cycleCut 6771728 (.leaf 10 1159922038)))))))))))))))))))
theorem supportChecked4_2 : Certifies supportBank4 bank4[2]! (missingEdges bank4[2]!) := ⟨supportCert4_2, by decide +kernel⟩
def supportCert4_3 : CompletionCert := (.split (.cycleCut 4552208 (.cycleCut 5518864 (.cycleCut 6771728 (.cycleCut 7746576 (.split (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.split (.split (.leaf 6 1159948048) (.leaf 4 591750928)) (.split (.leaf 4 1159948048) (.leaf 2 1159948048))))))))))))) (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 2320144 (.cycleCut 2373136 (.cycleCut 2455056 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 2323984 (.cycleCut 2319376 (.cycleCut 6767393 (.cycleCut 6636321 (.leaf 4 1979798578)))))))))))))))))) (.cycleCut 4552208 (.cycleCut 5518864 (.cycleCut 6771728 (.cycleCut 7746576 (.split (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3298320 (.cycleCut 2503696 (.cycleCut 2577424 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 4 1979789908))))))))))))) (.cycleCut 6771761 (.cycleCut 2311440 (.cycleCut 3430160 (.cycleCut 2373136 (.cycleCut 3428880 (.cycleCut 2503696 (.cycleCut 3568144 (.cycleCut 2315280 (.cycleCut 3626000 (.cycleCut 2319376 (.cycleCut 3568656 (.cycleCut 3560464 (.leaf 2 1979798578)))))))))))))))))))
theorem supportChecked4_3 : Certifies supportBank4 bank4[3]! (missingEdges bank4[3]!) := ⟨supportCert4_3, by decide +kernel⟩
theorem supports4 (i : Fin bank4.length) : Certifies supportBank4 bank4[i.val]! (missingEdges bank4[i.val]!) := by
  fin_cases i
  · exact supportChecked4_0
  · exact supportChecked4_1
  · exact supportChecked4_2
  · exact supportChecked4_3
#print axioms supports4
end C6Skeleton


namespace C6Skeleton

theorem bank3_symm (i : Fin bank3.length) :
    ∀ a b, a < bank3[i.val]!.length → b < bank3[i.val]!.length →
      adj bank3[i.val]! a b = adj bank3[i.val]! b a := by
  have check : ∀ q : Fin 3, ∀ a b : Fin 6,
      adj bank3[q.val]! a.val b.val = adj bank3[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 3, bank3[q.val]!.length = 6 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support3_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ (i : Fin bank3.length) (R : Realized G spoke 3 bank3[i.val]!),
      ∃ r, r.length = 6 ∧
        (∀ a b, a < 6 → b < 6 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank3.length, Nonempty (Realized G spoke 3 bank3[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 3 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank3_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

#print axioms support3_atlas_of_certificates

end C6Skeleton

namespace C6Skeleton

theorem normalized_support3_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank3.length, Certifies chartBank bank3[i.val]! (missingEdges bank3[i.val]!))
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 6 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support3_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 6 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 6) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank3[i.val]!).length = 6 := R.size
  let c : Fin 6 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 6 := ⟨2*k.val, by omega⟩
    let b : Fin 6 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 3 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 6) : ∃ j : Fin 6, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

#print axioms normalized_support3_of_certificates
end C6Skeleton


namespace C6Skeleton
theorem normalized_support3 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 6)
    (spokeH : ∀ j, j < 3 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < 30 ∧ ∃ c : Fin 6 ↪ V,
      (∀ a b : Fin 6, adj supportBank3[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 3, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 6 ∧ x = spoke j) :=
  normalized_support3_of_certificates G H spoke supportBank3 supports3 inj spokeH sub strong free
#print axioms normalized_support3
end C6Skeleton

namespace C6Skeleton

theorem bank4_symm (i : Fin bank4.length) :
    ∀ a b, a < bank4[i.val]!.length → b < bank4[i.val]!.length →
      adj bank4[i.val]! a b = adj bank4[i.val]! b a := by
  have check : ∀ q : Fin 4, ∀ a b : Fin 8,
      adj bank4[q.val]! a.val b.val = adj bank4[q.val]! b.val a.val := by
    intro q
    fin_cases q <;> decide +kernel
  have lengths : ∀ q : Fin 4, bank4[q.val]!.length = 8 := by
    intro q
    fin_cases q <;> rfl
  intro a b ha hb
  have l := lengths i
  rw [l] at ha hb
  exact check i ⟨a,ha⟩ ⟨b,hb⟩

theorem support4_atlas_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ (i : Fin bank4.length) (R : Realized G spoke 4 bank4[i.val]!),
      ∃ r, r.length = 8 ∧
        (∀ a b, a < 8 → b < 8 → (adj r a b = true ↔ G.Adj (R.lab a) (R.lab b))) ∧
        ∃ j perm, j < chartBank.length ∧ isomorphic r chartBank[j]! perm = true := by
  have ex : ∃ i : Fin bank4.length, Nonempty (Realized G spoke 4 bank4[i.val]!) := by
    simpa [middleBank] using
      (middle_realized_bank G H spoke 4 (by decide) (by decide) inj spokeH sub strong free)
  obtain ⟨i,⟨R⟩⟩ := ex
  obtain ⟨C, hc⟩ := certBank i
  refine ⟨i,R,C.covers_ambient ?_ ?_ free ?_ hc⟩
  · exact ⟨R.size, fun a b ha hb e => R.edge a b (by simpa only [R.size] using ha)
        (by simpa only [R.size] using hb) e⟩
  · simpa only [R.size] using R.injective
  · intro a b ha hb hn
    exact missingEdges_listed (bank4_symm i) a b
      (by simpa only [R.size] using ha) (by simpa only [R.size] using hb) hn

#print axioms support4_atlas_of_certificates

end C6Skeleton

namespace C6Skeleton

theorem normalized_support4_of_certificates {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (chartBank : List Graph)
    (certBank : ∀ i : Fin bank4.length, Certifies chartBank bank4[i.val]! (missingEdges bank4[i.val]!))
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < chartBank.length ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj chartBank[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 8 ∧ x = spoke j) := by
  classical
  obtain ⟨i,R,r,hr,he,j,p,hj,hp⟩ := support4_atlas_of_certificates G H spoke chartBank certBank inj spokeH sub strong free
  obtain ⟨iso⟩ := isomorphic_sound hp
  let q : Fin 8 ≃ Fin r.length := (Fin.castOrderIso hr.symm).toEquiv.trans iso.perm.symm
  have qp (x : Fin 8) : (iso.perm (q x)).val = x.val := by simp [q]
  have size : (bank4[i.val]!).length = 8 := R.size
  let c : Fin 8 ↪ V := ⟨fun a => R.lab (q a).val, by
    intro a b hab
    apply q.injective
    apply Fin.ext
    exact R.injective _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega) hab⟩
  refine ⟨j,hj,c,?_,?_,?_⟩
  · intro a b
    have e := iso.keeps_edges (q a) (q b)
    change adj r (q a).val (q b).val = adj chartBank[j]! (iso.perm (q a)).val
      (iso.perm (q b)).val at e
    rw [qp, qp] at e
    rw [← e]
    exact he _ _ (by have := (q a).isLt; omega) (by have := (q b).isLt; omega)
  · intro k
    let a : Fin 8 := ⟨2*k.val, by omega⟩
    let b : Fin 8 := ⟨2*k.val+1, by omega⟩
    let t := (q a).val / 2
    have ht : t < 4 := by have := (q a).isLt; dsimp [t]; omega
    let l : Fin r.length := ⟨2*t, by omega⟩
    let u : Fin r.length := ⟨2*t+1, by omega⟩
    have pair : (iso.perm l).val / 2 = (iso.perm u).val / 2 :=
      iso.keeps_pairs t (by omega)
    have hl : (iso.perm l).val ≠ (iso.perm u).val := by
      intro hh
      have eq := iso.perm.injective (Fin.ext hh)
      have := congrArg Fin.val eq
      change 2*t = 2*t+1 at this
      omega
    obtain ⟨z,hz,hzpair⟩ := R.sameSpoke t ht
    have had : H.Adj (R.lab (2*t)) (R.lab (2*t+1)) := by
      rcases hzpair with ⟨e,f⟩ | ⟨e,f⟩
      · rw [e,f]; exact spokeH z hz
      · rw [e,f]; exact (spokeH z hz).symm
    change H.Adj (R.lab (q a).val) (R.lab (q b).val)
    have qab : q a = l ∨ q a = u := by
      have e : (q a).val = 2*t ∨ (q a).val = 2*t+1 := by dsimp [t]; omega
      exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    have ea : (iso.perm (q a)).val = 2*k.val := qp a
    have eb : (iso.perm (q b)).val = 2*k.val+1 := qp b
    rcases qab with eq | eq
    · have e : q b = u := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had
    · have e : q b = l := by
        apply iso.perm.injective
        apply Fin.ext
        rw [eb]
        rw [eq] at ea
        omega
      rw [eq,e]; exact had.symm
  · have inside (a : Fin 8) : ∃ j : Fin 8, c a = spoke j.val := by
      obtain ⟨j,hj,e⟩ := R.in_range (k := (q a).val) (by have := (q a).isLt; omega)
      exact ⟨⟨j,by omega⟩,e⟩
    choose f hf using inside
    have finj : Function.Injective f := by
      intro a b e
      apply c.injective
      rw [hf, hf, e]
    have fsurj := Finite.surjective_of_injective finj
    intro x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f a).val,(f a).isLt,hf a⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨a,e⟩ := fsurj ⟨j,hj⟩
      exact ⟨a,by rw [hf,e]⟩

#print axioms normalized_support4_of_certificates
end C6Skeleton


namespace C6Skeleton
theorem normalized_support4 {V : Type*} (G H : SimpleGraph V) (spoke : Nat → V)
    (inj : InjectiveOnPrefix spoke 8)
    (spokeH : ∀ j, j < 4 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) :
    ∃ j, j < 15 ∧ ∃ c : Fin 8 ↪ V,
      (∀ a b : Fin 8, adj supportBank4[j]! a b = true ↔ G.Adj (c a) (c b)) ∧
      (∀ k : Fin 4, H.Adj (c ⟨2*k.val, by omega⟩) (c ⟨2*k.val+1, by omega⟩)) ∧
      (∀ x : V, x ∈ Set.range c ↔ ∃ j, j < 8 ∧ x = spoke j) :=
  normalized_support4_of_certificates G H spoke supportBank4 supports4 inj spokeH sub strong free
#print axioms normalized_support4
end C6Skeleton
