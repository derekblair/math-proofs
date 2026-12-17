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


open scoped BigOperators

namespace C6WeightedIncidence

variable {I U : Type*} [Fintype I] [Fintype U]

theorem weighted_incidence (A T : I → U → Prop)
    [DecidableRel A] [DecidableRel T] (w d : I → ℕ) (Δ : ℕ)
    (column : ∀ u, (Finset.univ.filter fun i => T i u).card ≤
      ∑ i, if A i u then w i else 0)
    (row : ∀ i, (Finset.univ.filter fun u => A i u).card ≤ Δ - d i) :
    (∑ i, (Finset.univ.filter fun u => T i u).card) ≤
      ∑ i, w i * (Δ - d i) := by
  classical
  have flip : (∑ i, (Finset.univ.filter fun u => T i u).card) =
      ∑ u, (Finset.univ.filter fun i => T i u).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [flip]
  calc
    _ ≤ ∑ u, ∑ i, if A i u then w i else 0 :=
      Finset.sum_le_sum fun u _ => column u
    _ = ∑ i, ∑ u, if A i u then w i else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h : (∑ u, if A i u then w i else 0) =
          (Finset.univ.filter fun u => A i u).card * w i := by
        rw [← Finset.sum_filter]
        simp
      rw [h, mul_comm _ (w i)]
      exact Nat.mul_le_mul_left _ (row i)

theorem extend_bound (w d : I → ℕ) {base Δ a c b : ℕ}
    (hd : ∀ i, d i ≤ base) (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ a)
    (start : c + (∑ i, w i * (base - d i)) + b ≤ a * base) :
    c + (∑ i, w i * (Δ - d i)) + b ≤ a * Δ := by
  have hs : ∀ i, Δ - d i = (base - d i) + (Δ - base) := fun i => by
    have := hd i
    omega
  simp_rw [hs, Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have ht : (∑ i, w i) * (Δ - base) ≤ a * (Δ - base) :=
    Nat.mul_le_mul_right _ hw
  have ha : a * base + a * (Δ - base) = a * Δ := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

theorem edge_bound_of_base (A T : I → U → Prop)
    [DecidableRel A] [DecidableRel T] (w d : I → ℕ) {base Δ core total : ℕ}
    (column : ∀ u, (Finset.univ.filter fun i => T i u).card ≤
      ∑ i, if A i u then w i else 0)
    (row : ∀ i, (Finset.univ.filter fun u => A i u).card ≤ Δ - d i)
    (counts : total ≤ core + ∑ i, (Finset.univ.filter fun u => T i u).card)
    (hd : ∀ i, d i ≤ base) (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ 7)
    (start : core + (∑ i, w i * (base - d i)) + 21 ≤ 7 * base) :
    total ≤ 7 * Δ - 21 := by
  have hi := weighted_incidence A T w d Δ column row
  have he := extend_bound w d hd hbase hw start
  omega

end C6WeightedIncidence

#print axioms C6WeightedIncidence.weighted_incidence
#print axioms C6WeightedIncidence.extend_bound
#print axioms C6WeightedIncidence.edge_bound_of_base


open Finset
open scoped BigOperators

namespace C8ActualIncidence

variable {I V : Type*} [Fintype I] [Fintype V]

abbrev Exterior (c : I ↪ V) := {x : V // x ∉ Set.range c}

noncomputable def interiorEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : I ↪ V) : Finset (Sym2 V) := by
  classical
  exact H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ Set.range c

theorem total_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)]
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) :
    H.edgeFinset.card ≤ (interiorEdges H c).card +
      ∑ i, (univ.filter fun u : Exterior c => H.Adj (c i) u.val).card := by
  classical
  let rows (i : I) := univ.filter fun u : Exterior c => H.Adj (c i) u.val
  let Q := (univ : Finset I).sigma rows
  let E : Finset (Sym2 V) := Q.image fun t => s(c t.1,t.2.val)
  have out (i : I) (y : V) (hy : y ∉ Set.range c) (adj : H.Adj (c i) y) :
      s(c i,y) ∈ E := by
    exact mem_image.mpr ⟨⟨i,⟨y,hy⟩⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,adj⟩⟩,rfl⟩
  have inne (x y : V) (hx : x ∈ Set.range c) (hy : y ∈ Set.range c)
      (he : s(x,y) ∈ H.edgeFinset) : s(x,y) ∈ interiorEdges H c := by
    apply mem_filter.mpr
    refine ⟨he, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have incl : H.edgeFinset ⊆ interiorEdges H c ∪ E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with hx | hy
      · by_cases hy : y ∈ Set.range c
        · exact mem_union.mpr (Or.inl (inne x y hx hy he))
        · obtain ⟨i,rfl⟩ := hx
          exact mem_union.mpr (Or.inr (out i y hy h))
      · by_cases hx : x ∈ Set.range c
        · exact mem_union.mpr (Or.inl (inne x y hx hy he))
        · obtain ⟨i,rfl⟩ := hy
          rw [Sym2.eq_swap]
          exact mem_union.mpr (Or.inr (out i x hx h.symm))
  calc
    _ ≤ (interiorEdges H c ∪ E).card := card_le_card incl
    _ ≤ (interiorEdges H c).card + E.card := card_union_le _ _
    _ ≤ (interiorEdges H c).card + Q.card := Nat.add_le_add_left card_image_le _
    _ = _ := by rw [card_sigma]

theorem row_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (i : I) (Δ : ℕ) (cap : G.degree (c i) ≤ Δ) :
    (univ.filter fun u : Exterior c => G.Adj (c i) u.val).card ≤
      Δ - (univ.filter fun j : I => G.Adj (c i) (c j)).card := by
  classical
  let N := G.neighborFinset (c i)
  let doMap : Exterior c ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hout : ((univ.filter fun u : Exterior c => G.Adj (c i) u.val).map doMap) =
      N.filter fun x => x ∉ Set.range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu,u.property⟩
    · rintro ⟨hx,ho⟩
      exact ⟨⟨x,ho⟩,hx,rfl⟩
  have hin : ((univ.filter fun j : I => G.Adj (c i) (c j)).map c) =
      N.filter fun x => x ∈ Set.range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,⟨j,rfl⟩⟩
    · rintro ⟨hx,⟨j,rfl⟩⟩
      exact ⟨j,hx,rfl⟩
  have hs := card_filter_add_card_filter_not (s := N) (fun x => x ∈ Set.range c)
  rw [← hin, ← hout, card_map, card_map] at hs
  change _ + _ = G.degree (c i) at hs
  omega

#print axioms total_le
#print axioms row_bound
end C8ActualIncidence

namespace C8ActualIncidence

variable {I V : Type*} [Fintype I] [Fintype V]

theorem edge_bound_of_base (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (w : I → ℕ) {base Δ core : ℕ}
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (interior : (interiorEdges H c).card ≤ core)
    (column : ∀ u : Exterior c, (univ.filter fun i => H.Adj (c i) u.val).card ≤
      ∑ i, if G.Adj (c i) u.val then w i else 0)
    (hd : ∀ i, (univ.filter fun j : I => G.Adj (c i) (c j)).card ≤ base)
    (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ 7)
    (start : core + (∑ i, w i *
      (base - (univ.filter fun j : I => G.Adj (c i) (c j)).card)) + 21 ≤ 7 * base) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  apply C6WeightedIncidence.edge_bound_of_base
    (fun i (u : Exterior c) => G.Adj (c i) u.val)
    (fun i (u : Exterior c) => H.Adj (c i) u.val)
    w (fun i => (univ.filter fun j : I => G.Adj (c i) (c j)).card)
    column (fun i => row_bound G c i Δ (cap i)) _ hd hbase hw start
  exact (total_le H c cover).trans (Nat.add_le_add_right interior _)

#print axioms edge_bound_of_base
end C8ActualIncidence
open scoped BigOperators
namespace C6Skeleton.Ports

variable {k : ℕ}

def pairEnd (q : Fin k) (side : Bool) : Fin (2*k) :=
  ⟨2*q.val+side.toNat, by cases side <;> simp [Bool.toNat] <;> have := q.isLt <;> omega⟩

def rootHits (g : Graph) (a : Fin (2*k)) (q : Fin k) : Bool :=
  a == pairEnd q false || a == pairEnd q true ||
    adj g a.val (pairEnd q false).val || adj g a.val (pairEnd q true).val

def ChosenContact (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool)
    (u : Fin (2*k)) : Prop :=
  u = a ∨ ∃ q : Fin k, rootHits g a q = false ∧ u = pairEnd q (pick q)

instance (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool) (u : Fin (2*k)) :
    Decidable (ChosenContact g a pick u) := by unfold ChosenContact; infer_instance

structure ContactPath (k : ℕ) where
  left : Fin (2*k)
  right : Fin (2*k)
  cycle : Nat

def oneOutsideGraph (g : Graph) (a b : Fin (2*k)) : Graph :=
  addEdge (addEdge (g ++ [0]) ((2*k),a.val)) ((2*k),b.val)

def pathCheck (g : Graph) (a : Fin (2*k)) (pick : Fin k → Bool)
    (p : ContactPath k) : Bool :=
  decide (ChosenContact g a pick p.left) &&
  decide (ChosenContact g a pick p.right) &&
  cycleWitness (oneOutsideGraph g p.left p.right) p.cycle

def PortHull (g : Graph) (weights : Nat) (paths : List (ContactPath k)) : Prop :=
  ∀ a : Fin (2*k), weights.testBit a.val = false →
    ∀ pick : Fin k → Bool, paths.any (pathCheck g a pick) = true

instance (g : Graph) (weights : Nat) (paths : List (ContactPath k)) :
    Decidable (PortHull g weights paths) := by unfold PortHull; infer_instance

def OutsideZero (g : Graph) : Prop :=
  ∀ i j : Fin (2*k+1), i.val = (2*k) ∨ j.val = (2*k) → adj (g ++ [0]) i.val j.val = false

instance (g : Graph) : Decidable (OutsideZero (k := k) g) := by unfold OutsideZero; infer_instance

theorem obstruction_gives_cycle {V : Type*} {G : SimpleGraph V}
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (len : g.length = (2*k))
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g) (a b : Fin (2*k))
    (ha : G.Adj x (c a)) (hb : G.Adj x (c b))
    (w : Nat) (test : cycleWitness (oneOutsideGraph g a b) w = true) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6 := by
  let lab (i : Nat) : V := if h : i < (2*k) then c ⟨i,h⟩ else x
  have inj : InjectiveOnPrefix lab (2*k+1) := by
    intro i j hi hj e
    by_cases pi : i < (2*k) <;> by_cases pj : j < (2*k)
    · simp only [lab, dif_pos pi, dif_pos pj] at e
      exact congrArg Fin.val (c.injective e)
    · simp only [lab, dif_pos pi, dif_neg pj] at e
      exact (hx ⟨i,pi⟩ e.symm).elim
    · simp only [lab, dif_neg pi, dif_pos pj] at e
      exact (hx ⟨j,pj⟩ e).elim
    · omega
  have base : AmbientBits G lab (2*k+1) (g ++ [0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < (2*k) <;> by_cases pj : j < (2*k)
    · have hp : i < g.length := by simpa [len] using pi
      have iq : i < (g ++ [0]).length := by simp [len]; omega
      have row : (g ++ [0])[i]! = g[i]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem iq,
          List.getElem?_eq_getElem hp, Option.getD_some, List.getElem_append_left hp]
      have old : adj g i j = true := by simpa only [adj, row] using e
      simpa only [lab, dif_pos pi, dif_pos pj] using (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inr (by change j=(2*k); omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=(2*k); omega))
        rw [h] at e
        contradiction)
    · exact False.elim (by
        have h := zero ⟨i,hi⟩ ⟨j,hj⟩ (Or.inl (by change i=(2*k); omega))
        rw [h] at e
        contradiction)
  have qa : G.Adj (lab (2*k)) (lab a.val) := by simpa [lab, a.isLt] using ha
  have qb : G.Adj (lab (2*k)) (lab b.val) := by simpa [lab, b.isLt] using hb
  have both : AmbientBits G lab (2*k+1) (oneOutsideGraph g a b) :=
    (base.extend ((2*k),a.val) qa).extend ((2*k),b.val) qb
  have N := both.1
  let la : Fin (oneOutsideGraph g a b).length ↪ V :=
    ⟨fun i => lab i.val, by
      intro a b he
      exact Fin.ext (inj _ _ (by simpa [N] using a.isLt) (by simpa [N] using b.isLt) he)⟩
  exact witness_ambient G la
    (fun i j e => both.2 _ _ (by simpa [N] using i.isLt) (by simpa [N] using j.isLt) e) test

theorem port_must_be_weighted {V : Type*} {G H : SimpleGraph V}
    {g : Graph} (weights : Nat) (paths : List (ContactPath k))
    (hull : PortHull g weights paths) (zero : OutsideZero (k := k) g) (len : g.length = (2*k))
    (c : Fin (2*k) ↪ V) (x : V) (hx : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (a : Fin (2*k)) (ha : H.Adj (c a) x) :
    weights.testBit a.val = true := by
  classical
  by_contra hn
  have hbit : weights.testBit a.val = false := by
    cases e : weights.testBit a.val <;> simp_all
  have missing (q : Fin k) (hm : rootHits g a q = false) :
      G.Adj x (c (pairEnd q false)) ∨ G.Adj x (c (pairEnd q true)) := by
    have e1 : a ≠ pairEnd q false := by intro e; simp [rootHits, e] at hm
    have e2 : a ≠ pairEnd q true := by intro e; simp [rootHits, e] at hm
    have p1 : ¬ G.Adj (c a) (c (pairEnd q false)) := by
      intro e
      have v := (amb _ _).2 e
      simp [rootHits, v] at hm
    have p2 : ¬ G.Adj (c a) (c (pairEnd q true)) := by
      intro e
      have v := (amb _ _).2 e
      simp [rootHits, v] at hm
    rcases strong ha (hpair q) with e | e | e | e | e | e | e | e
    · exact (e1 (c.injective e)).elim
    · exact (e2 (c.injective e)).elim
    · exact (hx _ e).elim
    · exact (hx _ e).elim
    · exact (p1 e).elim
    · exact (p2 e).elim
    · exact Or.inl e
    · exact Or.inr e
  let pick (q : Fin k) : Bool := if G.Adj x (c (pairEnd q false)) then false else true
  have chosen (u : Fin (2*k)) (hu : ChosenContact g a pick u) : G.Adj x (c u) := by
    rcases hu with rfl | ⟨q,hm,rfl⟩
    · exact (sub ha).symm
    · by_cases p : G.Adj x (c (pairEnd q false))
      · simpa [pick,p] using p
      · have qq := (missing q hm).resolve_left p
        simpa [pick,p] using qq
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (hull a hbit pick)
  simp only [pathCheck, Bool.and_eq_true] at hp
  exact free (obstruction_gives_cycle c x hx len amb zero p.left p.right
    (chosen _ (of_decide_eq_true hp.1.1)) (chosen _ (of_decide_eq_true hp.1.2)) p.cycle hp.2)

#print axioms obstruction_gives_cycle
#print axioms port_must_be_weighted

open Finset

def insideCand (g : Graph) : Finset (Fin (2*k) × Fin (2*k)) :=
  univ.filter fun ij => ij.1 < ij.2 ∧ adj g ij.1.val ij.2.val = true ∧
    ∀ q : Fin k, (rootHits g ij.1 q || rootHits g ij.2 q) = true

theorem hits_of_strong_inside {V : Type*} {G H : SimpleGraph V} {g : Graph}
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) {i j : Fin (2*k)} (e : H.Adj (c i) (c j)) (q : Fin k) :
    (rootHits g i q || rootHits g j q) = true := by
  rcases strong e (hpair q) with h | h | h | h | h | h | h | h
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, c.injective h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]
  · simp [rootHits, (amb _ _).2 h]

theorem interior_le_insideCand {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] {g : Graph} (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (strong : StrongEdges G H) (sub : H ≤ G) :
    (C8ActualIncidence.interiorEdges H c).card ≤ (insideCand (k := k) g).card := by
  classical
  let C := (insideCand (k := k) g).image fun ij => s(c ij.1,c ij.2)
  have add {i j : Fin (2*k)} (lt : i < j) (e : H.Adj (c i) (c j)) :
      s(c i,c j) ∈ C := by
    apply mem_image.mpr
    refine ⟨(i,j), mem_filter.mpr ⟨mem_univ _, lt, (amb _ _).2 (sub e), ?_⟩, rfl⟩
    exact hits_of_strong_inside c amb hpair strong e
  have incl : C8ActualIncidence.interiorEdges H c ⊆ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      have hmem : s(v,w) ∈ H.edgeFinset ∧ (∀ z ∈ s(v,w), z ∈ Set.range c) :=
        mem_filter.mp he
      obtain ⟨i,rfl⟩ := hmem.2 v (Sym2.mem_iff.mpr (Or.inl rfl))
      obtain ⟨j,rfl⟩ := hmem.2 w (Sym2.mem_iff.mpr (Or.inr rfl))
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hmem.1)
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact add lt h
      · exact (h.ne rfl).elim
      · rw [Sym2.eq_swap]
        exact add gt h.symm
  exact (card_le_card incl).trans card_image_le

def rowCount (g : Graph) (i : Fin (2*k)) : Nat :=
  (univ.filter fun j : Fin (2*k) => adj g i.val j.val = true).card

def weightAt (w : Nat) (i : Fin (2*k)) : Nat :=
  if w.testBit i.val then 1 else 0

theorem rowCount_chart {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j)) (i : Fin (2*k)) :
    (univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j)).card = rowCount g i := by
  congr 1
  ext j
  simp [amb]

theorem column_of_allowed_ports {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) (w : Nat) (x : V)
    (sub : H ≤ G) (allowed : ∀ i, H.Adj (c i) x → w.testBit i.val = true) :
    (univ.filter fun i => H.Adj (c i) x).card ≤
      ∑ i, if G.Adj (c i) x then weightAt w i else 0 := by
  calc
    _ ≤ (univ.filter fun i => G.Adj (c i) x ∧ w.testBit i.val = true).card := by
      apply card_le_card
      intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, sub h, allowed i h⟩
    _ = _ := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : G.Adj (c i) x <;> cases hw : w.testBit i.val <;>
        simp [h, hw, weightAt]


#print axioms interior_le_insideCand
#print axioms rowCount_chart
#print axioms column_of_allowed_ports
end C6Skeleton.Ports

namespace C6Skeleton.ContactMask

open Finset
open C6Skeleton.Ports
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V) :
    Finset (Fin (2*k)) :=
  univ.filter fun i => G.Adj (c i) x

@[simp] theorem mem_contacts [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V)
    (i : Fin (2*k)) : i ∈ contacts G c x ↔ G.Adj (c i) x := by
  simp [contacts]

theorem true_subset [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (sub : H ≤ G) : contacts H c x ⊆ contacts G c x := by
  intro i hi
  apply (mem_contacts c x i).2
  exact sub ((mem_contacts c x i).1 hi)

theorem contact_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) {Δ : ℕ} (cap : G.degree x ≤ Δ) : (contacts G c x).card ≤ Δ := by
  classical
  have incl : (contacts G c x).map c ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi).symm
  have h := card_le_card incl
  rw [card_map] at h
  exact h.trans cap

theorem internal_strict_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (off : ∀ i, x ≠ c i) {i : Fin (2*k)} (hi : i ∈ contacts G c x)
    {Δ : ℕ} (cap : G.degree (c i) ≤ Δ) :
    (univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j)).card < Δ := by
  classical
  let N := ((univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j))).map c
  have fresh : x ∉ N := by
    intro hx
    obtain ⟨j,_,ej⟩ := mem_map.mp hx
    exact off j ej.symm
  have incl : insert x N ⊆ G.neighborFinset (c i) := by
    intro y hy
    rcases mem_insert.mp hy with e | hh
    · rw [e]
      exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi)
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact (G.mem_neighborFinset _ _).2 (mem_filter.mp hj).2
  have h := card_le_card incl
  rw [card_insert_of_notMem fresh] at h
  dsimp [N] at h
  rw [card_map] at h
  have h' := h.trans cap
  omega

theorem missing_requires_contact [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (pairs : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (strong : StrongEdges G H) {i : Fin (2*k)} (hi : i ∈ contacts H c x)
    (j : Fin k) (missing : rootHits g i j = false) :
    pairEnd j false ∈ contacts G c x ∨ pairEnd j true ∈ contacts G c x := by
  have no₁ : i ≠ pairEnd j false := by intro e; simp [rootHits,e] at missing
  have no₂ : i ≠ pairEnd j true := by intro e; simp [rootHits,e] at missing
  have na₁ : ¬ G.Adj (c i) (c (pairEnd j false)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  have na₂ : ¬ G.Adj (c i) (c (pairEnd j true)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  rcases strong ((mem_contacts c x i).1 hi) (pairs j) with e | e | e | e | e | e | e | e
  · exact (no₁ (c.injective e)).elim
  · exact (no₂ (c.injective e)).elim
  · exact (off _ e).elim
  · exact (off _ e).elim
  · exact (na₁ e).elim
  · exact (na₂ e).elim
  · exact Or.inl ((mem_contacts c x _).2 e.symm)
  · exact Or.inr ((mem_contacts c x _).2 e.symm)

theorem no_obstructing_pair [DecidableRel G.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    {a b : Fin (2*k)} (ha : a ∈ contacts G c x) (hb : b ∈ contacts G c x) (w : Nat) :
    cycleWitness (oneOutsideGraph g a b) w = false := by
  cases e : cycleWitness (oneOutsideGraph g a b) w
  · rfl
  · exact (free (obstruction_gives_cycle c x off len amb zero a b
      ((mem_contacts c x a).1 ha).symm ((mem_contacts c x b).1 hb).symm w e)).elim

#print axioms true_subset
#print axioms contact_cap
#print axioms internal_strict_cap
#print axioms missing_requires_contact
#print axioms no_obstructing_pair
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def potential (g : Graph) (s : Finset (Fin (2*k))) : Finset (Fin (2*k)) :=
  s.filter fun i => ∀ q : Fin k, rootHits g i q = true ∨
    pairEnd q false ∈ s ∨ pairEnd q true ∈ s

def noSelectedPath (paths : List (ContactPath k)) (s : Finset (Fin (2*k))) : Bool :=
  !paths.any (fun p => decide (p.left ∈ s ∧ p.right ∈ s))

def maskPossible (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Prop :=
  s.card ≤ Δ ∧ (∀ i ∈ s, rowCount g i < Δ) ∧ noSelectedPath paths s = true

instance maskPossibleDecidable (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Decidable (maskPossible g Δ paths s) := by
  unfold maskPossible
  infer_instance

theorem actual_subset_potential [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H) :
    contacts H c x ⊆ potential g (contacts G c x) := by
  intro i hi
  refine mem_filter.mpr ⟨true_subset c x sub hi, ?_⟩
  intro q
  cases h : rootHits g i q
  · exact Or.inr (missing_requires_contact c x off amb hpair strong hi q h)
  · exact Or.inl rfl

theorem actual_mask_possible [Fintype V] [DecidableRel G.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true) :
    maskPossible g Δ paths (contacts G c x) := by
  refine ⟨contact_cap c x (cap x), ?_, ?_⟩
  · intro i hi
    rw [← rowCount_chart c amb]
    exact internal_strict_cap c x off hi (cap (c i))
  · unfold noSelectedPath
    cases h : paths.any (fun p => decide (p.left ∈ contacts G c x ∧ p.right ∈ contacts G c x))
    · rfl
    · obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp h
      obtain ⟨a,b⟩ := of_decide_eq_true yes
      have no := no_obstructing_pair c x off len amb zero free a b p.cycle
      rw [sound p hp] at no
      contradiction

theorem actual_mask_in_bank [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (bank : List (Finset (Fin (2*k))))
    (complete : ∀ s, maskPossible g Δ paths s → (potential g s).Nonempty → s ∈ bank)
    (used : (contacts H c x).Nonempty) :
    contacts G c x ∈ bank := by
  apply complete _ (actual_mask_possible g c x off len amb zero free Δ cap paths sound)
  obtain ⟨i,hi⟩ := used
  exact ⟨i, actual_subset_potential g c x off amb hpair sub strong hi⟩

#print axioms actual_subset_potential
#print axioms actual_mask_possible
#print axioms actual_mask_in_bank
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem forced_cross {x y : V} (xy : x ≠ y)
    (c : Fin (2*k) ↪ V) (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    {a b : Fin (2*k)} (ab : a ≠ b)
    (ex : H.Adj (c a) x) (ey : H.Adj (c b) y)
    (non : ¬ G.Adj (c a) (c b)) (ncx : ¬ G.Adj x (c b))
    (ncy : ¬ G.Adj (c a) y) (strong : StrongEdges G H) : G.Adj x y := by
  rcases strong ex ey with h | h | h | h | h | h | h | h
  · exact (ab (c.injective h)).elim
  · exact (offy _ h.symm).elim
  · exact (offx _ h).elim
  · exact (xy h).elim
  · exact (non h).elim
  · exact (ncy h).elim
  · exact (ncx h).elim
  · exact h

theorem grow_bits {v : Nat → V} {n : Nat} (g : Graph) (es : List EdgeIndex)
    (base : AmbientBits G v n g) (mapped : ∀ e ∈ es, G.Adj (v e.1) (v e.2)) :
    AmbientBits G v n (es.foldl addEdge g) := by
  induction es generalizing g with
  | nil => exact base
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih (addEdge g e) (base.extend e (mapped e (by simp)))
      (fun f hf => mapped f (by simp [hf]))

def twoOutsideGraph (g : Graph) (s t : List (Fin (2*k))) (bridge : Bool) : Graph :=
  let es := s.map (fun i => (2*k, i.val)) ++ t.map (fun i => (2*k+1, i.val))
  (if bridge then (2*k,2*k+1) :: es else es).foldl addEdge (g ++ [0,0])

theorem two_outside_no_cycle {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) (x y : V) (xy : x ≠ y)
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (s t : List (Fin (2*k))) (hs : ∀ i ∈ s, G.Adj x (c i))
    (ht : ∀ i ∈ t, G.Adj y (c i)) (bridge : Bool)
    (hbridge : bridge = true → G.Adj x y)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6) :
    admissible (twoOutsideGraph g s t bridge) := by
  let lab (i : Nat) : V := if hi : i < 2*k then c ⟨i,hi⟩ else if i = 2*k then x else y
  have atx : lab (2*k) = x := by simp [lab]
  have aty : lab (2*k+1) = y := by simp [lab]
  have core (i : Fin (2*k)) : lab i.val = c i := by simp [lab,i.isLt]
  have out (i : Nat) (hi : ¬ i < 2*k) (hj : i < 2*k+2) :
      (i = 2*k ∧ lab i = x) ∨ (i = 2*k+1 ∧ lab i = y) := by
    by_cases he : i = 2*k
    · exact Or.inl ⟨he, by rw [he]; exact atx⟩
    · have hh : i = 2*k+1 := by omega
      exact Or.inr ⟨hh, by rw [hh]; exact aty⟩
  have inj : InjectiveOnPrefix lab (2*k+2) := by
    intro i j hi hj eq
    by_cases pi : i < 2*k <;> by_cases pj : j < 2*k
    · rw [core ⟨i,pi⟩, core ⟨j,pj⟩] at eq
      exact congrArg Fin.val (c.injective eq)
    · rw [core ⟨i,pi⟩] at eq
      rcases out j pj hj with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
      · exact (offy ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
    · rw [core ⟨j,pj⟩] at eq
      rcases out i pi hi with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨j,pj⟩ (h.symm.trans eq)).elim
      · exact (offy ⟨j,pj⟩ (h.symm.trans eq)).elim
    · rcases out i pi hi with ⟨a,b⟩ | ⟨a,b⟩ <;>
        rcases out j pj hj with ⟨d,e⟩ | ⟨d,e⟩
      · exact a.trans d.symm
      · exact (xy (b.symm.trans (eq.trans e))).elim
      · exact (xy (e.symm.trans (eq.symm.trans b))).elim
      · exact a.trans d.symm
  have base : AmbientBits G lab (2*k+2) (g ++ [0,0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < 2*k
    · have row : (g ++ [0,0])[i]! = g[i]! := row_append_old g i (by omega)
      have old : adj g i j = true := by simpa only [adj,row] using e
      by_cases pj : j < 2*k
      · rw [core ⟨i,pi⟩, core ⟨j,pj⟩]
        exact (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
      · rcases out j pj hj with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · rw [(high ⟨i,pi⟩).1] at old
          contradiction
        · rw [(high ⟨i,pi⟩).2] at old
          contradiction
    · have row : (g ++ [0,0])[i]! = 0 := row_append_zero g i (by omega) (by omega)
      simp [adj,row] at e
  let ls := s.map (fun i => (2*k,i.val)) ++ t.map (fun i => (2*k+1,i.val))
  have mapped : ∀ e ∈ ls, G.Adj (lab e.1) (lab e.2) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [atx,core] using hs i hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [aty,core] using ht i hi
  have all : ∀ e ∈ (if bridge then (2*k,2*k+1) :: ls else ls),
      G.Adj (lab e.1) (lab e.2) := by
    by_cases b : bridge = true
    · intro e he
      simp only [if_pos b, List.mem_cons] at he
      rcases he with rfl | he
      · simp only [atx,aty]
        exact hbridge b
      · exact mapped e he
    · simpa only [if_neg b] using mapped
  exact (grow_bits _ _ base all).cycle_free inj free

#print axioms forced_cross
#print axioms two_outside_no_cycle
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- Computable ordered list with exactly the members of the contact mask. -/
def maskList (s : Finset (Fin (2*k))) : List (Fin (2*k)) :=
  (List.finRange (2*k)).filter (fun i => decide (i ∈ s))

theorem mem_maskList (s : Finset (Fin (2*k))) (i : Fin (2*k)) :
    i ∈ maskList s ↔ i ∈ s := by
  simp [maskList]

/-- A checked cycle on two contact masks rules out those two distinct actual
exterior vertices even when there is no edge between them. -/
theorem pair_contact_cut [DecidableRel G.Adj]
    {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) {x y : V}
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (s t : Finset (Fin (2*k))) (eqx : contacts G c x = s) (eqy : contacts G c y = t)
    (w : Nat)
    (checked : cycleWitness (twoOutsideGraph g (maskList s) (maskList t) false) w = true) :
    x = y := by
  by_contra xy
  have sx : ∀ i ∈ maskList s, G.Adj x (c i) := by
    intro i hi
    have hh := (mem_maskList s i).1 hi
    rw [← eqx] at hh
    exact ((mem_contacts c x i).1 hh).symm
  have sy : ∀ i ∈ maskList t, G.Adj y (c i) := by
    intro i hi
    have hh := (mem_maskList t i).1 hi
    rw [← eqy] at hh
    exact ((mem_contacts c y i).1 hh).symm
  have f := two_outside_no_cycle len high c x y xy offx offy amb
    (maskList s) (maskList t) sx sy false (by intro h; contradiction) free w
  rw [checked] at f
  contradiction

#print axioms pair_contact_cut
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def spokeCount [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)] (i : Fin (2*k)) : Nat :=
  (univ.filter fun u : C8ActualIncidence.Exterior c => H.Adj (c i) u.val).card

theorem spokeCount_le_budget [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (i : Fin (2*k)) :
    spokeCount H c i ≤ Δ - rowCount g i := by
  unfold spokeCount
  have le : (univ.filter fun u : C8ActualIncidence.Exterior c => H.Adj (c i) u.val) ⊆
      (univ.filter fun u : C8ActualIncidence.Exterior c => G.Adj (c i) u.val) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hu).2⟩
  apply (card_le_card le).trans
  simpa only [rowCount_chart c amb] using (C8ActualIncidence.row_bound G c i Δ (cap (c i)))

theorem spokeCount_empty [Fintype V] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)] (i : Fin (2*k))
    (none : ∀ x, (∀ j, x ≠ c j) → ¬ H.Adj (c i) x) :
    spokeCount H c i = 0 := by
  unfold spokeCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact none u.val (fun j e => u.property ⟨j,e.symm⟩) (mem_filter.mp hu).2

theorem bound_from_stocks [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (stock : Fin (2*k) → Nat) (bound : Nat)
    (le : ∀ i, spokeCount H c i ≤ stock i)
    (arith : (insideCand (k := k) g).card + (∑ i, stock i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  have int := interior_le_insideCand c amb hpair strong sub
  have count := C8ActualIncidence.total_le H c cover
  have stocks : (∑ i, spokeCount H c i) ≤ ∑ i, stock i :=
    sum_le_sum fun i _ => le i
  change H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at count
  omega

def restrictedStock (g : Graph) (Δ : Nat) (allowed : Finset (Fin (2*k)))
    (i : Fin (2*k)) : Nat := if i ∈ allowed then Δ - rowCount g i else 0

theorem bound_from_allowed_roots [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (allowed : Finset (Fin (2*k)))
    (used : ∀ i x, (∀ j, x ≠ c j) → H.Adj (c i) x → i ∈ allowed)
    (arith : (insideCand (k := k) g).card + (∑ i, restrictedStock g Δ allowed i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  refine bound_from_stocks g c amb hpair sub strong cover (restrictedStock g Δ allowed) bound ?_ arith
  intro i
  by_cases yes : i ∈ allowed
  · simpa only [restrictedStock, if_pos yes] using spokeCount_le_budget g c amb sub Δ cap i
  · have zero := spokeCount_empty c i (fun x off edge => yes (used i x off edge))
    simp [restrictedStock, yes, zero]

theorem singleton_contact_cut {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (a b : Fin (2*k)) (ab : a ≠ b) (non : adj g a.val b.val = false)
    (nocrossA : ∀ x, (∀ i, x ≠ c i) → H.Adj (c a) x → ¬ G.Adj x (c b))
    (nocrossB : ∀ y, (∀ i, y ≠ c i) → H.Adj (c b) y → ¬ G.Adj (c a) y)
    (w : Nat) (test : cycleWitness (twoOutsideGraph g [a] [b] true) w = true) :
    (∀ x, (∀ i, x ≠ c i) → ¬ H.Adj (c a) x) ∨
    (∀ y, (∀ i, y ≠ c i) → ¬ H.Adj (c b) y) := by
  classical
  by_cases ex : ∃ x, (∀ i, x ≠ c i) ∧ H.Adj (c a) x
  · right
    obtain ⟨x, hx, ha⟩ := ex
    intro y hy hb
    have nx := nocrossA x hx ha
    have ny := nocrossB y hy hb
    have ne : x ≠ y := by intro e; exact nx (e ▸ (sub hb).symm)
    have no : ¬ G.Adj (c a) (c b) := by
      intro h
      have e := (amb a b).2 h
      rw [non] at e
      contradiction
    have cross := forced_cross ne c hx hy ab ha hb no nx ny strong
    have free' := two_outside_no_cycle len high c x y ne hx hy amb [a] [b]
      (by intro i hi; have e : i = a := List.mem_singleton.mp hi; subst i; exact (sub ha).symm)
      (by intro i hi; have e : i = b := List.mem_singleton.mp hi; subst i; exact (sub hb).symm)
      true (fun _ => cross) free w
    rw [test] at free'
    contradiction
  · left
    exact fun x hx ha => ex ⟨x,hx,ha⟩

#print axioms spokeCount_le_budget
#print axioms spokeCount_empty
#print axioms bound_from_stocks
#print axioms bound_from_allowed_roots
#print axioms singleton_contact_cut
end C6Skeleton.ContactMask

namespace C6OppositePairStocks

open Finset
open scoped BigOperators

/-- Both sides of a matching pair cannot have distinct outside neighbors.
If both sides are used, every spoke on them ends at the same single outside
vertex. The two-spoke option is available only when an admissible column
can contain both sides. -/
theorem pair_stock {U : Type*} [Fintype U]
    (L R : U → Prop) [DecidablePred L] [DecidablePred R]
    (l r cross : Nat) (hc : ∀ u, L u → R u → 2 ≤ cross)
    (lb : (univ.filter L).card ≤ l) (rb : (univ.filter R).card ≤ r)
    (opposite : ∀ x y, L x → R y → x = y) :
    (univ.filter L).card + (univ.filter R).card ≤ max l (max r cross) := by
  classical
  by_cases le : (univ.filter L).Nonempty
  · by_cases re : (univ.filter R).Nonempty
    · obtain ⟨x,hx⟩ := le
      obtain ⟨y,hy⟩ := re
      have lx := (mem_filter.mp hx).2
      have ry := (mem_filter.mp hy).2
      have eq := opposite x y lx ry
      subst y
      have a : (univ.filter L).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite p x (mem_filter.mp hp).2 ry).trans
          (opposite q x (mem_filter.mp hq).2 ry).symm)
      have b : (univ.filter R).card ≤ 1 := card_le_one.mpr (fun p hp q hq =>
        (opposite x p lx (mem_filter.mp hp).2).symm.trans
          (opposite x q lx (mem_filter.mp hq).2))
      have h := hc x lx ry
      exact (show (univ.filter L).card + (univ.filter R).card ≤ cross by omega).trans
        ((le_max_right r cross).trans (le_max_right l (max r cross)))
    · have z : univ.filter R = ∅ := not_nonempty_iff_eq_empty.mp re
      simpa only [z,card_empty,Nat.add_zero] using lb.trans (le_max_left l (max r cross))
  · have z : univ.filter L = ∅ := not_nonempty_iff_eq_empty.mp le
    simpa only [z,card_empty,Nat.zero_add] using rb.trans
      ((le_max_left r cross).trans (le_max_right l (max r cross)))

theorem pair_total {I U : Type*} [Fintype I] [Fintype U]
    (T : I × Bool → U → Prop) [DecidableRel T]
    (room : I × Bool → Nat) (cross : I → Nat)
    (column : ∀ i u, T (i,false) u → T (i,true) u → 2 ≤ cross i)
    (row : ∀ p, (univ.filter (T p)).card ≤ room p)
    (opp : ∀ i x y, T (i,false) x → T (i,true) y → x = y) :
    (∑ p, (univ.filter (T p)).card) ≤
      ∑ i, max (room (i,false)) (max (room (i,true)) (cross i)) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  simpa only [Nat.add_comm] using pair_stock (T (i,false)) (T (i,true))
    (room (i,false)) (room (i,true)) (cross i) (column i)
    (row (i,false)) (row (i,true)) (opp i)

#print axioms pair_stock
#print axioms pair_total
end C6OppositePairStocks
namespace C6OrientedCount
open Finset

/-- Count primary-incidence edges, secondary-secondary edges, and the at
most one outside edge at each secondary. No disjointness of the three images
is needed for the upper bound. -/
theorem edge_count {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (p q : Fin k → V) (sub : H ≤ G)
    (cap : ∀ i, G.degree (p i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i, x = p i) ∨ (∃ i, x = q i) ∨ (∃ i, y = p i) ∨ (∃ i, y = q i))
    (sparse : ∀ i x y,
      (¬ ∃ j, x = p j ∨ x = q j) → (¬ ∃ j, y = p j ∨ y = q j) →
      H.Adj (q i) x → H.Adj (q i) y → x = y) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  let N (i : Fin k) := G.neighborFinset (p i)
  let A : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma N).image fun e => s(p e.1,e.2)
  let B : Finset (Sym2 V) := ((⊤ : SimpleGraph (Fin k)).edgeFinset).image (Sym2.map q)
  let O (i : Fin k) :=
    (H.neighborFinset (q i)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
  let C : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma O).image fun e => s(q e.1,e.2)
  have aSize : A.card ≤ k * Δ := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp
  have bSize : B.card ≤ k.choose 2 := by
    apply Finset.card_image_le.trans
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have oSize (i : Fin k) : (O i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    exact sparse i x y ox oy ((H.mem_neighborFinset _ _).mp hx)
      ((H.mem_neighborFinset _ _).mp hy)
  have cSize : C.card ≤ k := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum fun i _ => oSize i
      _ = _ := by simp
  have primary (i : Fin k) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ A :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _, (G.mem_neighborFinset _ _).mpr (sub h)⟩, rfl⟩
  have internal (i j : Fin k) (h : H.Adj (q i) (q j)) : s(q i,q j) ∈ B := by
    have ne : i ≠ j := fun he => h.ne (congrArg q he)
    exact mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
      ((⊤ : SimpleGraph (Fin k)).mem_edgeSet.mpr ne), rfl⟩
  have external (i : Fin k) (y : V) (out : ¬ ∃ j, y = p j ∨ y = q j)
      (h : H.Adj (q i) y) : s(q i,y) ∈ C :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, out⟩⟩, rfl⟩
  have classifySecondary (i : Fin k) (y : V) (h : H.Adj (q i) y) :
      s(q i,y) ∈ (A ∪ B) ∪ C := by
    by_cases out : ∃ j, y = p j ∨ y = q j
    · obtain ⟨j, rfl | rfl⟩ := out
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary j _ h.symm))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (internal i j h))))
    · exact mem_union.mpr (Or.inr (external i y out h))
  have subset : H.edgeFinset ⊆ (A ∪ B) ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i y h))))
      · exact classifySecondary i y h
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i x h.symm))))
      · rw [Sym2.eq_swap]
        exact classifySecondary i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le (A ∪ B) C
  have hv := Finset.card_union_le A B
  omega

#print axioms edge_count

/-- Orient a matched pair towards a secondary with at most one neighbor
outside the matching support. The only use of maximality is supplied as
`opposite`; the matching cover (no edge with both endpoints unmatched) is
supplied separately. -/
theorem edge_count_from_opposite {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i b, x = e i b) ∨ (∃ i b, y = e i b))
    (opposite : ∀ i x y,
      (¬ ∃ j b, x = e j b) → (¬ ∃ j b, y = e j b) →
      H.Adj (e i false) x → H.Adj (e i true) y → x = y) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  let Out (x : V) := ¬ ∃ j b, x = e j b
  let HB (i : Fin k) : Prop := ∃ y, Out y ∧ H.Adj (e i true) y
  let p (i : Fin k) := if HB i then e i true else e i false
  let q (i : Fin k) := if HB i then e i false else e i true
  have all (i : Fin k) (b : Bool) : e i b = p i ∨ e i b = q i := by
    by_cases h : HB i <;> cases b <;> simp [p,q,h]
  have outside (x : V) (hx : ¬ ∃ j, x = p j ∨ x = q j) : Out x := by
    rintro ⟨j,b,rfl⟩
    exact hx ⟨j,all j b⟩
  refine edge_count G H k Δ p q sub (fun i => cap (p i)) ?_ ?_
  · intro x y h
    rcases cover h with ⟨i,b,rfl⟩ | ⟨i,b,rfl⟩ <;> rcases all i b with hb | hb
    · exact Or.inl ⟨i,hb⟩
    · exact Or.inr (Or.inl ⟨i,hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hb⟩))
  · intro i x y hx hy hax hay
    by_cases h : HB i
    · obtain ⟨z,hz,haz⟩ := show HB i from h
      have hxz := opposite i x z (outside x hx) hz (by simpa [q,h] using hax) haz
      have hyz := opposite i y z (outside y hy) hz (by simpa [q,h] using hay) haz
      exact hxz.trans hyz.symm
    · have hx' : H.Adj (e i true) x := by simpa [q,h] using hax
      exact (h ⟨x, outside x hx, hx'⟩).elim

#print axioms edge_count_from_opposite

end C6OrientedCount


namespace C6MaxMatching
open Finset

variable {V : Type*} [DecidableEq V]

def Apart (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem Apart.symm {e f : V × V} (h : Apart e f) : Apart f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

def IsMatching (R : V → V → Prop) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2 ∧ R e.1 e.2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Apart e f)

def Unmatched (M : Finset (V × V)) (z : V) : Prop :=
  ∀ e ∈ M, z ≠ e.1 ∧ z ≠ e.2

/-- Replace (xy) by (xu,yv) if the two new endpoints are different
and previously unmatched. Consequently in a maximum matching such two
unmatched neighbors must be the same. -/
theorem unmatched_neighbors_eq {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {x y u v : V} (hxy : (x,y) ∈ M)
    (hu : Unmatched M u) (hv : Unmatched M v)
    (hxu : R x u) (hyv : R y v) : u = v := by
  by_contra hne
  let B := M.erase (x,y)
  let N := insert (x,u) (insert (y,v) B)
  have base {e : V × V} (he : e ∈ B) : e ∈ M := mem_of_mem_erase he
  have nx : (x,u) ∉ B := by
    intro hh
    exact (hu (x,u) (base hh)).2 rfl
  have ny : (y,v) ∉ B := by
    intro hh
    exact (hv (y,v) (base hh)).2 rfl
  have xy : x ≠ y := (hM.1 (x,y) hxy).1
  have nxy : (x,u) ≠ (y,v) := fun e => xy (congrArg Prod.fst e)
  have X : ∀ e ∈ B, Apart (x,u) e := by
    intro e he
    have h := hM.2 (x,y) hxy e (base he) (ne_of_mem_erase he).symm
    exact ⟨h.1,h.2.1,(hu e (base he)).1,(hu e (base he)).2⟩
  have Y : ∀ e ∈ B, Apart (y,v) e := by
    intro e he
    have h := hM.2 (x,y) hxy e (base he) (ne_of_mem_erase he).symm
    exact ⟨h.2.2.1,h.2.2.2,(hv e (base he)).1,(hv e (base he)).2⟩
  have cross : Apart (x,u) (y,v) :=
    ⟨xy,(hv (x,y) hxy).1.symm,(hu (x,y) hxy).2,hne⟩
  have hm : IsMatching R N := by
    constructor
    · intro e he
      simp only [N, mem_insert] at he
      rcases he with rfl | rfl | he
      · exact ⟨(hu (x,y) hxy).1.symm,hxu⟩
      · exact ⟨(hv (x,y) hxy).2.symm,hyv⟩
      · exact hM.1 e (base he)
    · intro e he f hf hne
      simp only [N, mem_insert] at he hf
      rcases he with rfl | rfl | he <;> rcases hf with rfl | rfl | hf
      · exact (hne rfl).elim
      · exact cross
      · exact X f hf
      · exact cross.symm
      · exact (hne rfl).elim
      · exact Y f hf
      · exact (X e he).symm
      · exact (Y e he).symm
      · exact hM.2 e (base he) f (base hf) hne
  have hnot : (x,u) ∉ insert (y,v) B := by simp [nxy,nx]
  have hc : N.card = M.card + 1 := by
    change (insert (x,u) (insert (y,v) B)).card = M.card + 1
    rw [card_insert_of_notMem hnot, card_insert_of_notMem ny]
    have hB : B.card = M.card - 1 := card_erase_of_mem hxy
    have hp := card_pos.mpr ⟨(x,y),hxy⟩
    omega
  have hb := maximal N hm
  omega

/-- At least one endpoint of a matched edge has at most one unmatched neighbor. -/
theorem one_endpoint_sparse {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {x y : V} (hxy : (x,y) ∈ M) :
    (∀ u v, Unmatched M u → Unmatched M v → R x u → R x v → u = v) ∨
    (∀ u v, Unmatched M u → Unmatched M v → R y u → R y v → u = v) := by
  classical
  by_cases h : ∃ w, Unmatched M w ∧ R y w
  · obtain ⟨w, hw, hy⟩ := h
    left
    intro u v hu hv hxu hxv
    exact (unmatched_neighbors_eq hM maximal hxy hu hw hxu hy).trans
      (unmatched_neighbors_eq hM maximal hxy hv hw hxv hy).symm
  · right
    intro u v hu _ hy _
    exact (h ⟨u,hu,hy⟩).elim

#print axioms unmatched_neighbors_eq
#print axioms one_endpoint_sparse

theorem unmatched_independent {R : V → V → Prop} {M : Finset (V × V)}
    (hM : IsMatching R M)
    (maximal : ∀ N, IsMatching R N → N.card ≤ M.card)
    {u v : V} (hu : Unmatched M u) (hv : Unmatched M v) (hn : u ≠ v) :
    ¬ R u v := by
  intro huv
  have hnew : (u,v) ∉ M := fun hm => (hu (u,v) hm).1 rfl
  have hsep : ∀ e ∈ M, Apart (u,v) e := by
    intro e he
    exact ⟨(hu e he).1, (hu e he).2, (hv e he).1, (hv e he).2⟩
  have hm : IsMatching R (insert (u,v) M) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨hn, huv⟩
      · exact hM.1 e he
    · intro e he f hf hne
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · exact (hne rfl).elim
      · exact hsep f hf
      · exact (hsep e he).symm
      · exact hM.2 e he f hf hne
  have hh := maximal (insert (u,v) M) hm
  rw [card_insert_of_notMem hnew] at hh
  omega

theorem small_matching_bound_arithmetic {k Δ edges : ℕ} (hk : k ≤ 3) (hd : 7 ≤ Δ)
    (bound : edges ≤ k * Δ + k.choose 2 + k) :
    edges ≤ 7 * Δ - 21 := by
  interval_cases k <;> norm_num at bound ⊢ <;> omega

#print axioms unmatched_independent
#print axioms small_matching_bound_arithmetic
end C6MaxMatching

namespace C6MaxMatching
open Finset

/-- A labelled collection of pairwise-disjoint graph edges, viewed as a
finite set of ordered edge representatives. -/
def reps {V : Type} [DecidableEq V] {k : ℕ} (e : Fin k → Bool → V) :
    Finset (V × V) := (univ : Finset (Fin k)).image fun i => (e i false, e i true)

theorem reps_matching {V : Type} [DecidableEq V] {k : ℕ}
    {H : SimpleGraph V} {e : Fin k → Bool → V}
    (inject : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true)) :
    IsMatching H.Adj (reps e) := by
  constructor
  · intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨(edges i).ne, edges i⟩
  · intro f hf g hg hfg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    have hne : i ≠ j := fun h => hfg (congrArg (fun t => (e t false,e t true)) h)
    have diff (a b : Bool) : e i a ≠ e j b :=
      fun h => hne (congrArg Prod.fst (@inject (i,a) (j,b) h))
    exact ⟨diff false false,diff false true,diff true false,diff true true⟩

theorem reps_card {V : Type} [DecidableEq V] {k : ℕ}
    {e : Fin k → Bool → V}
    (inject : Function.Injective (fun p : Fin k × Bool => e p.1 p.2)) :
    (reps e).card = k := by
  have f : Function.Injective (fun i : Fin k => (e i false,e i true)) :=
    fun i j h => congrArg Prod.fst
      (@inject (i,false) (j,false) (congrArg Prod.fst h))
  unfold reps
  rw [card_image_of_injective _ f, card_univ, Fintype.card_fin]

theorem reps_unmatched_iff {V : Type} [DecidableEq V] {k : ℕ}
    (e : Fin k → Bool → V) (v : V) :
    Unmatched (reps e) v ↔ ¬ ∃ i b, v = e i b := by
  constructor
  · intro h
    rintro ⟨i,b,rfl⟩
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    cases b
    · exact (h _ hi).1 rfl
    · exact (h _ hi).2 rfl
  · intro h f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact ⟨fun hv => h ⟨i,false,hv⟩, fun hv => h ⟨i,true,hv⟩⟩

/-- Bound an actual graph using a largest family of disjoint edge
representatives. Maximality here is by cardinality, not by inclusion. -/
theorem edge_count_of_maximum {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ Δ)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + k := by
  classical
  have hm := reps_matching inj edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card inj]
    exact maximum N h
  apply C6OrientedCount.edge_count_from_opposite G H k Δ e sub cap
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hmax ((reps_unmatched_iff e x).mpr (fun ⟨i,b,hh⟩ => h.1 i b hh))
      ((reps_unmatched_iff e y).mpr (fun ⟨i,b,hh⟩ => h.2 i b hh)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact unmatched_neighbors_eq hm hmax hi
      ((reps_unmatched_iff e x).mpr hx) ((reps_unmatched_iff e y).mpr hy) hix hiy

theorem small_maximum_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ Δ)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k)
    (hk : k ≤ 3) (hd : 7 ≤ Δ) :
    H.edgeFinset.card ≤ 7*Δ - 21 :=
  small_matching_bound_arithmetic hk hd (edge_count_of_maximum G H k Δ e sub cap inj edges maximum)

#print axioms edge_count_of_maximum
#print axioms small_maximum_edge_bound

/-- Every finite actual graph has an injectively indexed largest family
of disjoint edges. The objective counts unordered edges once because
two orientations of the same edge cannot occur together. -/
theorem exists_maximum_indexed {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    ∃ k : ℕ, ∃ e : Fin k → Bool → V,
      Function.Injective (fun p : Fin k × Bool => e p.1 p.2) ∧
      (∀ i, H.Adj (e i false) (e i true)) ∧
      (∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k) := by
  classical
  let F := (univ : Finset (Finset (V × V))).filter (IsMatching H.Adj)
  have empty : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsMatching]⟩⟩
  obtain ⟨M,hMF,hMax⟩ := exists_max_image F Finset.card empty
  have hM := (mem_filter.mp hMF).2
  let lab := M.equivFin.symm
  let e (i : Fin M.card) (b : Bool) := if b then (lab i).val.2 else (lab i).val.1
  refine ⟨M.card,e,?_,?_,?_⟩
  · intro p q h
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    change e i a = e j b at h
    by_cases hij : i = j
    · subst j
      have ne := (hM.1 _ (lab i).property).1
      cases a <;> cases b <;> simp_all [e]
    · have hd : (lab i).val ≠ (lab j).val := fun hh => hij (lab.injective (Subtype.ext hh))
      have hs := hM.2 _ (lab i).property _ (lab j).property hd
      cases a <;> cases b <;> simp [e] at h
      · exact (hs.1 h).elim
      · exact (hs.2.1 h).elim
      · exact (hs.2.2.1 h).elim
      · exact (hs.2.2.2 h).elim
  · intro i
    exact (hM.1 _ (lab i).property).2
  · intro N hN
    exact hMax N (mem_filter.mpr ⟨mem_univ _,hN⟩)

/-- End-to-end for the finite graph branch in which all matchings have
at most three edges, using the precise ordered-representative predicate. -/
theorem small_matching_cap_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Δ : ℕ) (hd : 7 ≤ Δ) (sub : H ≤ G) (cap : ∀ x, G.degree x ≤ Δ)
    (matchCap : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3) :
    H.edgeFinset.card ≤ 7*Δ - 21 := by
  obtain ⟨k,e,hi,he,hm⟩ := exists_maximum_indexed H
  have hk : k ≤ 3 := by
    have h := matchCap (reps e) (reps_matching hi he)
    simpa only [reps_card hi] using h
  exact small_maximum_edge_bound G H k Δ e sub cap hi he hm hk hd

#print axioms exists_maximum_indexed
#print axioms small_matching_cap_edge_bound

end C6MaxMatching

namespace C6OrientedCount
open Finset
theorem edge_count_budget {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k Δ Bnd : ℕ) (p q : Fin k → V) (sub : H ≤ G)
    (cap : ∀ i, G.degree (p i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i, x = p i) ∨ (∃ i, x = q i) ∨ (∃ i, y = p i) ∨ (∃ i, y = q i))
    (budget : (∑ i : Fin k, ((H.neighborFinset (q i)).filter
      fun x => ¬ ∃ j, x = p j ∨ x = q j).card) ≤ Bnd) :
    H.edgeFinset.card ≤ k * Δ + k.choose 2 + Bnd := by
  classical
  let N (i : Fin k) := G.neighborFinset (p i)
  let A : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma N).image fun e => s(p e.1,e.2)
  let B : Finset (Sym2 V) := ((⊤ : SimpleGraph (Fin k)).edgeFinset).image (Sym2.map q)
  let O (i : Fin k) :=
    (H.neighborFinset (q i)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
  let C : Finset (Sym2 V) := ((univ : Finset (Fin k)).sigma O).image fun e => s(q e.1,e.2)
  have aSize : A.card ≤ k * Δ := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : Fin k, Δ := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp
  have bSize : B.card ≤ k.choose 2 := by
    apply Finset.card_image_le.trans
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have cSize : C.card ≤ Bnd := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    exact budget
  have primary (i : Fin k) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ A :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _, (G.mem_neighborFinset _ _).mpr (sub h)⟩, rfl⟩
  have internal (i j : Fin k) (h : H.Adj (q i) (q j)) : s(q i,q j) ∈ B := by
    have ne : i ≠ j := fun he => h.ne (congrArg q he)
    exact mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
      ((⊤ : SimpleGraph (Fin k)).mem_edgeSet.mpr ne), rfl⟩
  have external (i : Fin k) (y : V) (out : ¬ ∃ j, y = p j ∨ y = q j)
      (h : H.Adj (q i) y) : s(q i,y) ∈ C :=
    mem_image.mpr ⟨⟨i,y⟩, mem_sigma.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, out⟩⟩, rfl⟩
  have classifySecondary (i : Fin k) (y : V) (h : H.Adj (q i) y) :
      s(q i,y) ∈ (A ∪ B) ∪ C := by
    by_cases out : ∃ j, y = p j ∨ y = q j
    · obtain ⟨j, rfl | rfl⟩ := out
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary j _ h.symm))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (internal i j h))))
    · exact mem_union.mpr (Or.inr (external i y out h))
  have subset : H.edgeFinset ⊆ (A ∪ B) ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i y h))))
      · exact classifySecondary i y h
      · rw [Sym2.eq_swap]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (primary i x h.symm))))
      · rw [Sym2.eq_swap]
        exact classifySecondary i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le (A ∪ B) C
  have hv := Finset.card_union_le A B
  omega


/-- If every endpoint has at most one neighbor outside the matching support,
count all support-support edges and all exterior edges. -/
theorem support_sparse_count {V I : Type*} [Fintype V] [Fintype I]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : I → V)
    (cover : ∀ ⦃x y⦄, H.Adj x y → (∃ i, x = p i) ∨ (∃ i, y = p i))
    (sparse : ∀ i x y, (¬ ∃ j, x = p j) → (¬ ∃ j, y = p j) →
      H.Adj (p i) x → H.Adj (p i) y → x = y) :
    H.edgeFinset.card ≤ (Fintype.card I).choose 2 + Fintype.card I := by
  classical
  let B : Finset (Sym2 V) := (⊤ : SimpleGraph I).edgeFinset.image (Sym2.map p)
  let O (i : I) := (H.neighborFinset (p i)).filter fun x => ¬ ∃ j, x = p j
  let C : Finset (Sym2 V) := ((univ : Finset I).sigma O).image fun e => s(p e.1,e.2)
  have bSize : B.card ≤ (Fintype.card I).choose 2 :=
    Finset.card_image_le.trans_eq SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  have oSize (i : I) : (O i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    exact sparse i x y ox oy ((H.mem_neighborFinset _ _).mp hx)
      ((H.mem_neighborFinset _ _).mp hy)
  have cSize : C.card ≤ Fintype.card I := by
    apply Finset.card_image_le.trans
    rw [card_sigma]
    calc
      _ ≤ ∑ _ : I, (1 : ℕ) := Finset.sum_le_sum fun i _ => oSize i
      _ = _ := by simp
  have classify (i : I) (y : V) (h : H.Adj (p i) y) : s(p i,y) ∈ B ∪ C := by
    by_cases b : ∃ j, y = p j
    · obtain ⟨j,rfl⟩ := b
      have ne : i ≠ j := fun he => h.ne (congrArg p he)
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨s(i,j), SimpleGraph.mem_edgeFinset.mpr
        ((⊤ : SimpleGraph I).mem_edgeSet.mpr ne), rfl⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨⟨i,y⟩,mem_sigma.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h, b⟩⟩,rfl⟩))
  have subset : H.edgeFinset ⊆ B ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact classify i y h
      · rw [Sym2.eq_swap]
        exact classify i x h.symm
  have hs := Finset.card_le_card subset
  have hu := Finset.card_union_le B C
  omega

/-- Degree-six sharpening, routed by whether any endpoint has no exterior
neighbor. If every endpoint has an exterior neighbor, opposite-end
uniqueness makes each endpoint exterior-sparse. -/
theorem degree_six_from_opposite {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ 6) (small : k ≤ 3)
    (cover : ∀ ⦃x y⦄, H.Adj x y →
      (∃ i b, x = e i b) ∨ (∃ i b, y = e i b))
    (opposite : ∀ i x y,
      (¬ ∃ j b, x = e j b) → (¬ ∃ j b, y = e j b) →
      H.Adj (e i false) x → H.Adj (e i true) y → x = y) :
    H.edgeFinset.card ≤ 23 := by
  classical
  let Out (x : V) := ¬ ∃ j b, x = e j b
  let Has (i : Fin k) (b : Bool) : Prop := ∃ y, Out y ∧ H.Adj (e i b) y
  by_cases all : ∀ i b, Has i b
  · let e' (a : Fin k × Bool) := e a.1 a.2
    have hb := support_sparse_count H e' (by
      intro x y h
      rcases cover h with ⟨i,b,he⟩ | ⟨i,b,he⟩
      · exact Or.inl ⟨(i,b),he⟩
      · exact Or.inr ⟨(i,b),he⟩) (by
      intro a x y hx hy hax hay
      have ox : Out x := fun ⟨i,b,h⟩ => hx ⟨(i,b),h⟩
      have oy : Out y := fun ⟨i,b,h⟩ => hy ⟨(i,b),h⟩
      obtain ⟨i,b⟩ := a
      cases b
      · obtain ⟨z,oz,haz⟩ := all i true
        exact (opposite i x z ox oz hax haz).trans (opposite i y z oy oz hay haz).symm
      · obtain ⟨z,oz,haz⟩ := all i false
        exact (opposite i z x oz ox haz hax).symm.trans (opposite i z y oz oy haz hay))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hb
    have arith (n : ℕ) (hn : n ≤ 3) : (n * 2).choose 2 + n * 2 ≤ 23 := by
      interval_cases n <;> decide
    exact hb.trans (arith k small)
  · push Not at all
    obtain ⟨i,b,hb⟩ := all
    let p (j : Fin k) := if Has j true then e j true else e j false
    let q (j : Fin k) := if Has j true then e j false else e j true
    have same (j : Fin k) (t : Bool) : e j t = p j ∨ e j t = q j := by
      by_cases h : Has j true <;> cases t <;> simp [p,q,h]
    have outside (x : V) (hx : ¬ ∃ j, x = p j ∨ x = q j) : Out x := by
      rintro ⟨j,b,rfl⟩
      exact hx ⟨j,same j b⟩
    let O (j : Fin k) := (H.neighborFinset (q j)).filter fun x => ¬ ∃ j, x = p j ∨ x = q j
    have sparse (j : Fin k) : (O j).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ax,ox⟩ := mem_filter.mp hx
      obtain ⟨ay,oy⟩ := mem_filter.mp hy
      have hax := (H.mem_neighborFinset _ _).mp ax
      have hay := (H.mem_neighborFinset _ _).mp ay
      by_cases h : Has j true
      · obtain ⟨z,hz,haz⟩ := show Has j true from h
        have hxz := opposite j x z (outside x ox) hz (by simpa [q,h] using hax) haz
        have hyz := opposite j y z (outside y oy) hz (by simpa [q,h] using hay) haz
        exact hxz.trans hyz.symm
      · have hx' : H.Adj (e j true) x := by simpa [q,h] using hax
        exact (h ⟨x, outside x ox, hx'⟩).elim
    have empty : O i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ha,ho⟩ := mem_filter.mp hx
      have hadj := (H.mem_neighborFinset _ _).mp ha
      by_cases h : Has i true
      · cases b
        · exact hb ⟨x, outside x ho, by simpa [q,h] using hadj⟩
        · exact hb h
      · exact h ⟨x, outside x ho, by simpa [q,h] using hadj⟩
    have sumCap : (∑ j : Fin k, (O j).card) ≤ k - 1 := by
      rw [← Finset.sum_erase_add _ _ (mem_univ i)]
      simp only [empty,card_empty,add_zero]
      calc
        _ ≤ ∑ j ∈ (univ : Finset (Fin k)).erase i, (1 : ℕ) :=
          Finset.sum_le_sum fun j _ => sparse j
        _ = _ := by simp
    have hh := edge_count_budget G H k 6 (k-1) p q sub (fun j => cap (p j))
      (by
        intro x y h
        rcases cover h with ⟨j,b,rfl⟩ | ⟨j,b,rfl⟩ <;> rcases same j b with he | he
        · exact Or.inl ⟨j,he⟩
        · exact Or.inr (Or.inl ⟨j,he⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨j,he⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j,he⟩))) sumCap
    have arith (n : ℕ) (hn : n ≤ 3) : n * 6 + n.choose 2 + (n - 1) ≤ 23 := by
      interval_cases n <;> decide
    exact hh.trans (arith k small)

#print axioms edge_count_budget
#print axioms support_sparse_count
#print axioms degree_six_from_opposite
end C6OrientedCount


namespace C6MaxMatching
open Finset

theorem degree_six_of_maximum {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (e : Fin k → Bool → V) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ 6)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k)
    (small : k ≤ 3) : H.edgeFinset.card ≤ 23 := by
  classical
  have hm := reps_matching inj edges
  have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
    intro N h
    rw [reps_card inj]
    exact maximum N h
  apply C6OrientedCount.degree_six_from_opposite G H k e sub cap small
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hmax ((reps_unmatched_iff e x).mpr (fun ⟨i,b,hh⟩ => h.1 i b hh))
      ((reps_unmatched_iff e y).mpr (fun ⟨i,b,hh⟩ => h.2 i b hh)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ reps e := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact unmatched_neighbors_eq hm hmax hi
      ((reps_unmatched_iff e x).mpr hx) ((reps_unmatched_iff e y).mpr hy) hix hiy

theorem degree_six_small_matching_bound {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (cap : ∀ x, G.degree x ≤ 6)
    (matchCap : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3) :
    H.edgeFinset.card ≤ 23 := by
  obtain ⟨k,e,hi,he,hm⟩ := exists_maximum_indexed H
  have hk : k ≤ 3 := by
    have h := matchCap (reps e) (reps_matching hi he)
    simpa only [reps_card hi] using h
  exact degree_six_of_maximum G H k e sub cap hi he hm hk

#print axioms degree_six_of_maximum
#print axioms degree_six_small_matching_bound
end C6MaxMatching

namespace C6Skeleton.ContactMask

open Ports Finset
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def pairIndex (i : Fin (2*k)) : Fin k × Bool :=
  (⟨i.val/2,by have := i.isLt; omega⟩, decide (i.val%2=1))

def pairIndexEquiv (k : Nat) : (Fin k × Bool) ≃ Fin (2*k) where
  toFun p := pairEnd p.1 p.2
  invFun := pairIndex
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b
      · change (2*i.val+0)/2 = i.val
        omega
      · change (2*i.val+1)/2 = i.val
        omega
    · cases b <;> simp [pairIndex,pairEnd,Bool.toNat] <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    by_cases h : i.val%2=1 <;> simp [pairIndex,pairEnd,h,Bool.toNat] <;> omega

def pairRoom (g : Graph) (Δ : ℕ) (bank : List (Finset (Fin (2*k))))
    (i : Fin (2*k)) : Nat :=
  if bank.any (fun s => decide (i ∈ potential g s)) then Δ-rowCount g i else 0

def pairCross (g : Graph) (bank : List (Finset (Fin (2*k)))) (q : Fin k) : Nat :=
  if bank.any (fun s => decide
    (pairEnd q false ∈ potential g s ∧ pairEnd q true ∈ potential g s)) then 2 else 0

theorem graph_pair_stock_bound [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (haveType : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (opposite : ∀ (q : Fin k) x y, (∀ i, x ≠ c i) → (∀ i, y ≠ c i) →
      H.Adj (c (pairEnd q false)) x → H.Adj (c (pairEnd q true)) y → x = y)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
        (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have off (u : C8ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
    fun e => u.property ⟨i,e.symm⟩
  have allows (i : Fin (2*k)) (x : V) (offx : ∀ j, x ≠ c j) (e : H.Adj (c i) x) :
      contacts G c x ∈ bank ∧ i ∈ potential g (contacts G c x) := by
    have hi := (mem_contacts c x i).2 e
    exact ⟨haveType x offx ⟨i,hi⟩, actual_subset_potential g c x offx amb hpair sub strong hi⟩
  have stock (i : Fin (2*k)) : spokeCount H c i ≤ pairRoom g Δ bank i := by
    unfold pairRoom
    cases flag : bank.any (fun s => decide (i ∈ potential g s))
    · have z : spokeCount H c i = 0 := by
        apply spokeCount_empty c i
        intro x offx e
        obtain ⟨t,p⟩ := allows i x offx e
        have yes : bank.any (fun s => decide (i ∈ potential g s)) = true :=
          List.any_eq_true.mpr ⟨contacts G c x,t,decide_eq_true p⟩
        rw [flag] at yes
        contradiction
      simp [z]
    · simpa using (spokeCount_le_budget g c amb sub Δ cap i)
  have cross (q : Fin k) (u : C8ActualIncidence.Exterior c)
      (l : H.Adj (c (pairEnd q false)) u.val) (r : H.Adj (c (pairEnd q true)) u.val) :
      2 ≤ pairCross g bank q := by
    obtain ⟨ta,la⟩ := allows (pairEnd q false) u.val (off u) l
    obtain ⟨_,ra⟩ := allows (pairEnd q true) u.val (off u) r
    have yes : bank.any (fun s => decide (pairEnd q false ∈ potential g s ∧
      pairEnd q true ∈ potential g s)) = true :=
      List.any_eq_true.mpr ⟨contacts G c u.val,ta,decide_eq_true ⟨la,ra⟩⟩
    unfold pairCross
    rw [yes]
    simp
  let T (p : Fin k × Bool) (u : C8ActualIncidence.Exterior c) : Prop :=
    H.Adj (c (pairEnd p.1 p.2)) u.val
  letI : DecidableRel T := fun p u => inferInstanceAs (Decidable (H.Adj (c (pairEnd p.1 p.2)) u.val))
  have total := C6OppositePairStocks.pair_total T
    (fun p => pairRoom g Δ bank (pairEnd p.1 p.2)) (pairCross g bank)
    cross (fun p => stock (pairEnd p.1 p.2))
    (fun q x y l r => Subtype.ext (opposite q x.val y.val (off x) (off y) l r))
  have eq : (∑ p : Fin k × Bool, (univ.filter (T p)).card) =
      ∑ i : Fin (2*k), spokeCount H c i :=
    Equiv.sum_comp (pairIndexEquiv k) (fun i => spokeCount H c i)
  change (∑ p : Fin k × Bool, (univ.filter (T p)).card) ≤
    (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
       (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) at total
  rw [eq] at total
  have cnt := C8ActualIncidence.total_le H c cover
  change H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at cnt
  have iz := interior_le_insideCand c amb hpair strong sub
  omega

#print axioms pairIndexEquiv
#print axioms graph_pair_stock_bound
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

/-- The opposite-end and support-cover tests follow from actual maximum
matching, without assumptions about the permissible bank. -/
theorem graph_pair_stock_of_maximum {k : ℕ} {V : Type} {G H : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ k)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (haveType : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ bank (pairEnd q false))
        (max (pairRoom g Δ bank (pairEnd q true)) (pairCross g bank q))) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  let e (q : Fin k) (b : Bool) := c (pairEnd q b)
  have inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2) :=
    c.injective.comp (pairIndexEquiv k).injective
  have hm := C6MaxMatching.reps_matching inj hpair
  have hmax : ∀ N, C6MaxMatching.IsMatching H.Adj N →
      N.card ≤ (C6MaxMatching.reps e).card := by
    intro N h
    rw [C6MaxMatching.reps_card inj]
    exact maximum N h
  have off (x : V) (hx : ∀ i, x ≠ c i) : C6MaxMatching.Unmatched (C6MaxMatching.reps e) x :=
    (C6MaxMatching.reps_unmatched_iff e x).mpr (fun ⟨i,b,h⟩ => hx (pairEnd i b) h)
  refine graph_pair_stock_bound g c amb hpair sub strong ?_ Δ bound cap bank haveType ?_ arithmetic
  · intro x y hxy
    by_contra! h
    exact C6MaxMatching.unmatched_independent hm hmax
      (off x (fun i he => h.1 ⟨i,he.symm⟩))
      (off y (fun i he => h.2 ⟨i,he.symm⟩)) hxy.ne hxy
  · intro i x y hx hy hix hiy
    have hi : (e i false,e i true) ∈ C6MaxMatching.reps e :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact C6MaxMatching.unmatched_neighbors_eq hm hmax hi (off x hx) (off y hy) hix hiy

#print axioms graph_pair_stock_of_maximum
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

def pairedMaskBank {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) : List (Finset (Fin (2*k))) :=
  ((List.finRange (2*k)).sublists.map List.toFinset).filter fun s =>
    decide (maskPossible g Δ paths s ∧ (potential g s).Nonempty)

theorem pairedMaskBank_complete {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) (s : Finset (Fin (2*k)))
    (p : maskPossible g Δ paths s) (n : (potential g s).Nonempty) :
    s ∈ pairedMaskBank g Δ paths := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨maskList s, ?_, ?_⟩, decide_eq_true ⟨p,n⟩⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · ext i
    exact List.mem_toFinset.trans (mem_maskList s i)

theorem graph_admitted_pair_stocks {k : ℕ} {V : Type} {G H : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (len : g.length = 2*k) (zero : OutsideZero (k := k) g)
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ k)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 6)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q false))
        (max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q true))
          (pairCross g (pairedMaskBank g Δ paths) q))) ≤ bound) :
    H.edgeFinset.card ≤ bound :=
  graph_pair_stock_of_maximum g c amb hpair sub strong maximum Δ bound cap
    (pairedMaskBank g Δ paths)
    (fun x off used => actual_mask_in_bank g c x off len amb zero hpair sub strong
      free Δ cap paths sound _ (pairedMaskBank_complete g Δ paths) used)
    arithmetic

#print axioms graph_admitted_pair_stocks
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def pairedUpper (k : ℕ) (g : Graph) (Δ : ℕ) (paths : List (ContactPath k)) : ℕ :=
  let D := pairedMaskBank g Δ paths
  (insideCand (k := k) g).card +
    ∑ q : Fin k, max (pairRoom g Δ D (pairEnd q false))
      (max (pairRoom g Δ D (pairEnd q true)) (pairCross g D q))

def caseGraph3 (i : Nat) : C6Skeleton.Graph := supportBank3[i]!
def paths3_0 : List (ContactPath 3) := [⟨0,2,6440208⟩, ⟨0,4,6562576⟩, ⟨1,3,6497361⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_0 : paths3_0.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 0) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_0_5 : pairedUpper 3 (caseGraph3 0) 5 paths3_0 ≤ 15 := by decide +kernel
theorem regular_3_0_6 : pairedUpper 3 (caseGraph3 0) 6 paths3_0 ≤ 20 := by decide +kernel
theorem regular_3_0_7 : pairedUpper 3 (caseGraph3 0) 7 paths3_0 ≤ 25 := by decide +kernel
def paths3_1 : List (ContactPath 3) := [⟨0,1,6369856⟩, ⟨0,2,6440208⟩, ⟨0,3,6493504⟩, ⟨0,4,6562576⟩, ⟨1,3,6497281⟩, ⟨1,5,6636081⟩, ⟨2,3,6492226⟩, ⟨2,4,6553906⟩, ⟨2,5,6623298⟩, ⟨3,5,6635539⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_1 : paths3_1.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 1) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_1_5 : pairedUpper 3 (caseGraph3 1) 5 paths3_1 ≤ 15 := by decide +kernel
theorem regular_3_1_6 : pairedUpper 3 (caseGraph3 1) 6 paths3_1 ≤ 20 := by decide +kernel
theorem regular_3_1_7 : pairedUpper 3 (caseGraph3 1) 7 paths3_1 ≤ 25 := by decide +kernel
def paths3_2 : List (ContactPath 3) := [⟨0,1,6378544⟩, ⟨0,3,6505744⟩, ⟨0,4,6566416⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,5,6636289⟩, ⟨2,3,6505746⟩, ⟨2,4,6565906⟩, ⟨2,5,6636306⟩, ⟨3,4,6574339⟩, ⟨4,5,6623284⟩]
theorem pathsSound3_2 : paths3_2.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 2) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_2_5 : pairedUpper 3 (caseGraph3 2) 5 paths3_2 ≤ 15 := by decide +kernel
theorem regular_3_2_6 : pairedUpper 3 (caseGraph3 2) 6 paths3_2 ≤ 20 := by decide +kernel
theorem regular_3_2_7 : pairedUpper 3 (caseGraph3 2) 7 paths3_2 ≤ 25 := by decide +kernel
def paths3_3 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6443792⟩, ⟨0,3,6497552⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6436097⟩, ⟨1,3,6497537⟩, ⟨1,4,6567169⟩, ⟨2,3,6492242⟩, ⟨2,4,6574386⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨4,5,6619444⟩]
theorem pathsSound3_3 : paths3_3.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 3) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_3_5 : pairedUpper 3 (caseGraph3 3) 5 paths3_3 ≤ 15 := by decide +kernel
theorem regular_3_3_6 : pairedUpper 3 (caseGraph3 3) 6 paths3_3 ≤ 20 := by decide +kernel
theorem regular_3_3_7 : pairedUpper 3 (caseGraph3 3) 7 paths3_3 ≤ 25 := by decide +kernel
def paths3_4 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6443792⟩, ⟨0,3,6509072⟩, ⟨0,4,6574608⟩, ⟨0,5,6631952⟩, ⟨1,2,6436097⟩, ⟨1,3,6497537⟩, ⟨1,4,6574881⟩, ⟨2,3,6508562⟩, ⟨2,4,6574098⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨3,5,6619427⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_4 : paths3_4.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 4) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_4_5 : pairedUpper 3 (caseGraph3 4) 5 paths3_4 ≤ 15 := by decide +kernel
theorem regular_3_4_6 : pairedUpper 3 (caseGraph3 4) 6 paths3_4 ≤ 20 := by decide +kernel
theorem regular_3_4_7 : pairedUpper 3 (caseGraph3 4) 7 paths3_4 ≤ 25 := by decide +kernel
def paths3_5 : List (ContactPath 3) := [⟨0,1,6369872⟩, ⟨0,2,6435152⟩, ⟨0,3,6497552⟩, ⟨0,4,6566224⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6497537⟩, ⟨1,4,6574641⟩, ⟨2,3,6492242⟩, ⟨2,4,6574386⟩, ⟨2,5,6619442⟩, ⟨3,4,6574099⟩, ⟨4,5,6619444⟩]
theorem pathsSound3_5 : paths3_5.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 5) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_5_5 : pairedUpper 3 (caseGraph3 5) 5 paths3_5 ≤ 15 := by decide +kernel
theorem regular_3_5_6 : pairedUpper 3 (caseGraph3 5) 6 paths3_5 ≤ 20 := by decide +kernel
theorem regular_3_5_7 : pairedUpper 3 (caseGraph3 5) 7 paths3_5 ≤ 25 := by decide +kernel
def paths3_6 : List (ContactPath 3) := [⟨0,1,6369856⟩, ⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6636048⟩, ⟨1,2,6435841⟩, ⟨1,3,6497281⟩, ⟨1,5,6636321⟩, ⟨2,3,6504466⟩, ⟨2,4,6553906⟩, ⟨2,5,6635538⟩, ⟨3,4,6553891⟩, ⟨3,5,6635539⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_6 : paths3_6.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 6) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_6_5 : pairedUpper 3 (caseGraph3 6) 5 paths3_6 ≤ 15 := by decide +kernel
theorem regular_3_6_6 : pairedUpper 3 (caseGraph3 6) 6 paths3_6 ≤ 20 := by decide +kernel
theorem regular_3_6_7 : pairedUpper 3 (caseGraph3 6) 7 paths3_6 ≤ 25 := by decide +kernel
def paths3_7 : List (ContactPath 3) := [⟨0,3,6505744⟩, ⟨0,4,6566416⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,5,6636321⟩, ⟨2,3,6505746⟩, ⟨2,4,6574386⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨4,5,6623796⟩]
theorem pathsSound3_7 : paths3_7.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 7) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_7_5 : pairedUpper 3 (caseGraph3 7) 5 paths3_7 ≤ 15 := by decide +kernel
theorem regular_3_7_6 : pairedUpper 3 (caseGraph3 7) 6 paths3_7 ≤ 20 := by decide +kernel
theorem regular_3_7_7 : pairedUpper 3 (caseGraph3 7) 7 paths3_7 ≤ 25 := by decide +kernel
def paths3_8 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6631952⟩, ⟨1,2,6436161⟩, ⟨1,4,6574881⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6635826⟩, ⟨3,4,6574371⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_8 : paths3_8.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 8) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_8_5 : pairedUpper 3 (caseGraph3 8) 5 paths3_8 ≤ 15 := by decide +kernel
theorem regular_3_8_6 : pairedUpper 3 (caseGraph3 8) 6 paths3_8 ≤ 20 := by decide +kernel
theorem regular_3_8_7 : pairedUpper 3 (caseGraph3 8) 7 paths3_8 ≤ 25 := by decide +kernel
def paths3_9 : List (ContactPath 3) := [⟨0,2,6435856⟩, ⟨0,3,6509584⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6436161⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_9 : paths3_9.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 9) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_9_5 : pairedUpper 3 (caseGraph3 9) 5 paths3_9 ≤ 15 := by decide +kernel
theorem regular_3_9_6 : pairedUpper 3 (caseGraph3 9) 6 paths3_9 ≤ 20 := by decide +kernel
theorem regular_3_9_7 : pairedUpper 3 (caseGraph3 9) 7 paths3_9 ≤ 25 := by decide +kernel
def paths3_10 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509072⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6444081⟩, ⟨1,3,6505761⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574611⟩, ⟨3,5,6635811⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_10 : paths3_10.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 10) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_10_5 : pairedUpper 3 (caseGraph3 10) 5 paths3_10 ≤ 15 := by decide +kernel
theorem regular_3_10_6 : pairedUpper 3 (caseGraph3 10) 6 paths3_10 ≤ 20 := by decide +kernel
theorem regular_3_10_7 : pairedUpper 3 (caseGraph3 10) 7 paths3_10 ≤ 25 := by decide +kernel
def paths3_11 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6631952⟩, ⟨1,2,6444081⟩, ⟨1,3,6509601⟩, ⟨1,4,6574881⟩, ⟨1,5,6636321⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6636306⟩, ⟨3,4,6574611⟩, ⟨3,5,6636051⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_11 : paths3_11.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 11) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_11_5 : pairedUpper 3 (caseGraph3 11) 5 paths3_11 ≤ 15 := by decide +kernel
theorem regular_3_11_6 : pairedUpper 3 (caseGraph3 11) 6 paths3_11 ≤ 20 := by decide +kernel
theorem regular_3_11_7 : pairedUpper 3 (caseGraph3 11) 7 paths3_11 ≤ 25 := by decide +kernel
def paths3_12 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6631952⟩, ⟨1,2,6440241⟩, ⟨1,3,6509601⟩, ⟨1,4,6574881⟩, ⟨1,5,6636081⟩, ⟨2,3,6509586⟩, ⟨2,4,6574866⟩, ⟨2,5,6635826⟩, ⟨3,4,6574371⟩, ⟨3,5,6636051⟩, ⟨4,5,6631956⟩]
theorem pathsSound3_12 : paths3_12.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 12) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_12_5 : pairedUpper 3 (caseGraph3 12) 5 paths3_12 ≤ 15 := by decide +kernel
theorem regular_3_12_6 : pairedUpper 3 (caseGraph3 12) 6 paths3_12 ≤ 20 := by decide +kernel
theorem regular_3_12_7 : pairedUpper 3 (caseGraph3 12) 7 paths3_12 ≤ 25 := by decide +kernel
def paths3_13 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6436161⟩, ⟨1,3,6497601⟩, ⟨1,4,6574641⟩, ⟨2,3,6493266⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6559011⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_13 : paths3_13.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 13) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_13_5 : pairedUpper 3 (caseGraph3 13) 5 paths3_13 ≤ 15 := by decide +kernel
theorem regular_3_13_6 : pairedUpper 3 (caseGraph3 13) 6 paths3_13 ≤ 20 := by decide +kernel
theorem regular_3_13_7 : pairedUpper 3 (caseGraph3 13) 7 paths3_13 ≤ 25 := by decide +kernel
def paths3_14 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6440241⟩, ⟨1,3,6509121⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6563091⟩, ⟨3,5,6628371⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_14 : paths3_14.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 14) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_14_5 : pairedUpper 3 (caseGraph3 14) 5 paths3_14 ≤ 15 := by decide +kernel
theorem regular_3_14_6 : pairedUpper 3 (caseGraph3 14) 6 paths3_14 ≤ 20 := by decide +kernel
theorem regular_3_14_7 : pairedUpper 3 (caseGraph3 14) 7 paths3_14 ≤ 25 := by decide +kernel
def paths3_15 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6509121⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6563091⟩, ⟨3,5,6628371⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_15 : paths3_15.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 15) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_15_5 : pairedUpper 3 (caseGraph3 15) 5 paths3_15 ≤ 15 := by decide +kernel
theorem regular_3_15_6 : pairedUpper 3 (caseGraph3 15) 6 paths3_15 ≤ 20 := by decide +kernel
theorem regular_3_15_7 : pairedUpper 3 (caseGraph3 15) 7 paths3_15 ≤ 25 := by decide +kernel
def paths3_16 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6497601⟩, ⟨1,4,6574641⟩, ⟨1,5,6628161⟩, ⟨2,3,6504786⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,4,6559011⟩, ⟨4,5,6628116⟩]
theorem pathsSound3_16 : paths3_16.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 16) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_16_5 : pairedUpper 3 (caseGraph3 16) 5 paths3_16 ≤ 15 := by decide +kernel
theorem regular_3_16_6 : pairedUpper 3 (caseGraph3 16) 6 paths3_16 ≤ 20 := by decide +kernel
theorem regular_3_16_7 : pairedUpper 3 (caseGraph3 16) 7 paths3_16 ≤ 25 := by decide +kernel
def paths3_17 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6504976⟩, ⟨0,4,6566416⟩, ⟨0,5,6636048⟩, ⟨1,2,6435921⟩, ⟨1,3,6497361⟩, ⟨1,5,6636321⟩, ⟨2,3,6505746⟩, ⟨2,4,6574386⟩, ⟨2,5,6636306⟩, ⟨3,4,6574371⟩, ⟨3,5,6636051⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_17 : paths3_17.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 17) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_17_5 : pairedUpper 3 (caseGraph3 17) 5 paths3_17 ≤ 15 := by decide +kernel
theorem regular_3_17_6 : pairedUpper 3 (caseGraph3 17) 6 paths3_17 ≤ 20 := by decide +kernel
theorem regular_3_17_7 : pairedUpper 3 (caseGraph3 17) 7 paths3_17 ≤ 25 := by decide +kernel
def paths3_18 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6497296⟩, ⟨0,4,6562576⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6508866⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩, ⟨3,5,6624291⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_18 : paths3_18.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 18) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_18_5 : pairedUpper 3 (caseGraph3 18) 5 paths3_18 ≤ 15 := by decide +kernel
theorem regular_3_18_6 : pairedUpper 3 (caseGraph3 18) 6 paths3_18 ≤ 20 := by decide +kernel
theorem regular_3_18_7 : pairedUpper 3 (caseGraph3 18) 7 paths3_18 ≤ 25 := by decide +kernel
def paths3_19 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6505744⟩, ⟨0,4,6562576⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨1,3,6497361⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_19 : paths3_19.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 19) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_19_5 : pairedUpper 3 (caseGraph3 19) 5 paths3_19 ≤ 15 := by decide +kernel
theorem regular_3_19_6 : pairedUpper 3 (caseGraph3 19) 6 paths3_19 ≤ 20 := by decide +kernel
theorem regular_3_19_7 : pairedUpper 3 (caseGraph3 19) 7 paths3_19 ≤ 25 := by decide +kernel
def paths3_20 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497552⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6505041⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨3,4,6563091⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_20 : paths3_20.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 20) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_20_5 : pairedUpper 3 (caseGraph3 20) 5 paths3_20 ≤ 15 := by decide +kernel
theorem regular_3_20_6 : pairedUpper 3 (caseGraph3 20) 6 paths3_20 ≤ 20 := by decide +kernel
theorem regular_3_20_7 : pairedUpper 3 (caseGraph3 20) 7 paths3_20 ≤ 25 := by decide +kernel
def paths3_21 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6497552⟩, ⟨0,4,6562576⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,3,6505041⟩, ⟨1,4,6574641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨3,4,6563091⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_21 : paths3_21.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 21) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_21_5 : pairedUpper 3 (caseGraph3 21) 5 paths3_21 ≤ 15 := by decide +kernel
theorem regular_3_21_6 : pairedUpper 3 (caseGraph3 21) 6 paths3_21 ≤ 20 := by decide +kernel
theorem regular_3_21_7 : pairedUpper 3 (caseGraph3 21) 7 paths3_21 ≤ 25 := by decide +kernel
def paths3_22 : List (ContactPath 3) := [⟨0,2,6439696⟩, ⟨0,3,6505744⟩, ⟨0,4,6562576⟩, ⟨0,5,6636304⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨2,5,6624066⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_22 : paths3_22.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 22) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_22_5 : pairedUpper 3 (caseGraph3 22) 5 paths3_22 ≤ 15 := by decide +kernel
theorem regular_3_22_6 : pairedUpper 3 (caseGraph3 22) 6 paths3_22 ≤ 20 := by decide +kernel
theorem regular_3_22_7 : pairedUpper 3 (caseGraph3 22) 7 paths3_22 ≤ 25 := by decide +kernel
def paths3_23 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,4,6562576⟩, ⟨1,2,6440241⟩, ⟨1,3,6497361⟩, ⟨1,4,6562641⟩, ⟨1,5,6636081⟩, ⟨2,3,6493506⟩, ⟨2,4,6574386⟩, ⟨4,5,6624036⟩]
theorem pathsSound3_23 : paths3_23.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 23) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_23_5 : pairedUpper 3 (caseGraph3 23) 5 paths3_23 ≤ 15 := by decide +kernel
theorem regular_3_23_6 : pairedUpper 3 (caseGraph3 23) 6 paths3_23 ≤ 20 := by decide +kernel
theorem regular_3_23_7 : pairedUpper 3 (caseGraph3 23) 7 paths3_23 ≤ 25 := by decide +kernel
def paths3_24 : List (ContactPath 3) := [⟨0,3,6505744⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_24 : paths3_24.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 24) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_24_5 : pairedUpper 3 (caseGraph3 24) 5 paths3_24 ≤ 15 := by decide +kernel
theorem regular_3_24_6 : pairedUpper 3 (caseGraph3 24) 6 paths3_24 ≤ 20 := by decide +kernel
theorem regular_3_24_7 : pairedUpper 3 (caseGraph3 24) 7 paths3_24 ≤ 25 := by decide +kernel
def paths3_25 : List (ContactPath 3) := [⟨0,3,6497552⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,4,6574641⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_25 : paths3_25.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 25) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_25_5 : pairedUpper 3 (caseGraph3 25) 5 paths3_25 ≤ 15 := by decide +kernel
theorem regular_3_25_6 : pairedUpper 3 (caseGraph3 25) 6 paths3_25 ≤ 20 := by decide +kernel
theorem regular_3_25_7 : pairedUpper 3 (caseGraph3 25) 7 paths3_25 ≤ 25 := by decide +kernel
def paths3_26 : List (ContactPath 3) := [⟨0,2,6443792⟩, ⟨0,3,6497552⟩, ⟨0,4,6574864⟩, ⟨0,5,6628112⟩, ⟨1,2,6444081⟩, ⟨1,4,6574641⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_26 : paths3_26.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 26) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_26_5 : pairedUpper 3 (caseGraph3 26) 5 paths3_26 ≤ 15 := by decide +kernel
theorem regular_3_26_6 : pairedUpper 3 (caseGraph3 26) 6 paths3_26 ≤ 20 := by decide +kernel
theorem regular_3_26_7 : pairedUpper 3 (caseGraph3 26) 7 paths3_26 ≤ 25 := by decide +kernel
def paths3_27 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,3,6505744⟩, ⟨0,4,6574864⟩, ⟨0,5,6636304⟩, ⟨1,2,6435921⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_27 : paths3_27.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 27) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_27_5 : pairedUpper 3 (caseGraph3 27) 5 paths3_27 ≤ 15 := by decide +kernel
theorem regular_3_27_6 : pairedUpper 3 (caseGraph3 27) 6 paths3_27 ≤ 20 := by decide +kernel
theorem regular_3_27_7 : pairedUpper 3 (caseGraph3 27) 7 paths3_27 ≤ 25 := by decide +kernel
def paths3_28 : List (ContactPath 3) := [⟨0,2,6435856⟩, ⟨0,3,6509584⟩, ⟨0,4,6574864⟩, ⟨0,5,6636304⟩, ⟨1,2,6436161⟩, ⟨2,4,6574386⟩, ⟨2,5,6635826⟩]
theorem pathsSound3_28 : paths3_28.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 28) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_28_5 : pairedUpper 3 (caseGraph3 28) 5 paths3_28 ≤ 15 := by decide +kernel
theorem regular_3_28_6 : pairedUpper 3 (caseGraph3 28) 6 paths3_28 ≤ 20 := by decide +kernel
theorem regular_3_28_7 : pairedUpper 3 (caseGraph3 28) 7 paths3_28 ≤ 25 := by decide +kernel
def paths3_29 : List (ContactPath 3) := [⟨0,2,6436112⟩, ⟨0,4,6574864⟩, ⟨2,4,6574386⟩]
theorem pathsSound3_29 : paths3_29.all (fun p => cycleWitness (oneOutsideGraph (caseGraph3 29) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_3_29_7 : pairedUpper 3 (caseGraph3 29) 7 paths3_29 ≤ 25 := by decide +kernel
def caseGraph4 (i : Nat) : C6Skeleton.Graph := supportBank4[i]!
def paths4_0 : List (ContactPath 4) := [⟨0,2,8546064⟩, ⟨0,3,8602896⟩, ⟨0,5,8733456⟩, ⟨0,6,8790800⟩, ⟨0,7,8864528⟩, ⟨1,2,8533073⟩, ⟨1,3,8595057⟩, ⟨1,6,8811569⟩, ⟨1,7,8872497⟩, ⟨2,3,8591202⟩, ⟨2,4,8671538⟩, ⟨2,5,8722274⟩, ⟨2,6,8810802⟩, ⟨3,4,8680995⟩, ⟨3,5,8734483⟩, ⟨3,7,8865043⟩, ⟨4,6,8810804⟩, ⟨4,7,8872500⟩, ⟨5,6,8790805⟩, ⟨5,7,8864533⟩, ⟨6,7,8852262⟩]
theorem pathsSound4_0 : paths4_0.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 0) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_0_6 : pairedUpper 4 (caseGraph4 0) 6 paths4_0 ≤ 20 := by decide +kernel
theorem regular_4_0_7 : pairedUpper 4 (caseGraph4 0) 7 paths4_0 ≤ 25 := by decide +kernel
theorem regular_4_0_8 : pairedUpper 4 (caseGraph4 0) 8 paths4_0 ≤ 30 := by decide +kernel
theorem regular_4_0_9 : pairedUpper 4 (caseGraph4 0) 9 paths4_0 ≤ 35 := by decide +kernel
theorem regular_4_0_10 : pairedUpper 4 (caseGraph4 0) 10 paths4_0 ≤ 40 := by decide +kernel
theorem regular_4_0_11 : pairedUpper 4 (caseGraph4 0) 11 paths4_0 ≤ 45 := by decide +kernel
theorem regular_4_0_12 : pairedUpper 4 (caseGraph4 0) 12 paths4_0 ≤ 50 := by decide +kernel
theorem regular_4_0_13 : pairedUpper 4 (caseGraph4 0) 13 paths4_0 ≤ 55 := by decide +kernel
theorem regular_4_0_14 : pairedUpper 4 (caseGraph4 0) 14 paths4_0 ≤ 60 := by decide +kernel
theorem regular_4_0_15 : pairedUpper 4 (caseGraph4 0) 15 paths4_0 ≤ 65 := by decide +kernel
theorem regular_4_0_16 : pairedUpper 4 (caseGraph4 0) 16 paths4_0 ≤ 70 := by decide +kernel
theorem regular_4_0_17 : pairedUpper 4 (caseGraph4 0) 17 paths4_0 ≤ 75 := by decide +kernel
theorem regular_4_0_18 : pairedUpper 4 (caseGraph4 0) 18 paths4_0 ≤ 80 := by decide +kernel
theorem regular_4_0_19 : pairedUpper 4 (caseGraph4 0) 19 paths4_0 ≤ 85 := by decide +kernel
def paths4_1 : List (ContactPath 4) := [⟨0,2,8546064⟩, ⟨0,3,8602896⟩, ⟨0,5,8733456⟩, ⟨0,6,8790800⟩, ⟨0,7,8864528⟩, ⟨1,2,8532993⟩, ⟨1,3,8595057⟩, ⟨1,6,8811521⟩, ⟨1,7,8872497⟩, ⟨2,3,8591202⟩, ⟨2,4,8651058⟩, ⟨2,5,8722274⟩, ⟨2,6,8810802⟩, ⟨3,4,8680995⟩, ⟨3,5,8732691⟩, ⟨3,7,8863763⟩, ⟨4,6,8810756⟩, ⟨4,7,8872500⟩, ⟨5,6,8790805⟩, ⟨5,7,8863765⟩, ⟨6,7,8852262⟩]
theorem pathsSound4_1 : paths4_1.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 1) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_1_6 : pairedUpper 4 (caseGraph4 1) 6 paths4_1 ≤ 20 := by decide +kernel
theorem regular_4_1_7 : pairedUpper 4 (caseGraph4 1) 7 paths4_1 ≤ 25 := by decide +kernel
theorem regular_4_1_8 : pairedUpper 4 (caseGraph4 1) 8 paths4_1 ≤ 30 := by decide +kernel
theorem regular_4_1_9 : pairedUpper 4 (caseGraph4 1) 9 paths4_1 ≤ 35 := by decide +kernel
theorem regular_4_1_10 : pairedUpper 4 (caseGraph4 1) 10 paths4_1 ≤ 40 := by decide +kernel
theorem regular_4_1_11 : pairedUpper 4 (caseGraph4 1) 11 paths4_1 ≤ 45 := by decide +kernel
theorem regular_4_1_12 : pairedUpper 4 (caseGraph4 1) 12 paths4_1 ≤ 50 := by decide +kernel
theorem regular_4_1_13 : pairedUpper 4 (caseGraph4 1) 13 paths4_1 ≤ 55 := by decide +kernel
theorem regular_4_1_14 : pairedUpper 4 (caseGraph4 1) 14 paths4_1 ≤ 60 := by decide +kernel
theorem regular_4_1_15 : pairedUpper 4 (caseGraph4 1) 15 paths4_1 ≤ 65 := by decide +kernel
theorem regular_4_1_16 : pairedUpper 4 (caseGraph4 1) 16 paths4_1 ≤ 70 := by decide +kernel
theorem regular_4_1_17 : pairedUpper 4 (caseGraph4 1) 17 paths4_1 ≤ 75 := by decide +kernel
theorem regular_4_1_18 : pairedUpper 4 (caseGraph4 1) 18 paths4_1 ≤ 80 := by decide +kernel
theorem regular_4_1_19 : pairedUpper 4 (caseGraph4 1) 19 paths4_1 ≤ 85 := by decide +kernel
def paths4_2 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8536848⟩, ⟨0,3,8594704⟩, ⟨0,4,8659728⟩, ⟨0,5,8725264⟩, ⟨0,7,8872720⟩, ⟨1,2,8541233⟩, ⟨1,3,8611585⟩, ⟨1,4,8671793⟩, ⟨1,5,8742657⟩, ⟨1,6,8802865⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,5,8721218⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,4,8660243⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8802612⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_2 : paths4_2.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 2) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_2_6 : pairedUpper 4 (caseGraph4 2) 6 paths4_2 ≤ 20 := by decide +kernel
theorem regular_4_2_7 : pairedUpper 4 (caseGraph4 2) 7 paths4_2 ≤ 25 := by decide +kernel
theorem regular_4_2_8 : pairedUpper 4 (caseGraph4 2) 8 paths4_2 ≤ 30 := by decide +kernel
theorem regular_4_2_9 : pairedUpper 4 (caseGraph4 2) 9 paths4_2 ≤ 35 := by decide +kernel
theorem regular_4_2_10 : pairedUpper 4 (caseGraph4 2) 10 paths4_2 ≤ 40 := by decide +kernel
theorem regular_4_2_11 : pairedUpper 4 (caseGraph4 2) 11 paths4_2 ≤ 45 := by decide +kernel
theorem regular_4_2_12 : pairedUpper 4 (caseGraph4 2) 12 paths4_2 ≤ 50 := by decide +kernel
theorem regular_4_2_13 : pairedUpper 4 (caseGraph4 2) 13 paths4_2 ≤ 55 := by decide +kernel
theorem regular_4_2_14 : pairedUpper 4 (caseGraph4 2) 14 paths4_2 ≤ 60 := by decide +kernel
theorem regular_4_2_15 : pairedUpper 4 (caseGraph4 2) 15 paths4_2 ≤ 65 := by decide +kernel
theorem regular_4_2_16 : pairedUpper 4 (caseGraph4 2) 16 paths4_2 ≤ 70 := by decide +kernel
theorem regular_4_2_17 : pairedUpper 4 (caseGraph4 2) 17 paths4_2 ≤ 75 := by decide +kernel
theorem regular_4_2_18 : pairedUpper 4 (caseGraph4 2) 18 paths4_2 ≤ 80 := by decide +kernel
theorem regular_4_2_19 : pairedUpper 4 (caseGraph4 2) 19 paths4_2 ≤ 85 := by decide +kernel
def paths4_3 : List (ContactPath 4) := [⟨0,1,8475424⟩, ⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8614993⟩, ⟨1,4,8680273⟩, ⟨1,5,8729089⟩, ⟨1,6,8811345⟩, ⟨1,7,8860161⟩, ⟨2,3,8605954⟩, ⟨2,4,8671490⟩, ⟨2,5,8728834⟩, ⟨2,6,8802562⟩, ⟨2,7,8859906⟩, ⟨3,4,8679763⟩, ⟨3,5,8734483⟩, ⟨3,6,8810835⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_3 : paths4_3.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 3) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_3_5 : pairedUpper 4 (caseGraph4 3) 5 paths4_3 ≤ 15 := by decide +kernel
theorem regular_4_3_6 : pairedUpper 4 (caseGraph4 3) 6 paths4_3 ≤ 20 := by decide +kernel
theorem regular_4_3_7 : pairedUpper 4 (caseGraph4 3) 7 paths4_3 ≤ 25 := by decide +kernel
theorem regular_4_3_8 : pairedUpper 4 (caseGraph4 3) 8 paths4_3 ≤ 30 := by decide +kernel
theorem regular_4_3_9 : pairedUpper 4 (caseGraph4 3) 9 paths4_3 ≤ 35 := by decide +kernel
theorem regular_4_3_10 : pairedUpper 4 (caseGraph4 3) 10 paths4_3 ≤ 40 := by decide +kernel
theorem regular_4_3_11 : pairedUpper 4 (caseGraph4 3) 11 paths4_3 ≤ 45 := by decide +kernel
theorem regular_4_3_12 : pairedUpper 4 (caseGraph4 3) 12 paths4_3 ≤ 50 := by decide +kernel
theorem regular_4_3_13 : pairedUpper 4 (caseGraph4 3) 13 paths4_3 ≤ 55 := by decide +kernel
theorem regular_4_3_14 : pairedUpper 4 (caseGraph4 3) 14 paths4_3 ≤ 60 := by decide +kernel
theorem regular_4_3_15 : pairedUpper 4 (caseGraph4 3) 15 paths4_3 ≤ 65 := by decide +kernel
theorem regular_4_3_16 : pairedUpper 4 (caseGraph4 3) 16 paths4_3 ≤ 70 := by decide +kernel
theorem regular_4_3_17 : pairedUpper 4 (caseGraph4 3) 17 paths4_3 ≤ 75 := by decide +kernel
theorem regular_4_3_18 : pairedUpper 4 (caseGraph4 3) 18 paths4_3 ≤ 80 := by decide +kernel
theorem regular_4_3_19 : pairedUpper 4 (caseGraph4 3) 19 paths4_3 ≤ 85 := by decide +kernel
def paths4_4 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8536848⟩, ⟨0,3,8602896⟩, ⟨0,4,8659728⟩, ⟨0,5,8733456⟩, ⟨0,7,8872720⟩, ⟨1,2,8533073⟩, ⟨1,3,8611585⟩, ⟨1,4,8672817⟩, ⟨1,5,8742657⟩, ⟨1,6,8803377⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,5,8721218⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8802612⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_4 : paths4_4.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 4) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_4_6 : pairedUpper 4 (caseGraph4 4) 6 paths4_4 ≤ 20 := by decide +kernel
theorem regular_4_4_7 : pairedUpper 4 (caseGraph4 4) 7 paths4_4 ≤ 25 := by decide +kernel
theorem regular_4_4_8 : pairedUpper 4 (caseGraph4 4) 8 paths4_4 ≤ 30 := by decide +kernel
theorem regular_4_4_9 : pairedUpper 4 (caseGraph4 4) 9 paths4_4 ≤ 35 := by decide +kernel
theorem regular_4_4_10 : pairedUpper 4 (caseGraph4 4) 10 paths4_4 ≤ 40 := by decide +kernel
theorem regular_4_4_11 : pairedUpper 4 (caseGraph4 4) 11 paths4_4 ≤ 45 := by decide +kernel
theorem regular_4_4_12 : pairedUpper 4 (caseGraph4 4) 12 paths4_4 ≤ 50 := by decide +kernel
theorem regular_4_4_13 : pairedUpper 4 (caseGraph4 4) 13 paths4_4 ≤ 55 := by decide +kernel
theorem regular_4_4_14 : pairedUpper 4 (caseGraph4 4) 14 paths4_4 ≤ 60 := by decide +kernel
theorem regular_4_4_15 : pairedUpper 4 (caseGraph4 4) 15 paths4_4 ≤ 65 := by decide +kernel
theorem regular_4_4_16 : pairedUpper 4 (caseGraph4 4) 16 paths4_4 ≤ 70 := by decide +kernel
theorem regular_4_4_17 : pairedUpper 4 (caseGraph4 4) 17 paths4_4 ≤ 75 := by decide +kernel
theorem regular_4_4_18 : pairedUpper 4 (caseGraph4 4) 18 paths4_4 ≤ 80 := by decide +kernel
theorem regular_4_4_19 : pairedUpper 4 (caseGraph4 4) 19 paths4_4 ≤ 85 := by decide +kernel
def paths4_5 : List (ContactPath 4) := [⟨0,1,8475424⟩, ⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8615505⟩, ⟨1,4,8672113⟩, ⟨1,5,8729089⟩, ⟨1,6,8811345⟩, ⟨1,7,8860161⟩, ⟨2,3,8605954⟩, ⟨2,4,8671490⟩, ⟨2,5,8728834⟩, ⟨2,6,8802562⟩, ⟨2,7,8859906⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_5 : paths4_5.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 5) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_5_5 : pairedUpper 4 (caseGraph4 5) 5 paths4_5 ≤ 15 := by decide +kernel
theorem regular_4_5_6 : pairedUpper 4 (caseGraph4 5) 6 paths4_5 ≤ 20 := by decide +kernel
theorem regular_4_5_7 : pairedUpper 4 (caseGraph4 5) 7 paths4_5 ≤ 25 := by decide +kernel
theorem regular_4_5_8 : pairedUpper 4 (caseGraph4 5) 8 paths4_5 ≤ 30 := by decide +kernel
theorem regular_4_5_9 : pairedUpper 4 (caseGraph4 5) 9 paths4_5 ≤ 35 := by decide +kernel
theorem regular_4_5_10 : pairedUpper 4 (caseGraph4 5) 10 paths4_5 ≤ 40 := by decide +kernel
theorem regular_4_5_11 : pairedUpper 4 (caseGraph4 5) 11 paths4_5 ≤ 45 := by decide +kernel
theorem regular_4_5_12 : pairedUpper 4 (caseGraph4 5) 12 paths4_5 ≤ 50 := by decide +kernel
theorem regular_4_5_13 : pairedUpper 4 (caseGraph4 5) 13 paths4_5 ≤ 55 := by decide +kernel
theorem regular_4_5_14 : pairedUpper 4 (caseGraph4 5) 14 paths4_5 ≤ 60 := by decide +kernel
theorem regular_4_5_15 : pairedUpper 4 (caseGraph4 5) 15 paths4_5 ≤ 65 := by decide +kernel
theorem regular_4_5_16 : pairedUpper 4 (caseGraph4 5) 16 paths4_5 ≤ 70 := by decide +kernel
theorem regular_4_5_17 : pairedUpper 4 (caseGraph4 5) 17 paths4_5 ≤ 75 := by decide +kernel
theorem regular_4_5_18 : pairedUpper 4 (caseGraph4 5) 18 paths4_5 ≤ 80 := by decide +kernel
theorem regular_4_5_19 : pairedUpper 4 (caseGraph4 5) 19 paths4_5 ≤ 85 := by decide +kernel
def paths4_6 : List (ContactPath 4) := [⟨0,1,8468080⟩, ⟨0,2,8537360⟩, ⟨0,3,8611088⟩, ⟨0,4,8659728⟩, ⟨0,5,8741648⟩, ⟨0,7,8872720⟩, ⟨1,2,8533585⟩, ⟨1,3,8611585⟩, ⟨1,4,8672817⟩, ⟨1,5,8742657⟩, ⟨2,3,8590658⟩, ⟨2,4,8671538⟩, ⟨2,6,8802610⟩, ⟨2,7,8847666⟩, ⟨3,6,8810515⟩, ⟨3,7,8873235⟩, ⟨4,5,8721188⟩, ⟨4,6,8794452⟩, ⟨4,7,8872740⟩, ⟨5,6,8810517⟩, ⟨5,7,8872725⟩, ⟨6,7,8847670⟩]
theorem pathsSound4_6 : paths4_6.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 6) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_6_6 : pairedUpper 4 (caseGraph4 6) 6 paths4_6 ≤ 20 := by decide +kernel
theorem regular_4_6_7 : pairedUpper 4 (caseGraph4 6) 7 paths4_6 ≤ 25 := by decide +kernel
theorem regular_4_6_8 : pairedUpper 4 (caseGraph4 6) 8 paths4_6 ≤ 30 := by decide +kernel
theorem regular_4_6_9 : pairedUpper 4 (caseGraph4 6) 9 paths4_6 ≤ 35 := by decide +kernel
theorem regular_4_6_10 : pairedUpper 4 (caseGraph4 6) 10 paths4_6 ≤ 40 := by decide +kernel
theorem regular_4_6_11 : pairedUpper 4 (caseGraph4 6) 11 paths4_6 ≤ 45 := by decide +kernel
theorem regular_4_6_12 : pairedUpper 4 (caseGraph4 6) 12 paths4_6 ≤ 50 := by decide +kernel
theorem regular_4_6_13 : pairedUpper 4 (caseGraph4 6) 13 paths4_6 ≤ 55 := by decide +kernel
theorem regular_4_6_14 : pairedUpper 4 (caseGraph4 6) 14 paths4_6 ≤ 60 := by decide +kernel
theorem regular_4_6_15 : pairedUpper 4 (caseGraph4 6) 15 paths4_6 ≤ 65 := by decide +kernel
theorem regular_4_6_16 : pairedUpper 4 (caseGraph4 6) 16 paths4_6 ≤ 70 := by decide +kernel
theorem regular_4_6_17 : pairedUpper 4 (caseGraph4 6) 17 paths4_6 ≤ 75 := by decide +kernel
theorem regular_4_6_18 : pairedUpper 4 (caseGraph4 6) 18 paths4_6 ≤ 80 := by decide +kernel
theorem regular_4_6_19 : pairedUpper 4 (caseGraph4 6) 19 paths4_6 ≤ 85 := by decide +kernel
def paths4_7 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8615505⟩, ⟨1,4,8672113⟩, ⟨1,5,8742705⟩, ⟨1,6,8811345⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_7 : paths4_7.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 7) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_7_5 : pairedUpper 4 (caseGraph4 7) 5 paths4_7 ≤ 15 := by decide +kernel
theorem regular_4_7_6 : pairedUpper 4 (caseGraph4 7) 6 paths4_7 ≤ 20 := by decide +kernel
theorem regular_4_7_7 : pairedUpper 4 (caseGraph4 7) 7 paths4_7 ≤ 25 := by decide +kernel
theorem regular_4_7_8 : pairedUpper 4 (caseGraph4 7) 8 paths4_7 ≤ 30 := by decide +kernel
theorem regular_4_7_9 : pairedUpper 4 (caseGraph4 7) 9 paths4_7 ≤ 35 := by decide +kernel
theorem regular_4_7_10 : pairedUpper 4 (caseGraph4 7) 10 paths4_7 ≤ 40 := by decide +kernel
theorem regular_4_7_11 : pairedUpper 4 (caseGraph4 7) 11 paths4_7 ≤ 45 := by decide +kernel
theorem regular_4_7_12 : pairedUpper 4 (caseGraph4 7) 12 paths4_7 ≤ 50 := by decide +kernel
theorem regular_4_7_13 : pairedUpper 4 (caseGraph4 7) 13 paths4_7 ≤ 55 := by decide +kernel
theorem regular_4_7_14 : pairedUpper 4 (caseGraph4 7) 14 paths4_7 ≤ 60 := by decide +kernel
theorem regular_4_7_15 : pairedUpper 4 (caseGraph4 7) 15 paths4_7 ≤ 65 := by decide +kernel
theorem regular_4_7_16 : pairedUpper 4 (caseGraph4 7) 16 paths4_7 ≤ 70 := by decide +kernel
theorem regular_4_7_17 : pairedUpper 4 (caseGraph4 7) 17 paths4_7 ≤ 75 := by decide +kernel
theorem regular_4_7_18 : pairedUpper 4 (caseGraph4 7) 18 paths4_7 ≤ 80 := by decide +kernel
theorem regular_4_7_19 : pairedUpper 4 (caseGraph4 7) 19 paths4_7 ≤ 85 := by decide +kernel
def paths4_8 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8872720⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8742705⟩, ⟨1,6,8811345⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8671603⟩, ⟨3,5,8742675⟩, ⟨3,6,8810835⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8852790⟩]
theorem pathsSound4_8 : paths4_8.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 8) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_8_5 : pairedUpper 4 (caseGraph4 8) 5 paths4_8 ≤ 15 := by decide +kernel
theorem regular_4_8_6 : pairedUpper 4 (caseGraph4 8) 6 paths4_8 ≤ 20 := by decide +kernel
theorem regular_4_8_7 : pairedUpper 4 (caseGraph4 8) 7 paths4_8 ≤ 25 := by decide +kernel
theorem regular_4_8_8 : pairedUpper 4 (caseGraph4 8) 8 paths4_8 ≤ 30 := by decide +kernel
theorem regular_4_8_9 : pairedUpper 4 (caseGraph4 8) 9 paths4_8 ≤ 35 := by decide +kernel
theorem regular_4_8_10 : pairedUpper 4 (caseGraph4 8) 10 paths4_8 ≤ 40 := by decide +kernel
theorem regular_4_8_11 : pairedUpper 4 (caseGraph4 8) 11 paths4_8 ≤ 45 := by decide +kernel
theorem regular_4_8_12 : pairedUpper 4 (caseGraph4 8) 12 paths4_8 ≤ 50 := by decide +kernel
theorem regular_4_8_13 : pairedUpper 4 (caseGraph4 8) 13 paths4_8 ≤ 55 := by decide +kernel
theorem regular_4_8_14 : pairedUpper 4 (caseGraph4 8) 14 paths4_8 ≤ 60 := by decide +kernel
theorem regular_4_8_15 : pairedUpper 4 (caseGraph4 8) 15 paths4_8 ≤ 65 := by decide +kernel
theorem regular_4_8_16 : pairedUpper 4 (caseGraph4 8) 16 paths4_8 ≤ 70 := by decide +kernel
theorem regular_4_8_17 : pairedUpper 4 (caseGraph4 8) 17 paths4_8 ≤ 75 := by decide +kernel
theorem regular_4_8_18 : pairedUpper 4 (caseGraph4 8) 18 paths4_8 ≤ 80 := by decide +kernel
theorem regular_4_8_19 : pairedUpper 4 (caseGraph4 8) 19 paths4_8 ≤ 85 := by decide +kernel
def paths4_9 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8746545⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,5,8742675⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8868150⟩]
theorem pathsSound4_9 : paths4_9.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 9) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_9_5 : pairedUpper 4 (caseGraph4 9) 5 paths4_9 ≤ 15 := by decide +kernel
theorem regular_4_9_6 : pairedUpper 4 (caseGraph4 9) 6 paths4_9 ≤ 20 := by decide +kernel
theorem regular_4_9_7 : pairedUpper 4 (caseGraph4 9) 7 paths4_9 ≤ 25 := by decide +kernel
theorem regular_4_9_8 : pairedUpper 4 (caseGraph4 9) 8 paths4_9 ≤ 30 := by decide +kernel
theorem regular_4_9_9 : pairedUpper 4 (caseGraph4 9) 9 paths4_9 ≤ 35 := by decide +kernel
theorem regular_4_9_10 : pairedUpper 4 (caseGraph4 9) 10 paths4_9 ≤ 40 := by decide +kernel
theorem regular_4_9_11 : pairedUpper 4 (caseGraph4 9) 11 paths4_9 ≤ 45 := by decide +kernel
theorem regular_4_9_12 : pairedUpper 4 (caseGraph4 9) 12 paths4_9 ≤ 50 := by decide +kernel
theorem regular_4_9_13 : pairedUpper 4 (caseGraph4 9) 13 paths4_9 ≤ 55 := by decide +kernel
theorem regular_4_9_14 : pairedUpper 4 (caseGraph4 9) 14 paths4_9 ≤ 60 := by decide +kernel
theorem regular_4_9_15 : pairedUpper 4 (caseGraph4 9) 15 paths4_9 ≤ 65 := by decide +kernel
theorem regular_4_9_16 : pairedUpper 4 (caseGraph4 9) 16 paths4_9 ≤ 70 := by decide +kernel
theorem regular_4_9_17 : pairedUpper 4 (caseGraph4 9) 17 paths4_9 ≤ 75 := by decide +kernel
theorem regular_4_9_18 : pairedUpper 4 (caseGraph4 9) 18 paths4_9 ≤ 80 := by decide +kernel
theorem regular_4_9_19 : pairedUpper 4 (caseGraph4 9) 19 paths4_9 ≤ 85 := by decide +kernel
def paths4_10 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8611088⟩, ⟨0,4,8672016⟩, ⟨0,5,8741648⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533585⟩, ⟨1,3,8615505⟩, ⟨1,4,8672817⟩, ⟨1,5,8746545⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8741170⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8672787⟩, ⟨3,5,8746515⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8794452⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨5,7,8872725⟩, ⟨6,7,8868630⟩]
theorem pathsSound4_10 : paths4_10.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 10) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_10_5 : pairedUpper 4 (caseGraph4 10) 5 paths4_10 ≤ 15 := by decide +kernel
theorem regular_4_10_6 : pairedUpper 4 (caseGraph4 10) 6 paths4_10 ≤ 20 := by decide +kernel
theorem regular_4_10_7 : pairedUpper 4 (caseGraph4 10) 7 paths4_10 ≤ 25 := by decide +kernel
theorem regular_4_10_8 : pairedUpper 4 (caseGraph4 10) 8 paths4_10 ≤ 30 := by decide +kernel
theorem regular_4_10_9 : pairedUpper 4 (caseGraph4 10) 9 paths4_10 ≤ 35 := by decide +kernel
theorem regular_4_10_10 : pairedUpper 4 (caseGraph4 10) 10 paths4_10 ≤ 40 := by decide +kernel
theorem regular_4_10_11 : pairedUpper 4 (caseGraph4 10) 11 paths4_10 ≤ 45 := by decide +kernel
theorem regular_4_10_12 : pairedUpper 4 (caseGraph4 10) 12 paths4_10 ≤ 50 := by decide +kernel
theorem regular_4_10_13 : pairedUpper 4 (caseGraph4 10) 13 paths4_10 ≤ 55 := by decide +kernel
theorem regular_4_10_14 : pairedUpper 4 (caseGraph4 10) 14 paths4_10 ≤ 60 := by decide +kernel
theorem regular_4_10_15 : pairedUpper 4 (caseGraph4 10) 15 paths4_10 ≤ 65 := by decide +kernel
theorem regular_4_10_16 : pairedUpper 4 (caseGraph4 10) 16 paths4_10 ≤ 70 := by decide +kernel
theorem regular_4_10_17 : pairedUpper 4 (caseGraph4 10) 17 paths4_10 ≤ 75 := by decide +kernel
theorem regular_4_10_18 : pairedUpper 4 (caseGraph4 10) 18 paths4_10 ≤ 80 := by decide +kernel
theorem regular_4_10_19 : pairedUpper 4 (caseGraph4 10) 19 paths4_10 ≤ 85 := by decide +kernel
def paths4_11 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,4,8672016⟩, ⟨0,5,8730384⟩, ⟨0,6,8803088⟩, ⟨0,7,8860944⟩, ⟨1,3,8614993⟩, ⟨1,4,8680273⟩, ⟨1,5,8734513⟩, ⟨1,6,8811345⟩, ⟨1,7,8865073⟩, ⟨2,4,8671538⟩, ⟨2,5,8722226⟩, ⟨2,6,8802610⟩, ⟨2,7,8852786⟩, ⟨3,4,8679763⟩, ⟨3,5,8734483⟩, ⟨3,6,8810835⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_11 : paths4_11.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 11) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_11_5 : pairedUpper 4 (caseGraph4 11) 5 paths4_11 ≤ 15 := by decide +kernel
theorem regular_4_11_6 : pairedUpper 4 (caseGraph4 11) 6 paths4_11 ≤ 20 := by decide +kernel
theorem regular_4_11_7 : pairedUpper 4 (caseGraph4 11) 7 paths4_11 ≤ 25 := by decide +kernel
theorem regular_4_11_8 : pairedUpper 4 (caseGraph4 11) 8 paths4_11 ≤ 30 := by decide +kernel
theorem regular_4_11_9 : pairedUpper 4 (caseGraph4 11) 9 paths4_11 ≤ 35 := by decide +kernel
theorem regular_4_11_10 : pairedUpper 4 (caseGraph4 11) 10 paths4_11 ≤ 40 := by decide +kernel
theorem regular_4_11_11 : pairedUpper 4 (caseGraph4 11) 11 paths4_11 ≤ 45 := by decide +kernel
theorem regular_4_11_12 : pairedUpper 4 (caseGraph4 11) 12 paths4_11 ≤ 50 := by decide +kernel
theorem regular_4_11_13 : pairedUpper 4 (caseGraph4 11) 13 paths4_11 ≤ 55 := by decide +kernel
theorem regular_4_11_14 : pairedUpper 4 (caseGraph4 11) 14 paths4_11 ≤ 60 := by decide +kernel
theorem regular_4_11_15 : pairedUpper 4 (caseGraph4 11) 15 paths4_11 ≤ 65 := by decide +kernel
theorem regular_4_11_16 : pairedUpper 4 (caseGraph4 11) 16 paths4_11 ≤ 70 := by decide +kernel
theorem regular_4_11_17 : pairedUpper 4 (caseGraph4 11) 17 paths4_11 ≤ 75 := by decide +kernel
theorem regular_4_11_18 : pairedUpper 4 (caseGraph4 11) 18 paths4_11 ≤ 80 := by decide +kernel
theorem regular_4_11_19 : pairedUpper 4 (caseGraph4 11) 19 paths4_11 ≤ 85 := by decide +kernel
def paths4_12 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,3,8614993⟩, ⟨1,4,8680753⟩, ⟨1,5,8734513⟩, ⟨1,6,8811825⟩, ⟨1,7,8865073⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8680723⟩, ⟨3,5,8734483⟩, ⟨3,6,8811795⟩, ⟨3,7,8865043⟩, ⟨4,5,8728948⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_12 : paths4_12.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 12) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_12_5 : pairedUpper 4 (caseGraph4 12) 5 paths4_12 ≤ 15 := by decide +kernel
theorem regular_4_12_6 : pairedUpper 4 (caseGraph4 12) 6 paths4_12 ≤ 20 := by decide +kernel
theorem regular_4_12_7 : pairedUpper 4 (caseGraph4 12) 7 paths4_12 ≤ 25 := by decide +kernel
theorem regular_4_12_8 : pairedUpper 4 (caseGraph4 12) 8 paths4_12 ≤ 30 := by decide +kernel
theorem regular_4_12_9 : pairedUpper 4 (caseGraph4 12) 9 paths4_12 ≤ 35 := by decide +kernel
theorem regular_4_12_10 : pairedUpper 4 (caseGraph4 12) 10 paths4_12 ≤ 40 := by decide +kernel
theorem regular_4_12_11 : pairedUpper 4 (caseGraph4 12) 11 paths4_12 ≤ 45 := by decide +kernel
theorem regular_4_12_12 : pairedUpper 4 (caseGraph4 12) 12 paths4_12 ≤ 50 := by decide +kernel
theorem regular_4_12_13 : pairedUpper 4 (caseGraph4 12) 13 paths4_12 ≤ 55 := by decide +kernel
theorem regular_4_12_14 : pairedUpper 4 (caseGraph4 12) 14 paths4_12 ≤ 60 := by decide +kernel
theorem regular_4_12_15 : pairedUpper 4 (caseGraph4 12) 15 paths4_12 ≤ 65 := by decide +kernel
theorem regular_4_12_16 : pairedUpper 4 (caseGraph4 12) 16 paths4_12 ≤ 70 := by decide +kernel
theorem regular_4_12_17 : pairedUpper 4 (caseGraph4 12) 17 paths4_12 ≤ 75 := by decide +kernel
theorem regular_4_12_18 : pairedUpper 4 (caseGraph4 12) 18 paths4_12 ≤ 80 := by decide +kernel
theorem regular_4_12_19 : pairedUpper 4 (caseGraph4 12) 19 paths4_12 ≤ 85 := by decide +kernel
def paths4_13 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8803088⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,3,8615505⟩, ⟨1,4,8673073⟩, ⟨1,5,8742705⟩, ⟨1,6,8811825⟩, ⟨1,7,8873265⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8802610⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,5,8742675⟩, ⟨3,6,8811795⟩, ⟨3,7,8873235⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩, ⟨6,7,8859990⟩]
theorem pathsSound4_13 : paths4_13.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 13) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_13_5 : pairedUpper 4 (caseGraph4 13) 5 paths4_13 ≤ 15 := by decide +kernel
theorem regular_4_13_6 : pairedUpper 4 (caseGraph4 13) 6 paths4_13 ≤ 20 := by decide +kernel
theorem regular_4_13_7 : pairedUpper 4 (caseGraph4 13) 7 paths4_13 ≤ 25 := by decide +kernel
theorem regular_4_13_8 : pairedUpper 4 (caseGraph4 13) 8 paths4_13 ≤ 30 := by decide +kernel
theorem regular_4_13_9 : pairedUpper 4 (caseGraph4 13) 9 paths4_13 ≤ 35 := by decide +kernel
theorem regular_4_13_10 : pairedUpper 4 (caseGraph4 13) 10 paths4_13 ≤ 40 := by decide +kernel
theorem regular_4_13_11 : pairedUpper 4 (caseGraph4 13) 11 paths4_13 ≤ 45 := by decide +kernel
theorem regular_4_13_12 : pairedUpper 4 (caseGraph4 13) 12 paths4_13 ≤ 50 := by decide +kernel
theorem regular_4_13_13 : pairedUpper 4 (caseGraph4 13) 13 paths4_13 ≤ 55 := by decide +kernel
theorem regular_4_13_14 : pairedUpper 4 (caseGraph4 13) 14 paths4_13 ≤ 60 := by decide +kernel
theorem regular_4_13_15 : pairedUpper 4 (caseGraph4 13) 15 paths4_13 ≤ 65 := by decide +kernel
theorem regular_4_13_16 : pairedUpper 4 (caseGraph4 13) 16 paths4_13 ≤ 70 := by decide +kernel
theorem regular_4_13_17 : pairedUpper 4 (caseGraph4 13) 17 paths4_13 ≤ 75 := by decide +kernel
theorem regular_4_13_18 : pairedUpper 4 (caseGraph4 13) 18 paths4_13 ≤ 80 := by decide +kernel
theorem regular_4_13_19 : pairedUpper 4 (caseGraph4 13) 19 paths4_13 ≤ 85 := by decide +kernel
def paths4_14 : List (ContactPath 4) := [⟨0,2,8533264⟩, ⟨0,3,8615184⟩, ⟨0,4,8672016⟩, ⟨0,5,8745744⟩, ⟨0,6,8811280⟩, ⟨0,7,8868624⟩, ⟨1,2,8533841⟩, ⟨1,4,8673073⟩, ⟨1,6,8811825⟩, ⟨2,4,8671538⟩, ⟨2,5,8745266⟩, ⟨2,6,8810802⟩, ⟨2,7,8868146⟩, ⟨3,4,8673043⟩, ⟨3,6,8811795⟩, ⟨4,6,8810836⟩, ⟨4,7,8859988⟩, ⟨5,6,8811285⟩]
theorem pathsSound4_14 : paths4_14.all (fun p => cycleWitness (oneOutsideGraph (caseGraph4 14) p.left p.right) p.cycle) = true := by decide +kernel
theorem regular_4_14_5 : pairedUpper 4 (caseGraph4 14) 5 paths4_14 ≤ 15 := by decide +kernel
theorem regular_4_14_6 : pairedUpper 4 (caseGraph4 14) 6 paths4_14 ≤ 20 := by decide +kernel
theorem regular_4_14_7 : pairedUpper 4 (caseGraph4 14) 7 paths4_14 ≤ 25 := by decide +kernel
theorem regular_4_14_8 : pairedUpper 4 (caseGraph4 14) 8 paths4_14 ≤ 30 := by decide +kernel
theorem regular_4_14_9 : pairedUpper 4 (caseGraph4 14) 9 paths4_14 ≤ 35 := by decide +kernel
theorem regular_4_14_10 : pairedUpper 4 (caseGraph4 14) 10 paths4_14 ≤ 40 := by decide +kernel
theorem regular_4_14_11 : pairedUpper 4 (caseGraph4 14) 11 paths4_14 ≤ 45 := by decide +kernel
theorem regular_4_14_12 : pairedUpper 4 (caseGraph4 14) 12 paths4_14 ≤ 50 := by decide +kernel
theorem regular_4_14_13 : pairedUpper 4 (caseGraph4 14) 13 paths4_14 ≤ 55 := by decide +kernel
theorem regular_4_14_14 : pairedUpper 4 (caseGraph4 14) 14 paths4_14 ≤ 60 := by decide +kernel
theorem regular_4_14_15 : pairedUpper 4 (caseGraph4 14) 15 paths4_14 ≤ 65 := by decide +kernel
theorem regular_4_14_16 : pairedUpper 4 (caseGraph4 14) 16 paths4_14 ≤ 70 := by decide +kernel
theorem regular_4_14_17 : pairedUpper 4 (caseGraph4 14) 17 paths4_14 ≤ 75 := by decide +kernel
theorem regular_4_14_18 : pairedUpper 4 (caseGraph4 14) 18 paths4_14 ≤ 80 := by decide +kernel
theorem regular_4_14_19 : pairedUpper 4 (caseGraph4 14) 19 paths4_14 ≤ 85 := by decide +kernel
end C6Skeleton.ContactMask


namespace C6WeightedIncidence

open Finset
open scoped BigOperators

theorem singleton_charge {U F : Type*} [Fintype U] [Fintype F]
    (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v) :
    (∑ u, charge (ty u)) ≤ ∑ f, charge f := by
  classical
  let P := (univ : Finset U).filter fun u => charge (ty u) ≠ 0
  have hs : (∑ u ∈ P, charge (ty u)) = ∑ u, charge (ty u) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : charge (ty u) = 0 <;> simp [h]
  have he : (∑ f ∈ P.image ty, charge f) = ∑ u ∈ P, charge (ty u) := by
    apply sum_image
    intro u hu v hv eq
    exact unique u v eq (mem_filter.mp hu).2
  calc
    _ = ∑ f ∈ P.image ty, charge f := hs.symm.trans he.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem weighted_incidence_with_charge {I U F : Type*} [Fintype I] [Fintype U] [Fintype F]
    (A T : I → U → Prop) [DecidableRel A] [DecidableRel T]
    (w d : I → ℕ) (Δ : ℕ) (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (column : ∀ u, (univ.filter fun i => T i u).card ≤
      (∑ i, if A i u then w i else 0) + charge (ty u))
    (row : ∀ i, (univ.filter fun u => A i u).card ≤ Δ - d i) :
    (∑ i, (univ.filter fun u => T i u).card) ≤
      (∑ i, w i * (Δ - d i)) + ∑ f, charge f := by
  classical
  have flip : (∑ i, (univ.filter fun u => T i u).card) =
      ∑ u, (univ.filter fun i => T i u).card := by
    simp only [card_filter]
    exact sum_comm
  have rows : (∑ u, ∑ i, if A i u then w i else 0) ≤ ∑ i, w i * (Δ - d i) := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    have h : (∑ u, if A i u then w i else 0) =
        (univ.filter fun u => A i u).card * w i := by
      rw [← sum_filter]
      simp
    rw [h, mul_comm _ (w i)]
    exact Nat.mul_le_mul_left _ (row i)
  rw [flip]
  refine (sum_le_sum fun u _ => column u).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add rows (singleton_charge ty charge unique)

#print axioms singleton_charge
#print axioms weighted_incidence_with_charge
end C6WeightedIncidence

namespace C8ActualIncidence

open Finset
open scoped BigOperators

theorem edge_bound_with_charge {I V F : Type*} [Fintype I] [Fintype V] [Fintype F]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (w : I → ℕ) {Δ core goal : ℕ}
    (ty : Exterior c → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (interior : (interiorEdges H c).card ≤ core)
    (column : ∀ u : Exterior c, (univ.filter fun i => H.Adj (c i) u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u))
    (arithmetic : core + (∑ i, w i *
      (Δ - (univ.filter fun j : I => G.Adj (c i) (c j)).card)) +
        (∑ f, charge f) ≤ goal) : H.edgeFinset.card ≤ goal := by
  have hw := C6WeightedIncidence.weighted_incidence_with_charge
    (fun i (u : Exterior c) => G.Adj (c i) u.val)
    (fun i (u : Exterior c) => H.Adj (c i) u.val)
    w (fun i => (univ.filter fun j : I => G.Adj (c i) (c j)).card)
    Δ ty charge unique column (fun i => row_bound G c i Δ (cap i))
  have ht := total_le H c cover
  omega

#print axioms edge_bound_with_charge
end C8ActualIncidence

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem bound_from_contact_dual [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤ ∑ i, if i ∈ s then w i else 0)
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have int := interior_le_insideCand c amb hpair strong sub
  refine C8ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    (fun _ => ()) (fun _ => 0) (fun _ _ _ h => (h rfl).elim)
    (fun i => cap (c i)) cover int ?_ ?_
  · intro u
    let x := u.val
    have off (i : Fin (2*k)) : x ≠ c i := fun e => u.property ⟨i,e.symm⟩
    change (contacts H c x).card ≤ (∑ i, if G.Adj (c i) x then w i else 0) + 0
    rw [Nat.add_zero]
    by_cases use : (contacts H c x).Nonempty
    · have le := card_le_card (actual_subset_potential g c x off amb hpair sub strong)
      have col := columns _ (actual x off use)
      exact le.trans (by simpa only [mem_contacts] using col)
    · have h : contacts H c x = ∅ := not_nonempty_iff_eq_empty.mp use
      simp [h]
  · simpa only [rowCount_chart c amb, Finset.sum_const_zero, Nat.add_zero] using arith

#print axioms bound_from_contact_dual
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

/-- A finite weight certificate with a possible deficit at only one exterior
vertex. Unlike per-type stock, this counts a single deficit over all types. -/
theorem bound_from_one_exception [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound slack : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank flagged : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (atMostOne : ∀ x y, (∀ i, x ≠ c i) → (∀ i, y ≠ c i) →
      contacts G c x ∈ flagged → contacts G c y ∈ flagged → x = y)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤
      (∑ i, if i ∈ s then w i else 0) + (if s ∈ flagged then slack else 0))
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) + slack ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  let ty (u : C8ActualIncidence.Exterior c) : Bool := decide (contacts G c u.val ∈ flagged)
  let charge (b : Bool) : Nat := if b then slack else 0
  have off (u : C8ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
    fun e => u.property ⟨i,e.symm⟩
  have int := interior_le_insideCand c amb hpair strong sub
  refine C8ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    ty charge ?_ (fun i => cap (c i)) cover int ?_ ?_
  · intro u v same nonzero
    have t : ty u = true := by
      cases e : ty u
      · simp [charge,e] at nonzero
      · rfl
    refine Subtype.ext (atMostOne u.val v.val (off u) (off v) ?_ ?_)
    · exact of_decide_eq_true t
    · exact of_decide_eq_true (same.symm.trans t)
  · intro u
    change (contacts H c u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u)
    by_cases used : (contacts H c u.val).Nonempty
    · have le := card_le_card (actual_subset_potential g c u.val (off u) amb hpair sub strong)
      have col := columns _ (actual u.val (off u) used)
      exact le.trans (by simpa [ty,charge,mem_contacts] using col)
    · have h : contacts H c u.val = ∅ := not_nonempty_iff_eq_empty.mp used
      simp [h]
  · rw [Fintype.sum_bool]
    simpa only [rowCount_chart c amb, charge, Bool.false_eq_true, if_false, if_true,
      Bool.true_eq, Nat.zero_add, Nat.add_zero] using arith

#print axioms bound_from_one_exception
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Finset

/-- A contact type is active only if a real outsider sees an edge of H. -/
def ActiveType {k : ℕ} {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (s : Finset (Fin (2*k))) : Prop :=
  ∃ x, (∀ i, x ≠ c i) ∧ (contacts H c x).Nonempty ∧ contacts G c x = s

/-- Splitting on a used contact type discards every type with a certified
eight-cycle obstruction against it. This does not constrain its own
multiplicity. -/
theorem split_active_types {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (ban : List (Finset (Fin (2*k))))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (witness : ∀ t ∈ ban, t ≠ pivot ∧ ∃ w : Nat,
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t) false) w = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ ban))) := by
  by_cases P : ActiveType G H c pivot
  · right
    intro s S
    apply List.mem_filter.mpr
    refine ⟨covered s S, decide_eq_true ?_⟩
    intro hb
    obtain ⟨hne,w,hw⟩ := witness s hb
    obtain ⟨x,ox,_,eqx⟩ := P
    obtain ⟨y,oy,_,eqy⟩ := S
    have eq := pair_contact_cut len high c ox oy amb free pivot s eqx eqy w hw
    subst y
    exact hne (eqy.symm.trans eqx)
  · left
    intro s S
    exact List.mem_filter.mpr ⟨covered s S,
      decide_eq_true (fun e => P (e ▸ S))⟩

#print axioms split_active_types
end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset Ports
open scoped BigOperators

/-- The finite list provides a concrete cycle witness for every ban entry,
including its exact orientation. -/
theorem split_active_from_codes {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (bans : List (Finset (Fin (2*k)) × Nat))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (checked : bans.all (fun t => decide (t.1 ≠ pivot) &&
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t.1) false) t.2) = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ bans.map Prod.fst))) := by
  apply split_active_types len high amb free bank pivot (bans.map Prod.fst) covered
  intro t ht
  obtain ⟨⟨s,w⟩,hs,rfl⟩ := List.mem_map.mp ht
  have chk := List.all_eq_true.mp checked _ hs
  simp only [Bool.and_eq_true] at chk
  exact ⟨of_decide_eq_true chk.1,w,chk.2⟩

theorem bank_of_paths {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ i : Fin k, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k)) (bank : List (Finset (Fin (2*k))))
    (checked : paths.all (fun p => cycleWitness (oneOutsideGraph g p.left p.right) p.cycle) = true)
    (complete : ∀ s ∈ pairedMaskBank g Δ paths, s ∈ bank) :
    ∀ s, ActiveType G H c s → s ∈ bank := by
  intro s act
  obtain ⟨x,off',used,rfl⟩ := act
  exact complete _ (actual_mask_in_bank g c x off' len amb zero hpair sub strong free
    Δ cap paths (fun p hp => List.all_eq_true.mp checked p hp)
    _ (pairedMaskBank_complete g Δ paths) used)

#print axioms split_active_from_codes
#print axioms bank_of_paths
end C6Skeleton.ContactMask
namespace C6Skeleton.ContactMask.C6K3R29Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 6)
def chart : Graph := [2, 41, 8, 38, 32, 26]
def paths : List (ContactPath 3) := [⟨0,2,2314502⟩, ⟨0,4,4534534⟩, ⟨2,4,4526886⟩]
theorem len : chart.length = 6 := by decide +kernel
theorem high : ∀ i : Fin 6, adj chart i.val 6 = false ∧ adj chart i.val 7 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {1,2,3}, {1,4}, {3,4}, {1,3,4}, {5}, {0,5}, {1,5}, {0,1,5}, {2,5}, {1,2,5}, {3,5}, {0,3,5}, {1,3,5}, {0,1,3,5}, {2,3,5}, {1,2,3,5}, {4,5}, {1,4,5}, {3,4,5}, {1,3,4,5}]
def price0 (i : Fin 6) : ℕ := (if i ∈ ({1,3,5} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 6 ↪ V)
  (amb : ∀ i j : Fin 6, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 3, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 3)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 3) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  let flag : M := {0,3,5}
  refine bound_from_one_exception (k := 3) chart c amb hpair sub strong cover 5 15 1
    cap domain0 [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price0 ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 3) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) 7693072 (by decide +kernel)
  · have chk : domain0.all (fun s => decide ((potential (k := 3) chart s).card ≤
        (∑ i, if i ∈ s then price0 i else 0) + (if s ∈ [flag] then 1 else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 3) chart := by decide +kernel
  have covered := bank_of_paths (k := 3) chart c len amb zero hpair sub strong free 5 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K3R29Cap5
namespace C6Skeleton.ContactMask.C6K3R29Cap6
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 6)
def chart : Graph := [2, 41, 8, 38, 32, 26]
def paths : List (ContactPath 3) := [⟨0,2,2314502⟩, ⟨0,4,4534534⟩, ⟨2,4,4526886⟩]
theorem len : chart.length = 6 := by decide +kernel
theorem high : ∀ i : Fin 6, adj chart i.val 6 = false ∧ adj chart i.val 7 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {1,2,3}, {1,4}, {3,4}, {1,3,4}, {5}, {0,5}, {1,5}, {0,1,5}, {2,5}, {1,2,5}, {3,5}, {0,3,5}, {1,3,5}, {0,1,3,5}, {2,3,5}, {1,2,3,5}, {4,5}, {1,4,5}, {3,4,5}, {1,3,4,5}]
def price0 (i : Fin 6) : ℕ := (if i ∈ ({1,3,5} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 6 ↪ V)
  (amb : ∀ i j : Fin 6, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 3, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 3)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 6)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 3) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 20 := by
  let flag : M := {0,3,5}
  refine bound_from_one_exception (k := 3) chart c amb hpair sub strong cover 6 20 1
    cap domain0 [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price0 ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 3) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) 7693072 (by decide +kernel)
  · have chk : domain0.all (fun s => decide ((potential (k := 3) chart s).card ≤
        (∑ i, if i ∈ s then price0 i else 0) + (if s ∈ [flag] then 1 else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 20 := by
  have zero : OutsideZero (k := 3) chart := by decide +kernel
  have covered := bank_of_paths (k := 3) chart c len amb zero hpair sub strong free 6 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K3R29Cap6
namespace C6Skeleton.ContactMask.C6K4R0Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [2, 169, 72, 22, 168, 18, 132, 82]
def paths : List (ContactPath 4) := [⟨0,2,2519304⟩, ⟨0,3,3428616⟩, ⟨0,5,5517576⟩, ⟨0,6,6435080⟩, ⟨0,7,7614728⟩, ⟨1,2,2311448⟩, ⟨1,3,3303192⟩, ⟨1,6,6767384⟩, ⟨1,7,7742232⟩, ⟨2,3,3241512⟩, ⟨2,4,4526888⟩, ⟨2,5,5338664⟩, ⟨2,6,6755112⟩, ⟨3,4,4678200⟩, ⟨3,5,5534008⟩, ⟨3,7,7622968⟩, ⟨4,6,6755144⟩, ⟨4,7,7742280⟩, ⟨5,6,6435160⟩, ⟨5,7,7614808⟩, ⟨6,7,7418472⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,4}, {0,1,4}, {1,5}, {1,4,5}, {3,6}, {2,7}]
def price0 (i : Fin 8) : ℕ := (if i ∈ ({1,3,7} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)
def domain1 : List M := [{1}, {0,4}, {1,4}, {2,7}]
def domain2 : List M := [{1}, {0,4}, {1,4}, {3,6}]
def domain3 : List M := [{1}, {0,4}, {1,4}, {3,6}, {2,7}]
def pivot3 : M := {3,6}
def bans3 : List (M × Nat) := [({2,7},9922610)]
theorem absent3 : domain3.filter (fun t => decide (t ≠ pivot3)) = domain1 := by decide +kernel
theorem present3 : domain3.filter (fun t => decide (t ∉ bans3.map Prod.fst)) = domain2 := by decide +kernel
def domain4 : List M := [{1}, {0,1}, {0,4}, {1,4}, {0,1,4}, {1,5}, {1,4,5}, {3,6}, {2,7}]
def pivot4 : M := {0,4}
def bans4 : List (M × Nat) := [({0,1},9516160), ({0,1,4},9516160), ({1,5},8673552), ({1,4,5},8688912)]
theorem absent4 : domain4.filter (fun t => decide (t ≠ pivot4)) = domain0 := by decide +kernel
theorem present4 : domain4.filter (fun t => decide (t ∉ bans4.map Prod.fst)) = domain3 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover 5 15 cap
    domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) price0 ?_ (by decide +kernel)
  have chk : domain0.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price0 i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain2 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain3 pivot3 bans3
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent3] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present3] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain4 pivot4 bans4
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent4] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present4] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain4 (by decide +kernel) (by decide +kernel)
  exact visit4 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K4R0Cap5
namespace C6Skeleton.ContactMask.C6K4R1Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [18, 169, 72, 22, 169, 18, 132, 82]
def paths : List (ContactPath 4) := [⟨0,2,2519304⟩, ⟨0,3,3428616⟩, ⟨0,5,5517576⟩, ⟨0,6,6435080⟩, ⟨0,7,7614728⟩, ⟨1,2,2310168⟩, ⟨1,3,3303192⟩, ⟨1,6,6766616⟩, ⟨1,7,7742232⟩, ⟨2,3,3241512⟩, ⟨2,4,4199208⟩, ⟨2,5,5338664⟩, ⟨2,6,6755112⟩, ⟨3,4,4678200⟩, ⟨3,5,5505336⟩, ⟨3,7,7602488⟩, ⟨4,6,6754376⟩, ⟨4,7,7742280⟩, ⟨5,6,6435160⟩, ⟨5,7,7602520⟩, ⟨6,7,7418472⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{1}, {4}, {1,4}, {1,4,5}, {2,7}]
def domain1 : List M := [{1}, {4}, {1,4}, {1,4,5}, {3,6}]
def domain2 : List M := [{1}, {4}, {1,4}, {1,4,5}, {3,6}, {2,7}]
def pivot2 : M := {3,6}
def bans2 : List (M × Nat) := [({2,7},9922610)]
theorem absent2 : domain2.filter (fun t => decide (t ≠ pivot2)) = domain0 := by decide +kernel
theorem present2 : domain2.filter (fun t => decide (t ∉ bans2.map Prod.fst)) = domain1 := by decide +kernel
def domain3 : List M := [{1}, {4}, {1,4}, {4,5}, {2,7}]
def domain4 : List M := [{1}, {4}, {1,4}, {4,5}, {3,6}]
def domain5 : List M := [{1}, {4}, {1,4}, {4,5}, {3,6}, {2,7}]
def pivot5 : M := {3,6}
def bans5 : List (M × Nat) := [({2,7},9922610)]
theorem absent5 : domain5.filter (fun t => decide (t ≠ pivot5)) = domain3 := by decide +kernel
theorem present5 : domain5.filter (fun t => decide (t ∉ bans5.map Prod.fst)) = domain4 := by decide +kernel
def domain6 : List M := [{1}, {4}, {1,4}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot6 : M := {4,5}
def bans6 : List (M × Nat) := [({1,4,5},4741392)]
theorem absent6 : domain6.filter (fun t => decide (t ≠ pivot6)) = domain2 := by decide +kernel
theorem present6 : domain6.filter (fun t => decide (t ∉ bans6.map Prod.fst)) = domain5 := by decide +kernel
def domain7 : List M := [{1}, {4}, {1,4}, {1,5}, {2,7}]
def domain8 : List M := [{1}, {4}, {1,4}, {1,5}, {3,6}]
def domain9 : List M := [{1}, {4}, {1,4}, {1,5}, {3,6}, {2,7}]
def pivot9 : M := {3,6}
def bans9 : List (M × Nat) := [({2,7},9922610)]
theorem absent9 : domain9.filter (fun t => decide (t ≠ pivot9)) = domain7 := by decide +kernel
theorem present9 : domain9.filter (fun t => decide (t ∉ bans9.map Prod.fst)) = domain8 := by decide +kernel
def domain10 : List M := [{1}, {4}, {1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot10 : M := {1,5}
def bans10 : List (M × Nat) := [({4,5},4806672), ({1,4,5},4806672)]
theorem absent10 : domain10.filter (fun t => decide (t ≠ pivot10)) = domain6 := by decide +kernel
theorem present10 : domain10.filter (fun t => decide (t ∉ bans10.map Prod.fst)) = domain9 := by decide +kernel
def domain11 : List M := [{1}, {4}, {1,4}, {0,1,4}, {2,7}]
def domain12 : List M := [{1}, {4}, {1,4}, {0,1,4}, {3,6}]
def domain13 : List M := [{1}, {4}, {1,4}, {0,1,4}, {3,6}, {2,7}]
def pivot13 : M := {3,6}
def bans13 : List (M × Nat) := [({2,7},9922610)]
theorem absent13 : domain13.filter (fun t => decide (t ≠ pivot13)) = domain11 := by decide +kernel
theorem present13 : domain13.filter (fun t => decide (t ∉ bans13.map Prod.fst)) = domain12 := by decide +kernel
def domain14 : List M := [{1}, {4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot14 : M := {0,1,4}
def bans14 : List (M × Nat) := [({1,5},8673552), ({4,5},8688912), ({1,4,5},8688912)]
theorem absent14 : domain14.filter (fun t => decide (t ≠ pivot14)) = domain10 := by decide +kernel
theorem present14 : domain14.filter (fun t => decide (t ∉ bans14.map Prod.fst)) = domain13 := by decide +kernel
def domain15 : List M := [{1}, {4}, {0,4}, {1,4}, {2,7}]
def domain16 : List M := [{1}, {4}, {0,4}, {1,4}, {3,6}]
def domain17 : List M := [{1}, {4}, {0,4}, {1,4}, {3,6}, {2,7}]
def pivot17 : M := {3,6}
def bans17 : List (M × Nat) := [({2,7},9922610)]
theorem absent17 : domain17.filter (fun t => decide (t ≠ pivot17)) = domain15 := by decide +kernel
theorem present17 : domain17.filter (fun t => decide (t ∉ bans17.map Prod.fst)) = domain16 := by decide +kernel
def domain18 : List M := [{1}, {4}, {0,4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot18 : M := {0,4}
def bans18 : List (M × Nat) := [({0,1,4},9516160), ({1,5},8673552), ({4,5},8688912), ({1,4,5},8688912)]
theorem absent18 : domain18.filter (fun t => decide (t ≠ pivot18)) = domain14 := by decide +kernel
theorem present18 : domain18.filter (fun t => decide (t ∉ bans18.map Prod.fst)) = domain17 := by decide +kernel
def domain19 : List M := [{1}, {0,1}, {4}, {1,4}, {2,7}]
def domain20 : List M := [{1}, {0,1}, {4}, {1,4}, {3,6}]
def domain21 : List M := [{1}, {0,1}, {4}, {1,4}, {3,6}, {2,7}]
def pivot21 : M := {3,6}
def bans21 : List (M × Nat) := [({2,7},9922610)]
theorem absent21 : domain21.filter (fun t => decide (t ≠ pivot21)) = domain19 := by decide +kernel
theorem present21 : domain21.filter (fun t => decide (t ∉ bans21.map Prod.fst)) = domain20 := by decide +kernel
def domain22 : List M := [{1}, {0,1}, {4}, {0,4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot22 : M := {0,1}
def bans22 : List (M × Nat) := [({0,4},9712000), ({0,1,4},9712000), ({1,5},8492352), ({4,5},8476992), ({1,4,5},8492352)]
theorem absent22 : domain22.filter (fun t => decide (t ≠ pivot22)) = domain18 := by decide +kernel
theorem present22 : domain22.filter (fun t => decide (t ∉ bans22.map Prod.fst)) = domain21 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain2 pivot2 bans2
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent2] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present2] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain3 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain4 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit5 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain5) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain5 pivot5 bans5
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent5] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present5] at cut
    exact visit4 G H c amb hpair sub strong maximum cover free cap cut
theorem visit6 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain6) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain6 pivot6 bans6
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent6] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present6] at cut
    exact visit5 G H c amb hpair sub strong maximum cover free cap cut
theorem visit7 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain7) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain7 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit8 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain8) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain8 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit9 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain9) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain9 pivot9 bans9
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent9] at cut
    exact visit7 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present9] at cut
    exact visit8 G H c amb hpair sub strong maximum cover free cap cut
theorem visit10 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain10) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain10 pivot10 bans10
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent10] at cut
    exact visit6 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present10] at cut
    exact visit9 G H c amb hpair sub strong maximum cover free cap cut
theorem visit11 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain11) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain11 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit12 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain12) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain12 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit13 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain13) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain13 pivot13 bans13
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent13] at cut
    exact visit11 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present13] at cut
    exact visit12 G H c amb hpair sub strong maximum cover free cap cut
theorem visit14 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain14) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain14 pivot14 bans14
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent14] at cut
    exact visit10 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present14] at cut
    exact visit13 G H c amb hpair sub strong maximum cover free cap cut
theorem visit15 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain15) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain15 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit16 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain16) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain16 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit17 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain17) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain17 pivot17 bans17
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent17] at cut
    exact visit15 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present17] at cut
    exact visit16 G H c amb hpair sub strong maximum cover free cap cut
theorem visit18 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain18) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain18 pivot18 bans18
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent18] at cut
    exact visit14 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present18] at cut
    exact visit17 G H c amb hpair sub strong maximum cover free cap cut
theorem visit19 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain19) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain19 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit20 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain20) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain20 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit21 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain21) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain21 pivot21 bans21
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent21] at cut
    exact visit19 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present21] at cut
    exact visit20 G H c amb hpair sub strong maximum cover free cap cut
theorem visit22 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain22) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain22 pivot22 bans22
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent22] at cut
    exact visit18 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present22] at cut
    exact visit21 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain22 (by decide +kernel) (by decide +kernel)
  exact visit22 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K4R1Cap5
namespace C6Skeleton.ContactMask.C6K4R2Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 56, 86, 44, 86, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2371848⟩, ⟨0,3,3297544⟩, ⟨0,4,4337928⟩, ⟨0,5,5386504⟩, ⟨0,7,7745800⟩, ⟨1,2,2442008⟩, ⟨1,3,3567640⟩, ⟨1,4,4530968⟩, ⟨1,5,5664792⟩, ⟨1,6,6628120⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,5,5321768⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,4,4346168⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6624072⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{3}, {5}, {3,5}, {1,7}]
def domain1 : List M := [{3}, {5}, {3,5}, {0,6}]
def domain2 : List M := [{3}, {5}, {3,5}, {0,6}, {1,7}]
def pivot2 : M := {0,6}
def bans2 : List (M × Nat) := [({1,7},8812816)]
theorem absent2 : domain2.filter (fun t => decide (t ≠ pivot2)) = domain0 := by decide +kernel
theorem present2 : domain2.filter (fun t => decide (t ∉ bans2.map Prod.fst)) = domain1 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain2 pivot2 bans2
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent2] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present2] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain2 (by decide +kernel) (by decide +kernel)
  exact visit2 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K4R2Cap5
namespace C6Skeleton.ContactMask.C6K4R4Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 24, 86, 44, 82, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2371848⟩, ⟨0,3,3428616⟩, ⟨0,4,4337928⟩, ⟨0,5,5517576⟩, ⟨0,7,7745800⟩, ⟨1,2,2311448⟩, ⟨1,3,3567640⟩, ⟨1,4,4547352⟩, ⟨1,5,5664792⟩, ⟨1,6,6636312⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,5,5321768⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6624072⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{3}, {3,4}, {3,5}, {0,6}, {1,7}]
def price0 (i : Fin 8) : ℕ := (if i ∈ ({1,3,6} : M) then 1 else 0) + (if i ∈ ({3} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover 5 15 cap
    domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) price0 ?_ (by decide +kernel)
  have chk : domain0.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price0 i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K4R4Cap5
namespace C6Skeleton.ContactMask.C6K4R6Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 24, 70, 36, 82, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2380040⟩, ⟨0,3,3559688⟩, ⟨0,4,4337928⟩, ⟨0,5,5648648⟩, ⟨0,7,7745800⟩, ⟨1,2,2319640⟩, ⟨1,3,3567640⟩, ⟨1,4,4547352⟩, ⟨1,5,5664792⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6493512⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{2,5}, {0,6}, {1,6}, {1,7}]
def domain1 : List M := [{2,5}, {3,5}, {1,7}]
def domain2 : List M := [{2,5}, {3,5}, {0,6}]
def domain3 : List M := [{2,5}, {3,5}, {0,6}, {1,7}]
def pivot3 : M := {0,6}
def bans3 : List (M × Nat) := [({1,7},8812816)]
theorem absent3 : domain3.filter (fun t => decide (t ≠ pivot3)) = domain1 := by decide +kernel
theorem present3 : domain3.filter (fun t => decide (t ∉ bans3.map Prod.fst)) = domain2 := by decide +kernel
def domain4 : List M := [{2,5}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot4 : M := {3,5}
def bans4 : List (M × Nat) := [({1,6},9852977)]
theorem absent4 : domain4.filter (fun t => decide (t ≠ pivot4)) = domain0 := by decide +kernel
theorem present4 : domain4.filter (fun t => decide (t ∉ bans4.map Prod.fst)) = domain3 := by decide +kernel
def domain5 : List M := [{3,4}, {0,6}, {1,6}, {1,7}]
def domain6 : List M := [{3,4}, {3,5}, {1,7}]
def domain7 : List M := [{3,4}, {3,5}, {0,6}]
def domain8 : List M := [{3,4}, {3,5}, {0,6}, {1,7}]
def pivot8 : M := {0,6}
def bans8 : List (M × Nat) := [({1,7},8812816)]
theorem absent8 : domain8.filter (fun t => decide (t ≠ pivot8)) = domain6 := by decide +kernel
theorem present8 : domain8.filter (fun t => decide (t ∉ bans8.map Prod.fst)) = domain7 := by decide +kernel
def domain9 : List M := [{3,4}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot9 : M := {3,5}
def bans9 : List (M × Nat) := [({1,6},9852977)]
theorem absent9 : domain9.filter (fun t => decide (t ≠ pivot9)) = domain5 := by decide +kernel
theorem present9 : domain9.filter (fun t => decide (t ∉ bans9.map Prod.fst)) = domain8 := by decide +kernel
def domain10 : List M := [{3,4}, {2,5}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot10 : M := {3,4}
def bans10 : List (M × Nat) := [({2,5},9783346)]
theorem absent10 : domain10.filter (fun t => decide (t ≠ pivot10)) = domain4 := by decide +kernel
theorem present10 : domain10.filter (fun t => decide (t ∉ bans10.map Prod.fst)) = domain9 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain2 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain3 pivot3 bans3
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent3] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present3] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain4 pivot4 bans4
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent4] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present4] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut
theorem visit5 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain5) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain5 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit6 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain6) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain6 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit7 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain7) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain7 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit8 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain8) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain8 pivot8 bans8
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent8] at cut
    exact visit6 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present8] at cut
    exact visit7 G H c amb hpair sub strong maximum cover free cap cut
theorem visit9 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain9) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain9 pivot9 bans9
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent9] at cut
    exact visit5 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present9] at cut
    exact visit8 G H c amb hpair sub strong maximum cover free cap cut
theorem visit10 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain10) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain10 pivot10 bans10
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent10] at cut
    exact visit4 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present10] at cut
    exact visit9 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain10 (by decide +kernel) (by decide +kernel)
  exact visit10 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C6Skeleton.ContactMask.C6K4R6Cap5
-- exception sizes: [(3, 29, 5, 1), (3, 29, 6, 1), (4, 0, 5, 5), (4, 1, 5, 23), (4, 2, 5, 3), (4, 4, 5, 1), (4, 6, 5, 11)]

namespace C6Skeleton
open C6MaxMatching Ports Finset ContactMask
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem indexed_prefix {V : Type*} {k : ℕ} (pos : 0 < k)
    (e : Fin k → Bool → V)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2)) :
    ∃ s : Nat → V, InjectiveOnPrefix s (2*k) ∧
      (∀ i : Fin k, s (2*i.val) = e i false ∧ s (2*i.val+1) = e i true) := by
  let pair (i : Nat) : Fin k × Bool := ⟨⟨(i/2)%k,Nat.mod_lt _ pos⟩,decide (i%2=1)⟩
  let s (i : Nat) := e (pair i).1 (pair i).2
  refine ⟨s, ?_, ?_⟩
  · intro i j hi hj h
    have he : pair i = pair j := inj h
    have p := congrArg (fun x : Fin k × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%k = (j/2)%k at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<k),Nat.mod_eq_of_lt (by omega : j/2<k)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  · intro i
    have a : 2*i.val/2=i.val := by omega
    have b : (2*i.val+1)/2=i.val := by omega
    have c : (2*i.val)%2=0 := by omega
    have d : (2*i.val+1)%2=1 := by omega
    simp [s,pair,a,b,c,d,Nat.mod_eq_of_lt i.isLt]

section
variable {V : Type} [Fintype V] [DecidableEq V]
  (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
  (sub : H ≤ G) (strong : StrongEdges G H)
  (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
include sub strong free

private theorem count3_0 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[0]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_7
private theorem count3_1 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[1]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_7
private theorem count3_2 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[2]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_7
private theorem count3_3 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[3]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_7
private theorem count3_4 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[4]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_7
private theorem count3_5 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[5]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_7
private theorem count3_6 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[6]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_7
private theorem count3_7 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[7]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_7
private theorem count3_8 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[8]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_7
private theorem count3_9 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[9]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_7
private theorem count3_10 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[10]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_7
private theorem count3_11 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[11]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_7
private theorem count3_12 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[12]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_7
private theorem count3_13 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[13]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_7
private theorem count3_14 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[14]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_7
private theorem count3_15 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[15]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_7
private theorem count3_16 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[16]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_7
private theorem count3_17 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[17]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_7
private theorem count3_18 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[18]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_7
private theorem count3_19 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[19]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_7
private theorem count3_20 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[20]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_7
private theorem count3_21 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[21]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_7
private theorem count3_22 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[22]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_7
private theorem count3_23 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[23]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_7
private theorem count3_24 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[24]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_7
private theorem count3_25 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[25]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_7
private theorem count3_26 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[26]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_7
private theorem count3_27 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[27]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_7
private theorem count3_28 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[28]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_7
private theorem count3_29 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[29]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K3R29Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact ContactMask.C6K3R29Cap6.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_29
      (fun p hp => List.all_eq_true.mp pathsSound3_29 p hp) regular_3_29_7
theorem count_matching3 (e : Fin 3 → Bool → V)
    (inject : Function.Injective (fun p : Fin 3 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) : H.edgeFinset.card ≤ 5*Δ-10 := by
  by_cases hi : Δ ≤ 7
  · obtain ⟨s,inj,same⟩ := indexed_prefix (by decide : 0 < 3) e inject
    have sp (j : Nat) (hj : j < 3) : H.Adj (s (2*j)) (s (2*j+1)) := by
      obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
      rw [h1,h2]
      exact edges ⟨j,hj⟩
    have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 6 ∧ x = s j := by
      obtain ⟨i,b,rfl⟩ := h
      have il := i.isLt
      cases b
      · exact ⟨2*i.val, by omega, (same i).1.symm⟩
      · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
    have hm := reps_matching inject edges
    have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
      intro N h
      rw [reps_card inject]
      exact maximum N h
    obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support3 G H s inj sp sub strong free
    have pairH (q : Fin 3) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
      simpa [pairEnd, Bool.toNat] using pr q
    have cover ⦃x y : V⦄ (hxy : H.Adj x y) : x ∈ Set.range c ∨ y ∈ Set.range c := by
      by_contra! no
      have left := (reps_unmatched_iff e x).2 (fun h => no.1 ((range x).2 (one h)))
      have right := (reps_unmatched_iff e y).2 (fun h => no.2 ((range y).2 (one h)))
      exact unmatched_independent hm hmax left right hxy.ne hxy
    have all : ∀ i : Fin 30,
        (∀ a b : Fin 6, adj supportBank3[i.val]! a.val b.val = true ↔ G.Adj (c a) (c b)) →
        H.edgeFinset.card ≤ 5*Δ-10 := by
      intro i ha
      fin_cases i
      · exact count3_0 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_1 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_2 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_3 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_4 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_5 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_6 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_7 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_8 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_9 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_10 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_11 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_12 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_13 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_14 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_15 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_16 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_17 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_18 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_19 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_20 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_21 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_22 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_23 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_24 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_25 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_26 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_27 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_28 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_29 G H sub strong free c ha pairH cover maximum Δ cap lo hi
    exact all ⟨j,hj⟩ amb
  · have h := edge_count_of_maximum G H 3 Δ e sub cap inject edges maximum
    have hc : (3 : ℕ).choose 2 = 3 := by decide +kernel
    rw [hc] at h
    omega
#print axioms count_matching3

private theorem count4_0 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[0]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R0Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_19
private theorem count4_1 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[1]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R1Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_19
private theorem count4_2 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[2]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R2Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_19
private theorem count4_3 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[3]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_19
private theorem count4_4 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[4]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R4Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_19
private theorem count4_5 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[5]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_19
private theorem count4_6 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[6]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R6Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_19
private theorem count4_7 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[7]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_19
private theorem count4_8 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[8]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_19
private theorem count4_9 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[9]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_19
private theorem count4_10 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[10]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_19
private theorem count4_11 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[11]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_19
private theorem count4_12 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[12]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_19
private theorem count4_13 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[13]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_19
private theorem count4_14 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[14]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_19
theorem count_matching4 (e : Fin 4 → Bool → V)
    (inject : Function.Injective (fun p : Fin 4 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) : H.edgeFinset.card ≤ 5*Δ-10 := by
  by_cases hi : Δ ≤ 19
  · obtain ⟨s,inj,same⟩ := indexed_prefix (by decide : 0 < 4) e inject
    have sp (j : Nat) (hj : j < 4) : H.Adj (s (2*j)) (s (2*j+1)) := by
      obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
      rw [h1,h2]
      exact edges ⟨j,hj⟩
    have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 8 ∧ x = s j := by
      obtain ⟨i,b,rfl⟩ := h
      have il := i.isLt
      cases b
      · exact ⟨2*i.val, by omega, (same i).1.symm⟩
      · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
    have hm := reps_matching inject edges
    have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
      intro N h
      rw [reps_card inject]
      exact maximum N h
    obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support4 G H s inj sp sub strong free
    have pairH (q : Fin 4) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
      simpa [pairEnd, Bool.toNat] using pr q
    have cover ⦃x y : V⦄ (hxy : H.Adj x y) : x ∈ Set.range c ∨ y ∈ Set.range c := by
      by_contra! no
      have left := (reps_unmatched_iff e x).2 (fun h => no.1 ((range x).2 (one h)))
      have right := (reps_unmatched_iff e y).2 (fun h => no.2 ((range y).2 (one h)))
      exact unmatched_independent hm hmax left right hxy.ne hxy
    have all : ∀ i : Fin 15,
        (∀ a b : Fin 8, adj supportBank4[i.val]! a.val b.val = true ↔ G.Adj (c a) (c b)) →
        H.edgeFinset.card ≤ 5*Δ-10 := by
      intro i ha
      fin_cases i
      · exact count4_0 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_1 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_2 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_3 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_4 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_5 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_6 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_7 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_8 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_9 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_10 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_11 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_12 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_13 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_14 G H sub strong free c ha pairH cover maximum Δ cap lo hi
    exact all ⟨j,hj⟩ amb
  · have h := edge_count_of_maximum G H 4 Δ e sub cap inject edges maximum
    have hc : (4 : ℕ).choose 2 = 6 := by decide +kernel
    rw [hc] at h
    omega
#print axioms count_matching4

/-- The sharp repaired-range upper bound, for arbitrary ambient and selected graphs. -/
theorem strong_clique_c6_upper (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) :
    H.edgeFinset.card ≤ 5*Δ-10 := by
  obtain ⟨k,e,inject,edges,maximum⟩ := exists_maximum_indexed H
  have six : k ≤ 5 := by
    by_contra! high
    obtain ⟨s,inj,same⟩ := indexed_prefix (by omega : 0 < k) e inject
    apply no_six_pairs G H s _ _ sub strong free
    · intro i j hi hj eq
      exact inj i j (by omega) (by omega) eq
    · intro i hi
      have hk : i < k := by omega
      obtain ⟨h0,h1⟩ := same ⟨i,hk⟩
      rw [h0,h1]
      exact edges ⟨i,hk⟩
  have h := edge_count_of_maximum G H k Δ e sub cap inject edges maximum
  interval_cases k
  · have hC : (0 : ℕ).choose 2 = 0 := by decide +kernel
    rw [hC] at h
    omega
  · have hC : (1 : ℕ).choose 2 = 0 := by decide +kernel
    rw [hC] at h
    omega
  · have hC : (2 : ℕ).choose 2 = 1 := by decide +kernel
    rw [hC] at h
    omega
  · exact count_matching3 G H sub strong free e inject edges maximum Δ cap lo
  · exact count_matching4 G H sub strong free e inject edges maximum Δ cap lo
  · exact card_edges_le_of_matching_five G H sub strong free e inject edges Δ (by omega) cap
#print axioms strong_clique_c6_upper
end
end C6Skeleton
set_option maxHeartbeats 0

namespace C6HairyFiveWitness
open Finset
abbrev V (r : ℕ) := Fin 5 ⊕ (Fin 5 × Fin r)
def core {r : ℕ} (i : Fin 5) : V r := Sum.inl i
def leaf {r : ℕ} (i : Fin 5) (j : Fin r) : V r := Sum.inr (i,j)
def Adj {r : ℕ} : V r → V r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => i.1 = j
  | .inr _, .inr _ => False
instance {r} (a b : V r) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance
def graph (r : ℕ) : SimpleGraph (V r) where
  Adj := Adj
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp only [Adj] at * <;> tauto⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩
instance (r : ℕ) : DecidableRel (graph r).Adj := fun _ _ => inferInstanceAs (Decidable (Adj _ _))

theorem degree_bound (r : ℕ) (x : V r) : (graph r).degree x ≤ 4+r := by
  classical
  let G := graph r
  cases x with
  | inl i =>
    let ce : Fin 5 ↪ V r := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
    let pe : Fin r ↪ V r := ⟨leaf i,fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
    let A := ((univ : Finset (Fin 5)).erase i).map ce
    let B := (univ : Finset (Fin r)).map pe
    have inc : G.neighborFinset (core i) ⊆ A ∪ B := by
      intro z hz
      have h := (G.mem_neighborFinset _ _).mp hz
      rcases z with j | ⟨j,v⟩
      · exact mem_union_left _ (mem_map.mpr ⟨j,mem_erase.mpr ⟨h.symm,mem_univ _⟩,rfl⟩)
      · change i=j at h
        subst j
        exact mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    have h := (card_le_card inc).trans (card_union_le A B)
    have ac : A.card = 4 := by
      dsimp [A]
      rw [card_map,card_erase_of_mem (mem_univ i)]
      decide
    have bc : B.card = r := by simp [B]
    rw [ac,bc] at h
    exact h
  | inr z =>
    have inc : G.neighborFinset (Sum.inr z) ⊆ {core z.1} := by
      intro y hy
      have h := (G.mem_neighborFinset _ _).mp hy
      rcases y with j | q
      · change z.1=j at h
        exact mem_singleton.mpr (congrArg core h.symm)
      · exact h.elim
    have h := card_le_card inc
    rw [card_singleton] at h
    exact h.trans (by omega)

abbrev Labels (r : ℕ) := { p : Fin 5 × Fin 5 // p.1 < p.2 } ⊕ (Fin 5 × Fin r)
def label {r : ℕ} : Labels r → Sym2 (V r)
  | .inl ⟨(i,j),_⟩ => s(core i,core j)
  | .inr (i,j) => s(core i,leaf i j)

theorem label_injective {r : ℕ} : Function.Injective (label (r := r)) := by
  intro a b h
  rcases a with ⟨⟨i,j⟩,ij⟩ | ⟨i,j⟩ <;> rcases b with ⟨⟨p,q⟩,pq⟩ | ⟨p,q⟩
  · simp only [label, Sym2.eq_iff, core, Sum.inl.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm ij pq).elim
  · simp [label,core,leaf,Sym2.eq_iff] at h
  · simp [label,core,leaf,Sym2.eq_iff] at h
  · simp [label,core,leaf,Sym2.eq_iff] at h ⊢
    tauto

theorem label_mem {r : ℕ} (a : Labels r) : label a ∈ (graph r).edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  rcases a with ⟨⟨i,j⟩,h⟩ | ⟨i,j⟩
  · exact h.ne
  · rfl

theorem card_lower (r : ℕ) : 10+5*r ≤ (graph r).edgeFinset.card := by
  let inj : Labels r ↪ (graph r).edgeFinset :=
    ⟨fun a => ⟨label a,label_mem a⟩, fun _ _ h => label_injective (congrArg Subtype.val h)⟩
  have h := Fintype.card_le_of_injective inj inj.injective
  have ex : Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } = 10 := by decide +kernel
  simpa only [Labels,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ex] using h

theorem strong (r : ℕ) : ∀ a b c d : V r, (graph r).Adj a b → (graph r).Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    (graph r).Adj a c ∨ (graph r).Adj a d ∨ (graph r).Adj b c ∨ (graph r).Adj b d := by
  intro a b c d h j
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp [graph,Adj] at *
  all_goals tauto

private theorem adj_next : ∀ i : Fin 6, (SimpleGraph.cycleGraph 6).Adj i (i+1) := by decide
private theorem adj_prev : ∀ i : Fin 6, (SimpleGraph.cycleGraph 6).Adj i (i-1) := by decide
private theorem ne_prev_next : ∀ i : Fin 6, i+1 ≠ i-1 := by decide

theorem c6_free (r : ℕ) :
    ¬ ∃ x : V r, ∃ p : (graph r).Walk x x, p.IsCycle ∧ p.length = 6 := by
  intro hc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<6)).mpr hc
  have is_core (i : Fin 6) : ∃ j : Fin 5, f i = core j := by
    cases hi : f i with
    | inl j => exact ⟨j,rfl⟩
    | inr p =>
      have ha := hf (adj_next i)
      have hb := hf (adj_prev i)
      rw [hi] at ha hb
      have unique (x : V r) (hx : (graph r).Adj (Sum.inr p) x) : x = core p.1 := by
        cases x with
        | inl a =>
          change p.1 = a at hx
          exact congrArg core hx.symm
        | inr a => exact hx.elim
      exact (ne_prev_next i (inj ((unique _ ha).trans (unique _ hb).symm))).elim
  choose g hg using is_core
  have gi : Function.Injective g := by
    intro a b e
    apply inj
    change f a = f b
    rw [hg,hg,e]
  have h := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at h
  omega

theorem attains_lower (Δ : ℕ) (hΔ : 5 ≤ Δ) :
    (∀ v, (graph (Δ-4)).degree v ≤ Δ) ∧
    5*Δ-10 ≤ (graph (Δ-4)).edgeFinset.card := by
  constructor
  · intro v
    exact (degree_bound _ v).trans (by omega)
  · have h := card_lower (Δ-4)
    omega

#print axioms strong
#print axioms c6_free
#print axioms attains_lower
end C6HairyFiveWitness

namespace C6Skeleton

/-- At every cap Δ ≥ 5, the hairy K5 actually attains the universal upper bound. -/
theorem strong_clique_c6_attains (Δ : ℕ) (lo : 5 ≤ Δ) :
    let G := C6HairyFiveWitness.graph (Δ-4)
    (∀ v, G.degree v ≤ Δ) ∧
    (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6) ∧
    StrongEdges G G ∧ G.edgeFinset.card = 5*Δ-10 := by
  dsimp only
  let G := C6HairyFiveWitness.graph (Δ-4)
  have cap_lower := C6HairyFiveWitness.attains_lower Δ lo
  have free := C6HairyFiveWitness.c6_free (Δ-4)
  have hs : StrongEdges G G := by
    intro a b c d h j
    exact C6HairyFiveWitness.strong (Δ-4) a b c d h j
  refine ⟨cap_lower.1, free, hs, Nat.le_antisymm ?_ cap_lower.2⟩
  exact strong_clique_c6_upper G G le_rfl hs free Δ cap_lower.1 lo

#print axioms strong_clique_c6_attains
end C6Skeleton
