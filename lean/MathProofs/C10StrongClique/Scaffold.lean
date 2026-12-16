import MathProofs.C8StrongClique.C8Skeleton
import MathProofs.C10StrongClique.Profile

/-!
# Checking the paired scaffolds

The graph labelling and operations are shared with the eight-cycle proof.
A certificate either exhibits ten distinct cyclically adjacent labels,
relabels a completed extension by a pair-preserving permutation, or
checks every possible bridge to the next old pair. Five bits per vertex
allow all eighteen labels. No uniqueness of the bridge is assumed.
-/

namespace C10Profile.Scaffold

open C8Skeleton (Graph adj distinct Realized child startFrom InjectiveOnPrefix
  PairIso distinct_nodup iso_distinct_nodup getBang_eq_get)
def decode (n w : Nat) : List Nat :=
  (List.range n).map fun i => (w / (32^i)) % 32

def cycleWitness (g : Graph) (w : Nat) : Bool :=
  let P := decode 10 w
  distinct P && P.all (· < g.length) &&
    (List.range 10).all (fun i => adj g P[i]! P[(i+1)%10]!)

def isomorphic (g h : Graph) (p : Nat) : Bool :=
  let n := g.length
  let P := decode n p
  n == h.length && distinct P && P.all (· < n) &&
    (List.range (n/2)).all (fun i => P[2*i]! / 2 == P[2*i+1]! / 2) &&
    (List.range n).all (fun i =>
      (List.range n).all (fun j => adj g i j == adj h P[i]! P[j]!))

theorem witness_ambient {V : Type*} (G : SimpleGraph V) {g : Graph} {w : Nat}
    (lab : Fin g.length ↪ V)
    (respect : ∀ i j : Fin g.length, adj g i.val j.val = true → G.Adj (lab i) (lab j))
    (h : cycleWitness g w = true) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 10 := by
  let P := decode 10 w
  change (distinct P && P.all (· < g.length) &&
    (List.range 10).all (fun i => adj g P[i]! P[(i+1)%10]!)) = true at h
  simp only [Bool.and_eq_true] at h
  have hlen : P.length = 10 := by simp [P, decode]
  let ix (i : Fin 10) : Fin P.length := ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have bounded (i : Fin 10) : P.get (ix i) < g.length := by
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 _ (List.get_mem P (ix i)))
  let label (i : Fin 10) : Fin g.length := ⟨P.get (ix i), bounded i⟩
  let v (i : Fin 10) : V := lab (label i)
  have inj : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    have hw : P.get (ix i) = P.get (ix j) := congrArg Fin.val (lab.injective hij)
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp (distinct_nodup h.1.1) hw)
  have bangs (i : Fin 10) : P[i.val]! = P.get (ix i) := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (ix i).isLt, ix]
  have adjacent (i : Fin 10) : G.Adj (v i) (v (i+1)) := by
    apply respect
    change adj g (P.get (ix i)) (P.get (ix (i+1))) = true
    rw [← bangs i, ← bangs (i+1), Fin.val_add]
    exact List.all_eq_true.mp h.2 _ (List.mem_range.mpr i.isLt)
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 10)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y hxy
  rcases SimpleGraph.cycleGraph_adj.mp hxy with hl | hr
  · have ex : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hl)
    rw [ex]
    exact (adjacent y).symm
  · have ey : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp hr)
    rw [ey]
    exact adjacent x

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

inductive Cert
  | cyc (w : Nat)
  | iso (idx perm : Nat)
  | fork (a b c d : Cert)

def Cert.check (m : Nat) (bank : List Graph) (p : Nat)
    (g : Graph) : Cert → Bool
  | .cyc w => cycleWitness g w
  | .iso idx perm =>
      decide (p+1 = m ∧ idx < bank.length) && isomorphic g bank[idx]! perm
  | .fork a b c d =>
      (((decide (p+1 < m) &&
        a.check m bank (p+1) (child m p g 0)) &&
        b.check m bank (p+1) (child m p g 1)) &&
        c.check m bank (p+1) (child m p g 2)) &&
        d.check m bank (p+1) (child m p g 3)

theorem Cert.sound {V : Type*} {G H : SimpleGraph V} {spoke m bank p g}
    (spokeH : ∀ j, j < m → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (strong : StrongEdges G H) (free : Free G)
    (R : Realized G spoke m g) (c : Cert) (h : c.check m bank p g = true) :
    ∃ t ∈ bank, Nonempty (Realized G spoke m t) := by
  induction c generalizing p g with
  | cyc w =>
    let E : Fin g.length ↪ V :=
      ⟨fun i => R.lab i.val,fun i j e => Fin.ext (R.injective _ _ i.isLt j.isLt e)⟩
    exact (free (witness_ambient G E (fun i j e => R.edge _ _ i.isLt j.isLt e) h)).elim
  | iso idx perm =>
    simp only [Cert.check, Bool.and_eq_true] at h
    have hh : p+1=m ∧ idx < bank.length := of_decide_eq_true h.1
    obtain ⟨E⟩ := isomorphic_sound h.2
    have mem : bank[idx]! ∈ bank := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hh.2]
      exact List.getElem_mem hh.2
    exact ⟨_,mem,⟨R.relabel E⟩⟩
  | fork a b c d ha hb hc hd =>
    simp only [Cert.check, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨ht,h0⟩,h1⟩,h2⟩,h3⟩
    obtain ⟨i,hi⟩ := R.bridge_choice spokeH strong (of_decide_eq_true ht)
    have X : Realized G spoke m (child m p g i) :=
      R.insert (2*p+i.val/2) (2*m-2+i.val%2) hi
    fin_cases i
    · exact ha X h0
    · exact hb X h1
    · exact hc X h2
    · exact hd X h3

def Covered (m : ℕ) (bank : List Graph) (g : Graph) : Prop :=
  ∃ c : Cert, c.check m bank 0 (startFrom g) = true

def Stage (m : ℕ) (bank input : List Graph) : Prop :=
  ∀ g ∈ input, Covered m bank g

theorem Stage.nil {m bank} : Stage m bank [] := by simp [Stage]

theorem Stage.cons {m bank g gs} (h : Covered m bank g) (t : Stage m bank gs) :
    Stage m bank (g :: gs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t _ hx

theorem Stage.append {m bank gs hs} (a : Stage m bank gs) (b : Stage m bank hs) :
    Stage m bank (gs ++ hs) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (a x) (b x)

def Occurs {V : Type*} (G : SimpleGraph V) (spoke : Nat → V) (m : Nat)
    (bank : List Graph) : Prop := ∃ g ∈ bank, Nonempty (Realized G spoke m g)

theorem advance {V : Type*} {G H : SimpleGraph V} {spoke m input bank}
    (R : Occurs G spoke m input) (inj : InjectiveOnPrefix spoke (2*(m+1)))
    (spokeH : ∀ j, j < m+1 → H.Adj (spoke (2*j)) (spoke (2*j+1)))
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (stage : Stage (m+1) bank input) : Occurs G spoke (m+1) bank := by
  obtain ⟨g,hg,⟨r⟩⟩ := R
  obtain ⟨c,hc⟩ := stage _ hg
  exact Cert.sound spokeH strong free (r.append inj (sub (spokeH m (by omega)))) c hc

end C10Profile.Scaffold
