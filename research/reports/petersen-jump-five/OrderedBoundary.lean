namespace PetersenFiveCut

variable {V : Type*}

/-- Splitting at a shared vertex partitions the ordered crossings. -/
theorem boundary_shared_split (inside : V→Bool) (p : List V) (v : V) (s : List V) :
    boundaryEdges inside (p++v::s) =
      boundaryEdges inside (p++[v]) ++ boundaryEdges inside (v::s) := by
  induction p with
  | nil => simp [boundaryEdges]
  | cons x p ih =>
    cases p with
    | nil =>
      by_cases c : inside x=inside v <;> simp [boundaryEdges,c]
    | cons y p =>
      by_cases c : inside x=inside y
      · simpa [boundaryEdges,c] using ih
      · simpa [boundaryEdges,c] using congrArg (List.cons (x,y)) ih

/-- An actual contiguous run of the old path gives a contiguous crossing
subword; no crossing outside it can appear between its two framed edges. -/
theorem ordered_boundary_infix (inside : V→Bool) {g xs : List V}
    (included : g <:+: xs) :
    boundaryEdges inside g <:+: boundaryEdges inside xs := by
  obtain ⟨p,s,rfl⟩ := included
  cases g with
  | nil => exact ⟨[],boundaryEdges inside (p++s),by simp [boundaryEdges]⟩
  | cons u tail =>
    have nonempty : u::tail≠([ ] : List V) := by simp
    let h := (u::tail).getLast nonempty
    have shape : u::tail = (u::tail).dropLast++[h] := (List.dropLast_append_getLast nonempty).symm
    have lastSplit : boundaryEdges inside ((u::tail)++s) =
        boundaryEdges inside (u::tail) ++ boundaryEdges inside (h::s) := by
      have e := boundary_shared_split inside (u::tail).dropLast h s
      have cut : (u::tail)++s=(u::tail).dropLast++h::s := by
        calc
          _ = ((u::tail).dropLast++[h])++s := congrArg (·++s) shape
          _ = _ := by simp [List.append_assoc]
      exact (congrArg (boundaryEdges inside) cut).trans (by simpa only [←shape] using e)
    refine ⟨boundaryEdges inside (p++[u]),boundaryEdges inside (h::s),?_⟩
    have re : p++(u::tail)++s = p++u::(tail++s) := by simp [List.append_assoc]
    symm
    calc
      _ = boundaryEdges inside (p++[u]) ++ boundaryEdges inside ((u::tail)++s) := by
        exact (congrArg (boundaryEdges inside) re).trans (boundary_shared_split inside p u (tail++s))
      _ = _ := by rw [lastSplit]; exact (List.append_assoc _ _ _).symm

theorem homogeneous_boundary_empty (inside : V→Bool) (c : Bool) (g : List V)
    (all : ∀ x∈g, inside x=c) :
    boundaryEdges inside g=[] := by
  induction g with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b s =>
      have ha := all a (by simp)
      have hb := all b (by simp)
      simp only [boundaryEdges,ha,hb,ite_true]
      exact ih (fun u h => all u (List.mem_cons_of_mem _ h))

theorem framed_exact_two_crossings (inside : V→Bool) (c : Bool) (a b : V)
    (g : List V) (ne : g≠[]) (homogeneous : ∀ x∈g, inside x=c)
    (oa : inside a≠c) (ob : inside b≠c) :
    boundaryEdges inside (a::g++[b]) = [(a,g.head ne),(g.getLast ne,b)] := by
  cases g with
  | nil => contradiction
  | cons v tail =>
    have cv := homogeneous v (by simp)
    have gh := homogeneous ((v::tail).getLast ne) (List.getLast_mem ne)
    let z := (v::tail).getLast ne
    have gp : v::tail=(v::tail).dropLast++[z] := (List.dropLast_append_getLast ne).symm
    have out : boundaryEdges inside ((v::tail)++[b]) = [(z,b)] := by
      have e := boundary_shared_split inside (v::tail).dropLast z [b]
      have old := homogeneous_boundary_empty inside c (v::tail) homogeneous
      have dz : inside z = c := gh
      have zb : inside z≠inside b := by rw [dz]; exact Ne.symm ob
      calc
        boundaryEdges inside ((v::tail)++[b]) =
            boundaryEdges inside (((v::tail).dropLast++[z])++[b]) :=
          congrArg (fun l => boundaryEdges inside (l++[b])) gp
        _ = boundaryEdges inside ((v::tail).dropLast++z::[b]) := by simp [List.append_assoc]
        _ = _ := by
          rw [e,←gp,old]
          simp [boundaryEdges,zb]
    have av : inside a≠inside v := by rw [cv]; exact oa
    change (if inside a=inside v then boundaryEdges inside (v::(tail++[b]))
      else (a,v)::boundaryEdges inside (v::(tail++[b]))) = _
    rw [if_neg av]
    change (a,v)::boundaryEdges inside ((v::tail)++[b]) = _
    rw [out]
    rfl

#print axioms ordered_boundary_infix
#print axioms framed_exact_two_crossings
end PetersenFiveCut

namespace PetersenFiveBase
open PetersenFivePump

/-- The support of the matching returned by the actual old trace is exactly
the set of actual selected crossing edges. -/
theorem trace_support_is_actual_cut {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (room : 15≤n) (M : Array Nat) (groups : List StripFragment)
    (cert : TraceInventory 5 (shortInitial p) (shortAll p).toArray groups)
    (values : ∀ g∈groups, M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter)
    (absent : ∀ i<12, (∀ g∈groups, g.enter≠i ∧ g.exit≠i) → M[i]! = B)
    (i : Nat) (il : i<12) :
    supported M i ↔ chosenBy p (inPort 5 i) (outPort n 5 i) := by
  rw [← old_exit_exact p room i il]
  constructor
  · intro h
    rcases cert.moves i il with empty|move
    · have no : ∀ g∈groups, g.enter≠i ∧ g.exit≠i := by
        intro g hg
        exact ⟨fun eq => cert.active g hg i (Or.inl eq.symm) empty,
          fun eq => cert.active g hg i (Or.inr eq.symm) empty⟩
      rcases h with h|last
      · have hs := h.2
        rw [absent i il no] at hs
        simp [B] at hs
      · omega
    · obtain ⟨g,hg,u,r,t,ex,_,_,_,_,_,_⟩ := move
      rcases old_exit_shape (shortInitial p) (shortAll p).toArray i with bad|good
      · rw [bad] at ex
        contradiction
      · exact good
  · intro h
    rcases cert.moves i il with empty|move
    · rw [empty] at h
      contradiction
    · obtain ⟨g,hg,u,r,t,ex,_,_,_,_,_,opp⟩ := move
      have bound := cert.geometry g hg
      have E := values g hg
      refine Or.inl ⟨il,?_⟩
      rcases opp with ⟨iEq,_⟩|⟨iEq,_⟩
      · rw [iEq,E.1]
        exact bound.2.1
      · rw [iEq,E.2]
        exact bound.1

#print axioms trace_support_is_actual_cut
end PetersenFiveBase

namespace PetersenFiveBase

noncomputable def oldPortLabel (n : Nat) (e : Nat×Nat) : Nat := by
  classical
  let out := if e.1 < 10 then e.2 else e.1
  exact if h : ∃ i<12, outPort n 5 i=out then Classical.choose h else 12

theorem oldPortLabel_of_out (n : Nat) (room:15≤n) (e : Nat×Nat) (i : Nat) (il:i<12)
    (outer : outPort n 5 i=(if e.1<10 then e.2 else e.1)) :
    oldPortLabel n e=i := by
  unfold oldPortLabel
  have h : ∃ j<12, outPort n 5 j=(if e.1<10 then e.2 else e.1) := ⟨i,il,outer⟩
  rw [dif_pos h]
  have prop := Classical.choose_spec h
  exact outside_port_injective (l:=5) (by decide) room prop.1 il (prop.2.trans outer.symm)

theorem old_cut_port_codes {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (room:15≤n) (a b : Nat)
    (edge : chosenBy p a b) (diff : shortInside a≠shortInside b) :
    let i := oldPortLabel n (a,b)
    i<12 ∧ ((inPort 5 i=a ∧ outPort n 5 i=b) ∨ (inPort 5 i=b ∧ outPort n 5 i=a)) := by
  have saved := edge
  obtain ⟨ha,hb,_⟩ := saved
  unfold shortInside at diff
  by_cases ain : a<10
  · have bout : 10≤b := by
      by_contra h
      have z : b<10 := by omega
      simp [ain,z] at diff
    obtain ⟨i,⟨il,inner,outer⟩,_⟩ :=
      (actual_cut_port (l:=5) (by decide) room (by omega : a<2*5) (by omega : 2*5≤b) hb).mp
        (chosen_allowed_of_nat edge)
    have label := oldPortLabel_of_out n room (a,b) i il (by simpa [ain] using outer)
    exact label.symm ▸ ⟨il,Or.inl ⟨inner,outer⟩⟩
  · have bin : b<10 := by
      by_contra h
      simp [ain,h] at diff
    obtain ⟨i,⟨il,inner,outer⟩,_⟩ :=
      (actual_cut_port (l:=5) (by decide) room (by omega : b<2*5) (by omega : 2*5≤a) ha).mp
        (chosen_allowed_of_nat (chosen_flip p edge))
    have label := oldPortLabel_of_out n room (a,b) i il (by simpa [ain] using outer)
    exact label.symm ▸ ⟨il,Or.inr ⟨inner,outer⟩⟩

theorem ordered_old_port_labels_nodup {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n) :
    ((PetersenFiveCut.boundaryEdges shortInside (oldVertices p)).map (oldPortLabel n)).Nodup := by
  apply PetersenFiveCut.boundary_labels_unique shortInside (chosenBy p) (oldPortLabel n)
    (oldVertices p) (old_path_nodup p hp) (old_path_edges p)
  intro a b c d ab cd cut1 cut2 eq
  obtain ⟨_,r⟩ := old_cut_port_codes p room a b ab cut1
  obtain ⟨_,q⟩ := old_cut_port_codes p room c d cd cut2
  change oldPortLabel n (a,b)=oldPortLabel n (c,d) at eq
  change (inPort 5 (oldPortLabel n (a,b))=a ∧ outPort n 5 (oldPortLabel n (a,b))=b) ∨
    (inPort 5 (oldPortLabel n (a,b))=b ∧ outPort n 5 (oldPortLabel n (a,b))=a) at r
  rw [eq] at r
  rcases r with ⟨r1,r2⟩|⟨r1,r2⟩ <;> rcases q with ⟨q1,q2⟩|⟨q1,q2⟩
  · exact Or.inl ⟨r1.symm.trans q1,r2.symm.trans q2⟩
  · exact Or.inr ⟨r1.symm.trans q1,r2.symm.trans q2⟩
  · exact Or.inr ⟨r2.symm.trans q2,r1.symm.trans q1⟩
  · exact Or.inl ⟨r2.symm.trans q2,r1.symm.trans q1⟩

#print axioms ordered_old_port_labels_nodup
end PetersenFiveBase

namespace PetersenFiveCut

universe u
variable {V : Type u}

/-- Pair the incoming and outgoing crossings of each visit. -/
def alternatingPairs : List (V×V) → List ((V×V)×(V×V))
  | a::b::xs => (a,b)::alternatingPairs xs
  | _ => []

def flattenPairs (p : List ((V×V)×(V×V))) : List (V×V) :=
  p.flatMap (fun q => [q.1,q.2])

theorem alternate_pairs_exact (inside : V→Bool) (xs : List (V×V))
    (h : alternate inside false false xs) :
    flattenPairs (alternatingPairs xs) = xs ∧
    (∀ p∈alternatingPairs xs,
      inside p.1.1=false ∧ inside p.1.2=true ∧
      inside p.2.1=true ∧ inside p.2.2=false) := by
  induction xs using alternatingPairs.induct with
  | case1 a b rest ih =>
    have ab : inside a.1=false ∧ inside a.2=true ∧
        inside b.1=true ∧ inside b.2=false ∧ alternate inside false false rest := h
    obtain ⟨flat,types⟩ := ih ab.2.2.2.2
    constructor
    · change a::b::flattenPairs (alternatingPairs rest) = a::b::rest
      rw [flat]
    · intro p hp
      change p∈(a,b)::alternatingPairs rest at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨ab.1,ab.2.1,ab.2.2.1,ab.2.2.2.1⟩
      · exact types p hp
  | case2 xs mismatch =>
    cases xs with
    | nil => simp [alternatingPairs,flattenPairs]
    | cons a tail =>
      cases tail with
      | nil =>
        change inside a.1=false ∧ inside a.2=true ∧ true=false at h
        have := h.2.2
        contradiction
      | cons b rest => exact (mismatch a b rest rfl).elim

#print axioms alternate_pairs_exact
end PetersenFiveCut

namespace PetersenFiveCut
variable {V : Type*}

/-- An adjacent boundary subword starting at an entry is one of the paired
visits, not the suffix of one visit followed by the prefix of another. -/
theorem entry_pair_at_infix (inside : V → Bool) (pairs : List ((V×V)×(V×V)))
    (polar : ∀ z∈pairs, inside z.2.1=true)
    {first next : V×V} (enter : inside first.1=false)
    (slice : [first,next] <:+: flattenPairs pairs) :
    (first,next)∈pairs := by
  induction pairs with
  | nil =>
    obtain ⟨p,s,eq⟩ := slice
    have z := congrArg List.length eq
    simp [flattenPairs] at z
  | cons z zs ih =>
    obtain ⟨p,s,eq⟩ := slice
    change p++[first,next]++s=z.1::z.2::flattenPairs zs at eq
    cases p with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at eq
      exact List.mem_cons.mpr (Or.inl (Prod.ext eq.1 eq.2.1))
    | cons a tail =>
      cases tail with
      | nil =>
        simp only [List.nil_append,List.cons_append,List.cons.injEq] at eq
        have h := polar z (by simp)
        rw [←eq.2.1,enter] at h
        contradiction
      | cons b p =>
        simp only [List.cons_append,List.cons.injEq] at eq
        exact List.mem_cons.mpr (Or.inr (ih (fun x xm => polar x (List.mem_cons_of_mem _ xm)) ⟨p,s,eq.2.2⟩))

#print axioms entry_pair_at_infix
end PetersenFiveCut

namespace PetersenFiveCut

variable {V : Type*}

/-- Every adjacent change in the path word occurs in its boundary projection. -/
theorem indexed_cut_mem (inside : V→Bool) (xs : List V) (i : Nat)
    (next : i+1<xs.length)
    (diff : inside (xs[i]'(by omega)) ≠ inside xs[i+1]) :
    (xs[i]'(by omega),xs[i+1])∈boundaryEdges inside xs := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at next
    | cons a tail =>
      cases tail with
      | nil => simp at next
      | cons b rest =>
        have eq : inside a≠inside b := diff
        simp [boundaryEdges,eq]
  | succ i ih =>
    cases xs with
    | nil => simp at next
    | cons a tail =>
      cases tail with
      | nil => simp at next
      | cons b rest =>
        have nx : i+1<(b::rest).length := by simp at next ⊢; omega
        have sub : inside ((b::rest)[i]'(by omega)) ≠ inside (b::rest)[i+1] := by
          simpa only [List.getElem_cons_succ] using diff
        have e := ih (b::rest) nx sub
        by_cases eq : inside a=inside b
        · simpa only [boundaryEdges,ite_eq_left eq,List.getElem_cons_succ] using e
        · simpa only [boundaryEdges,ite_eq_right eq,List.getElem_cons_succ] using List.mem_cons_of_mem (a,b) e

#print axioms indexed_cut_mem
end PetersenFiveCut

namespace PetersenFiveBase

theorem old_cut_port_mem_iff {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (room:15≤n) (i : Nat) (il:i<12) :
    i∈((PetersenFiveCut.boundaryEdges shortInside (oldVertices p)).map (oldPortLabel n)) ↔
    chosenBy p (inPort 5 i) (outPort n 5 i) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,eq⟩ := List.mem_map.mp h
    obtain ⟨edge,diff⟩ := PetersenFiveCut.boundary_edges_are_actual shortInside (chosenBy p)
      (oldVertices p) (old_path_edges p) (a,b) hm
    obtain ⟨_,shape⟩ := old_cut_port_codes p room a b edge diff
    change oldPortLabel n (a,b)=i at eq
    rcases shape with ⟨a1,b1⟩|⟨a2,b2⟩
    · have inner : inPort 5 i=a := by rw [←eq]; exact a1
      have outer : outPort n 5 i=b := by rw [←eq]; exact b1
      simpa only [inner,outer] using edge
    · have inner : inPort 5 i=b := by rw [←eq]; exact a2
      have outer : outPort n 5 i=a := by rw [←eq]; exact b2
      simpa only [inner,outer] using chosen_flip p edge
  · intro h
    obtain ⟨a,b,sel⟩ := h
    obtain ⟨j,lj,hj⟩ := sel
    have nx : j+1<(oldVertices p).length := by
      rw [oldVertices,List.length_map,p.length_support]
      omega
    have valAt (k : Nat) (kr:k<(oldVertices p).length) :
        (oldVertices p)[k] = (p.getVert k).val := by
      have kr' : k<p.support.length := by simpa [oldVertices] using kr
      have kr'' : k≤p.length := by rw [p.length_support] at kr'; omega
      rw [p.getVert_eq_support_getElem kr'']
      exact List.getElem_map Fin.val
    have pg := ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) il
    have aInt : inPort 5 i<10 := by omega
    have bOut : ¬outPort n 5 i<10 := by have := pg.2.1; omega
    have pairs : (inPort 5 i,outPort n 5 i)∈PetersenFiveCut.boundaryEdges shortInside (oldVertices p) ∨
        (outPort n 5 i,inPort 5 i)∈PetersenFiveCut.boundaryEdges shortInside (oldVertices p) := by
      rcases hj with h|h
      · have ea : (oldVertices p)[j]'(by omega) = inPort 5 i := (valAt _ _).trans (congrArg Fin.val h.1)
        have eb : (oldVertices p)[j+1] = outPort n 5 i := (valAt _ _).trans (congrArg Fin.val h.2)
        have u : shortInside ((oldVertices p)[j]'(by omega)) ≠ shortInside (oldVertices p)[j+1] := by
          rw [ea,eb]
          simp [shortInside,aInt,bOut]
        exact Or.inl (by simpa only [ea,eb] using PetersenFiveCut.indexed_cut_mem shortInside (oldVertices p) j nx u)
      · have ea : (oldVertices p)[j]'(by omega) = outPort n 5 i := (valAt _ _).trans (congrArg Fin.val h.1)
        have eb : (oldVertices p)[j+1] = inPort 5 i := (valAt _ _).trans (congrArg Fin.val h.2)
        have u : shortInside ((oldVertices p)[j]'(by omega)) ≠ shortInside (oldVertices p)[j+1] := by
          rw [ea,eb]
          simp [shortInside,aInt,bOut]
        exact Or.inr (by simpa only [ea,eb] using PetersenFiveCut.indexed_cut_mem shortInside (oldVertices p) j nx u)
    rcases pairs with h|h
    · exact List.mem_map.mpr ⟨_,h,oldPortLabel_of_out n room _ i il (by simp [aInt])⟩
    · exact List.mem_map.mpr ⟨_,h,oldPortLabel_of_out n room _ i il (by simp [bOut])⟩

#print axioms old_cut_port_mem_iff
end PetersenFiveBase
