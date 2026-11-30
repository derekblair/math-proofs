-- Verified with the graph and short-word models by verify-lean.sh.

namespace PetersenFrameInventory

/-- A chosen edge from a vertex in a framed interior run to an outside vertex
is exactly one of the two boundary edges of that run. -/
theorem crossing_on_framed_run {V : Type} {R : V → V → Prop} {inside : V → Prop}
    (flip : ∀ {u v}, R u v → R v u) (a b : V) (run : List V)
    (insideRun : ∀ u∈run, inside u) (nd : (a::run++[b]).Nodup)
    (chain : (a::run++[b]).IsChain R)
    (cap : ∀ u∈run, ∀ l r v, l≠r → R u l → R u r → R u v → v=l ∨ v=r)
    (x v : V) (hx : x∈run) (hv : ¬inside v) (edge : R x v) :
    (v=a ∧ run.head?=some x) ∨ (v=b ∧ run.getLast?=some x) := by
  induction run generalizing a with
  | nil => simp at hx
  | cons u us ih =>
    have hu : inside u := insideRun u (by simp)
    have chainTail := (List.isChain_cons_cons.mp chain).2
    have chainLeft : R u a := flip ((List.isChain_cons_cons.mp chain).1)
    have ndTail := (List.nodup_cons.mp nd).2
    have insideTail : ∀ z∈us, inside z := fun z h => insideRun z (List.mem_cons_of_mem _ h)
    have capTail : ∀ u∈us, ∀ l r v, l≠r → R u l → R u r → R u v → v=l ∨ v=r :=
      fun z h => cap z (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hx with rfl | hx'
    · cases us with
      | nil =>
        have ab : a≠b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
        have rb : R x b := (List.isChain_cons_cons.mp chainTail).1
        rcases cap x (by simp) a b v ab chainLeft rb edge with h|h
        · exact Or.inl ⟨h,rfl⟩
        · exact Or.inr ⟨h,rfl⟩
      | cons q qs =>
        have aq : a≠q := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
        have rq : R x q := (List.isChain_cons_cons.mp chainTail).1
        rcases cap x (by simp) a q v aq chainLeft rq edge with h|h
        · exact Or.inl ⟨h,rfl⟩
        · exact (hv (h.symm ▸ insideTail q (by simp))).elim
    · rcases ih u insideTail ndTail chainTail capTail hx' with ⟨e,_⟩|⟨e,last⟩
      · exact (hv (e.symm ▸ hu)).elim
      · right
        refine ⟨e,?_⟩
        cases us with
        | nil => simp at hx'
        | cons z zs => simpa using last

#print axioms crossing_on_framed_run
end PetersenFrameInventory

namespace PetersenFiveBase

theorem decode_short_port (n i : Nat) :
    decodeStrip n 5 (10+i)=outPort n 5 i := by
  unfold decodeStrip
  simp [show ¬10+i<2*5 by omega,show 10+i-2*5=i by omega]

private theorem decode_short_run (n : Nat) (run : List Nat) (inside : ∀ u∈run, u<10) :
    run.map (decodeStrip n 5)=run := by
  induction run with
  | nil => rfl
  | cons v vs ih =>
    have hv : v<10 := inside v (by simp)
    have rest : ∀ u∈vs, u<10 := fun u h => inside u (List.mem_cons_of_mem _ h)
    simp [decodeStrip,hv,ih rest]

private theorem chosen_allowed_of_nat {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    {p : (graph n hn).Walk s t} {u v : Nat} (h : chosenBy p u v) :
    allowed n u v := by
  obtain ⟨_,_,e⟩ := h
  exact PetersenFiveCut.followsEdge_adj e

theorem old_run_encoded_forward {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.1) (ht:10≤t.1)
    (run : List Nat) (hr : run∈PetersenFiveCut.runs shortInside (oldVertices p))
    (hi : ∀ u∈run, u<10) :
    ∃ i<12, ∃ j<12,
      PetersenFivePump.exitNbr 5 (shortInitial p) (shortAll p).toArray i=[inPort 5 i] ∧
      PetersenFivePump.exitNbr 5 (shortInitial p) (shortAll p).toArray j=[inPort 5 j] ∧
      inPort 5 i∈run ∧ inPort 5 j∈run ∧
      run.head?=some (inPort 5 i) ∧ run.getLast?=some (inPort 5 j) ∧
      ((10+i) :: run++[10+j]).Nodup ∧
      ((10+i) :: run++[10+j]).map (decodeStrip n 5) = outPort n 5 i :: run++[outPort n 5 j] ∧
      (outPort n 5 i :: run++[outPort n 5 j]) <:+: oldVertices p ∧
      PetersenFivePump.forcedRoute 5 (shortInitial p) (shortAll p).toArray (10+i) (run++[10+j]) ∧
      (∀ e<12, inPort 5 e∈run → chosenBy p (inPort 5 e) (outPort n 5 e) → e=i ∨ e=j) := by
  obtain ⟨a,b,ao,bo,frame,chain,nd⟩ := old_inside_run_framed p hp hs ht run hr hi
  have used : run≠[] := List.ne_nil_of_mem_splitBy hr
  let f := run.head used
  let l := run.getLast used
  have hf : f<10 := hi f (List.head_mem used)
  have hl : l<10 := hi l (List.getLast_mem used)
  have fEdge : chosenBy p a f := by
    cases run with
    | nil => contradiction
    | cons u us =>
      exact (List.isChain_cons_cons.mp chain).1
  have lEdge : chosenBy p l b := by
    have r : ((a::run)++[b]).IsChain (chosenBy p) := chain
    have h := (List.isChain_append.mp r).2.2
    have mem : l∈(a::run).getLast? := by
      cases run with
      | nil => contradiction
      | cons u us =>
        change (u::us).getLast used ∈ (a::u::us).getLast?
        rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast used]
        simp
    exact h l mem b (by simp)
  have av : a<2*n := by
    obtain ⟨ha,_,_⟩ := fEdge
    exact ha
  have bv : b<2*n := by
    obtain ⟨_,hb,_⟩ := lEdge
    exact hb
  have ef := chosen_flip p fEdge
  obtain ⟨i,⟨il,fi,fa⟩,_⟩ := (actual_cut_port (l:=5) (by decide) room hf ao av).mp
    (chosen_allowed_of_nat ef)
  obtain ⟨j,⟨jl,fl,fb⟩,_⟩ := (actual_cut_port (l:=5) (by decide) room hl bo bv).mp
    (chosen_allowed_of_nat lEdge)
  have first := (old_exit_exact p room i il).mpr (by simpa [fi,fa] using ef)
  have last := (old_exit_exact p room j jl).mpr (by simpa [fl,fb] using lEdge)
  have wire :
      ((10+i) :: run++[10+j]).map (decodeStrip n 5) = outPort n 5 i :: run++[outPort n 5 j] := by
    simp only [List.map_cons,List.map_append,decode_short_port,List.map_nil,decode_short_run n run hi]
  have vertices : ((10+i) :: run++[10+j]).map (decodeStrip n 5) = a::run++[b] := by rw [wire,fa,fb]
  have decodedChain : (((10+i) :: run++[10+j]).map (decodeStrip n 5)).IsChain (chosenBy p) :=
    vertices.symm ▸ chain
  have unique : ((10+i) :: run++[10+j]).Nodup := List.Nodup.of_map _ (vertices.symm ▸ nd)
  have forced := old_frame_forces_trace p room hp hs ht (10+j) (by omega) (by omega)
    run (10+i) hi (by omega) decodedChain unique
  refine ⟨i,il,j,jl,first,last,fi ▸ List.head_mem used,fl ▸ List.getLast_mem used,
    by rw [fi,List.head?_eq_some_head used], by rw [fl,List.getLast?_eq_some_getLast used],unique,wire,
    by simpa [fa,fb] using frame,forced,?_⟩
  intro e el ex ee
  have ec := ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) el
  have cap : ∀ u∈run, ∀ l r v, l≠r → chosenBy p u l → chosenBy p u r →
      chosenBy p u v → v=l ∨ v=r := by
    intro u ur l r v ne hl hr hv
    have ub := hi u ur
    let uu : Fin (2*n) := ⟨u,by omega⟩
    obtain ⟨L,R,_,all⟩ :=
      PetersenFiveCut.internal_path_has_two_neighbors p hp uu
        (fun h => by have e := congrArg Fin.val h; change u=s.val at e; omega)
        (fun h => by have e := congrArg Fin.val h; change u=t.val at e; omega)
    have code : ∀ z, chosenBy p u z → z=L.val ∨ z=R.val := by
      rintro z ⟨_,zb,h⟩
      rcases (all ⟨z,zb⟩).mp h with h'|h'
      · exact Or.inl (congrArg Fin.val h')
      · exact Or.inr (congrArg Fin.val h')
    rcases code l hl with H|H <;> rcases code r hr with J|J <;> rcases code v hv with K|K <;> omega
  have endpoints := PetersenFrameInventory.crossing_on_framed_run
    (inside:=fun u => u<10) (fun h => chosen_flip p h) a b run hi nd chain cap _ _ ex (by omega : ¬outPort n 5 e<10) ee
  rcases endpoints with ⟨h,_⟩|⟨h,_⟩
  · exact Or.inl (outside_port_injective (l:=5) (by decide) room el il (h.trans fa.symm))
  · exact Or.inr (outside_port_injective (l:=5) (by decide) room el jl (h.trans fb.symm))

#print axioms old_run_encoded_forward
end PetersenFiveBase

namespace PetersenFiveBase

theorem old_encoded_frame_reverse {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.1) (ht:10≤t.1) (i j : Nat) (il:i<12) (jl:j<12) (run : List Nat)
    (hi : ∀ u∈run, u<10)
    (nd : ((10+i)::run++[10+j]).Nodup)
    (r : (((10+i)::run++[10+j]).map (decodeStrip n 5)).IsChain (chosenBy p)) :
    PetersenFivePump.forcedRoute 5 (shortInitial p) (shortAll p).toArray (10+j) (run.reverse++[10+i]) := by
  have rev : ((10+i)::run++[10+j]).reverse = (10+j) :: run.reverse++[10+i] := by
    simp [List.reverse_append,List.append_assoc]
  have chainBack : ((((10+i)::run++[10+j]).map (decodeStrip n 5)).reverse).IsChain (chosenBy p) :=
    List.isChain_reverse.mpr (r.imp (fun _ _ e => chosen_flip p e))
  rw [←List.map_reverse,rev] at chainBack
  have nd' : ((10+j) :: run.reverse++[10+i]).Nodup := rev ▸ (List.nodup_reverse.mpr nd)
  exact old_frame_forces_trace p room hp hs ht (10+i) (by omega) (by omega) run.reverse
     (10+j) (by simpa using hi) (by omega) chainBack nd'

#print axioms old_encoded_frame_reverse
end PetersenFiveBase

namespace PetersenFiveBase

theorem old_inner_run_length {run : List Nat} (nd : run.Nodup)
    (inside : ∀ u∈run, u<10) : run.length≤10 := by
  have inc : run.toFinset ⊆ Finset.range 10 := by
    intro x hx
    exact Finset.mem_range.mpr (inside x (List.mem_toFinset.mp hx))
  have h := Finset.card_le_card inc
  rwa [List.toFinset_card_of_nodup nd,Finset.card_range] at h

#print axioms old_inner_run_length
end PetersenFiveBase



namespace PetersenFrameInventory

theorem disjoint_encoded_frames (insidePort : Nat → Nat) {i j k l : Nat} {u v : List Nat}
    (almost : ∀ x∈u, x<10) (also : ∀ x∈v, x<10)
    (iU : insidePort i∈u) (jU : insidePort j∈u)
    (kV : insidePort k∈v) (lV : insidePort l∈v)
    (sep : u.Disjoint v) :
    ((10+i)::u++[10+j]).Disjoint ((10+k)::v++[10+l]) := by
  have outsideIsUnique (a b : Nat) (h : 10+a=10+b)
      (U : insidePort a∈u) (V : insidePort b∈v) : False := by
    have same : a=b := by omega
    exact (List.disjoint_left.mp sep U) (by simpa [same] using V)
  apply List.disjoint_left.mpr
  intro x h hx
  have h' : x=10+i ∨ x∈u ∨ x=10+j := by
    simpa only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] using h
  have hx' : x=10+k ∨ x∈v ∨ x=10+l := by
    simpa only [List.cons_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] using hx
  rcases h' with e|hu|e <;> rcases hx' with f|hv|f
  · exact outsideIsUnique i k (e.symm.trans f) iU kV
  · have b := also x hv
    omega
  · exact outsideIsUnique i l (e.symm.trans f) iU lV
  · have b := almost x hu
    omega
  · exact (List.disjoint_left.mp sep hu) hv
  · have b := almost x hu
    omega
  · exact outsideIsUnique j k (e.symm.trans f) jU kV
  · have b := also x hv
    omega
  · exact outsideIsUnique j l (e.symm.trans f) jU lV

#print axioms disjoint_encoded_frames
end PetersenFrameInventory

namespace PetersenFiveBase

theorem all_old_inner_runs_cover {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (x : Nat) (hx:x<10) :
    ∃ g∈PetersenFiveCut.runs shortInside (oldVertices p), x∈g ∧ ∀ y∈g, y<10 := by
  let u : Fin (2*n) := ⟨x,by omega⟩
  have found : x∈oldVertices p := by
    unfold oldVertices
    exact List.mem_map.mpr ⟨u,hp.mem_support u,rfl⟩
  have all := PetersenFiveCut.consecutive_runs shortInside (chosenBy p) (oldVertices p)
    (old_path_edges p) (old_path_nodup p hp)
  let groups := PetersenFiveCut.runs shortInside (oldVertices p)
  have flat : groups.flatten=oldVertices p := all.1
  have joined : x∈groups.flatten := flat.symm ▸ found
  obtain ⟨g,hg,xg⟩ := List.mem_flatten.mp joined
  refine ⟨g,hg,xg,?_⟩
  obtain ⟨_,_,same⟩ := all.2.2.2.1 g hg
  intro y hy
  have e := same x xg y hy
  unfold shortInside at e
  simpa [hx, eq_comm] using e

#print axioms all_old_inner_runs_cover
end PetersenFiveBase

namespace PetersenFrameInventory

theorem disjoint_of_distinct_mem {V : Type} {groups : List (List V)}
    (sep : groups.Pairwise List.Disjoint) {u v : List V}
    (hu : u∈groups) (hv : v∈groups) (ne : u≠v) : u.Disjoint v := by
  induction groups with
  | nil => simp at hu
  | cons g gs ih =>
    have head := (List.pairwise_cons.mp sep).1
    have tail := (List.pairwise_cons.mp sep).2
    rcases List.mem_cons.mp hu with rfl|h <;> rcases List.mem_cons.mp hv with rfl|j
    · exact (ne rfl).elim
    · exact head _ j
    · intro a ha hb
      exact head _ h hb ha
    · exact ih tail h j

#print axioms disjoint_of_distinct_mem
end PetersenFrameInventory

namespace PetersenFivePump

theorem framed_inventory_move {l mask : Nat} {a : Array Nat} (i j : Nat)
    (run : List Nat) (nonempty : run ≠ []) (len : run.length ≤ 2*l)
    (first : exitNbr l mask a i = [run.head nonempty])
    (nd : ((2*l+i)::run++[2*l+j]).Nodup)
    (force : forcedRoute l mask a (2*l+i) (run++[2*l+j])) :
    ∃ u route,
      exitNbr l mask a i=[u] ∧
      ((2*l+i)::run++[2*l+j]) = ((2*l+i)::u::route) ∧
      ((2*l+i)::u::route).Nodup ∧
      forcedRoute l mask a (2*l+i) (u::route) ∧
      (u::route).getLast?=some (2*l+j) ∧ (u::route).length≤2*l+1 := by
  cases run with
  | nil => contradiction
  | cons u run =>
    refine ⟨u,run++[2*l+j],first,rfl,nd,force,?_,?_⟩
    · rw [← List.cons_append, List.getLast?_concat]
    · simpa only [← List.cons_append, List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using len

#print axioms framed_inventory_move
end PetersenFivePump

namespace PetersenFiveBase
open PetersenFivePump

private theorem old_exit_shape (mask : Nat) (a : Array Nat) (j : Nat) :
    exitNbr 5 mask a j=[] ∨ exitNbr 5 mask a j=[inPort 5 j] := by
  unfold exitNbr inPort
  repeat' first | split | simp_all

private structure GoodOldFrame (mask n : Nat) (a : Array Nat) (run xs : List Nat) where
  enter : Nat
  exit : Nat
  enterBound : enter<12
  exitBound : exit<12
  enterMem : inPort 5 enter∈run
  exitMem : inPort 5 exit∈run
  framed : (outPort n 5 enter :: run++[outPort n 5 exit]) <:+: xs
  complete : ∀ e<12, inPort 5 e∈run → exitNbr 5 mask a e≠[] → e=enter ∨ e=exit
  active : ∀ e, e=enter ∨ e=exit → exitNbr 5 mask a e≠[]
  move : ∀ e, e=enter ∨ e=exit → ∃ u route target,
    exitNbr 5 mask a e=[u] ∧
    ((10+enter) :: run++[10+exit]).Perm ((10+e)::u::route) ∧
    ((10+enter) :: run++[10+exit]).Nodup ∧
    forcedRoute 5 mask a (10+e) (u::route) ∧
    (u::route).getLast?=some (10+target) ∧ (u::route).length≤11 ∧
    ((e=enter ∧ target=exit) ∨ (e=exit ∧ target=enter))

private theorem old_run_to_frame {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.1) (ht:10≤t.1)
    (run : List Nat) (hr : run∈PetersenFiveCut.runs shortInside (oldVertices p))
    (hi : ∀ u∈run, u<10) :
    Nonempty (GoodOldFrame (shortInitial p) n (shortAll p).toArray run (oldVertices p)) := by
  obtain ⟨i,il,j,jl,first,last,memI,memJ,headEq,lastEq,nd,decode,frame,force,complete⟩ :=
    old_run_encoded_forward p hp room hs ht run hr hi
  have decChain := (old_path_edges p).infix frame
  rw [←decode] at decChain
  have back := old_encoded_frame_reverse p hp room hs ht i j il jl run hi nd decChain
  have used : run≠[] := List.ne_nil_of_mem_splitBy hr
  have ndRun : run.Nodup := nd.sublist (List.sublist_cons_of_sublist _ (List.sublist_append_left _ _))
  have len := old_inner_run_length ndRun hi
  have rv : ((10+i) :: run++[10+j]).reverse=((10+j) :: run.reverse++[10+i]) := by
    simp [List.reverse_append,List.append_assoc]
  have nr : ((10+j) :: run.reverse++[10+i]).Nodup := rv ▸ List.nodup_reverse.mpr nd
  have f : exitNbr 5 (shortInitial p) (shortAll p).toArray i=[run.head used] := by
    rw [List.head?_eq_some_head used] at headEq
    rw [first,Option.some.inj headEq]
  have usedR : run.reverse≠[] := List.reverse_ne_nil_iff.mpr used
  have z : exitNbr 5 (shortInitial p) (shortAll p).toArray j=[run.reverse.head usedR] := by
    rw [List.getLast?_eq_some_getLast used] at lastEq
    rw [last,List.head_reverse,Option.some.inj lastEq]
  refine ⟨⟨i,j,il,jl,memI,memJ,frame,?_,?_,?_⟩⟩
  · intro e el er ev
    rcases old_exit_shape (shortInitial p) (shortAll p).toArray e with en|ep
    · exact (ev en).elim
    exact complete e el er ((old_exit_exact p room e el).mp ep)
  · rintro e (rfl|rfl)
    · rw [first]; simp
    · rw [last]; simp
  · rintro e (rfl|rfl)
    · obtain ⟨u,r,ex,eq,np,fr,ls,ln⟩ :=
        framed_inventory_move (l:=5) e j run used (by omega) f nd force
      exact ⟨u,r,j,ex,eq ▸ List.Perm.refl _,nd,fr,ls,by omega,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨u,r,ex,eq,np,fr,ls,ln⟩ :=
        framed_inventory_move (l:=5) e i run.reverse usedR (by simpa using len) z nr back
      have pr : ((10+i) :: run++[10+e]).Perm ((10+e)::u::r) := by
        rw [←eq,←rv]
        exact (List.reverse_perm _).symm
      exact ⟨u,r,i,ex,pr,nd,fr,ls,by omega,Or.inr ⟨rfl,rfl⟩⟩

theorem actual_old_trace_inventory {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.1) (ht:10≤t.1) :
    ∃ groups, TraceInventory 5 (shortInitial p) (shortAll p).toArray groups ∧
      ∀ run∈PetersenFiveCut.runs shortInside (oldVertices p), (∀ u∈run, u<10) →
        ∃ g∈groups, g.vertices=((10+g.enter)::run++[10+g.exit]) ∧
        (outPort n 5 g.enter :: run++[outPort n 5 g.exit]) <:+: oldVertices p := by
  classical
  let runs := PetersenFiveCut.runs shortInside (oldVertices p)
  let inside : List Nat → Prop := fun run => ∀ u∈run, u<10
  let R := {r : List Nat // r∈runs ∧ inside r}
  let source : List R := runs.attach.filterMap
    (fun v => if hv : inside v.val then some ⟨v.val,v.property,hv⟩ else none)
  let frame (r : R) := Classical.choice (old_run_to_frame p hp room hs ht r.val r.property.1 r.property.2)
  let F (r : R) : StripFragment :=
    ⟨(frame r).enter,(frame r).exit,(10+(frame r).enter)::r.val++[10+(frame r).exit]⟩
  let groups := source.map F
  have sourceFull (r : R) : r∈source := by
    apply List.mem_filterMap.mpr
    let v : {x // x∈runs} := ⟨r.val,r.property.1⟩
    refine ⟨v,List.mem_attach _ _,?_⟩
    have good : inside v.val := r.property.2
    rw [dif_pos good]
  have pair := (PetersenFiveCut.consecutive_runs shortInside (chosenBy p) (oldVertices p)
    (old_path_edges p) (old_path_nodup p hp)).2.2.1
  refine ⟨groups,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro g hg
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨(frame r).enterBound,(frame r).exitBound,by simp [F],by simp [F]⟩
  · intro g hg h hh ne x hx hx'
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hh
    have different : u.val≠v.val := fun e => ne (congrArg F (Subtype.ext e))
    have d := PetersenFrameInventory.disjoint_of_distinct_mem pair u.property.1 v.property.1 different
    have dd := PetersenFrameInventory.disjoint_encoded_frames (inPort 5)
      u.property.2 v.property.2 (frame u).enterMem (frame u).exitMem (frame v).enterMem (frame v).exitMem d
    exact (List.disjoint_left.mp dd hx) hx'
  · intro x hx
    obtain ⟨r,rr,rx,ri⟩ := all_old_inner_runs_cover p hp x hx
    let u : R := ⟨r,rr,ri⟩
    exact ⟨F u,List.mem_map.mpr ⟨u,sourceFull u,rfl⟩,by simp [F,u,rx]⟩
  · intro g hg j jg
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    exact (frame u).active j jg
  · intro j jl
    by_cases empty : exitNbr 5 (shortInitial p) (shortAll p).toArray j=[]
    · exact Or.inl empty
    have jInner := (ports_are_crossing_edges (n:=n) (l:=5) (by decide) (by omega) jl).1
    obtain ⟨r,rr,rj,ri⟩ := all_old_inner_runs_cover p hp (inPort 5 j) (by omega)
    let u : R := ⟨r,rr,ri⟩
    have ind := (frame u).complete j jl rj empty
    obtain ⟨v,route,target,ex,pm,nd,fr,ls,ln,opp⟩ := (frame u).move j ind
    exact Or.inr ⟨F u,List.mem_map.mpr ⟨u,sourceFull u,rfl⟩,v,route,target,ex,pm,nd,fr,ls,by omega,opp⟩
  · intro run hr hi
    let t : R := ⟨run,hr,hi⟩
    exact ⟨F t,List.mem_map.mpr ⟨t,sourceFull t,rfl⟩,rfl,(frame t).framed⟩

theorem actual_old_word_is_recognized {n : Nat} {hn : 12≤n} {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp:p.IsHamiltonian) (room:15≤n)
    (hs:10≤s.1) (ht:10≤t.1) :
    ∃ k<32, ∃ M groups,
      oldWord k 5 0 (shortInitial p)=some (shortAll p) ∧
      literal 5 (shortInitial p) (shortAll p)=some M ∧
      TraceInventory 5 (shortInitial p) (shortAll p).toArray groups ∧
      (∀ run∈PetersenFiveCut.runs shortInside (oldVertices p), (∀ u∈run, u<10) →
        ∃ g∈groups, g.vertices=((10+g.enter)::run++[10+g.exit]) ∧
        (outPort n 5 g.enter :: run++[outPort n 5 g.exit]) <:+: oldVertices p) ∧
      (∀ g∈groups, M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter) ∧
      (∀ i<12, (∀ g∈groups, g.enter≠i ∧ g.exit≠i) → M[i]! = B) := by
  obtain ⟨groups,cert,real⟩ := actual_old_trace_inventory p hp room hs ht
  obtain ⟨_,k,kb,old⟩ := actual_small_word_is_enumerated p hp hs ht
  obtain ⟨M,hm,exactPairs,exactAbsent⟩ := start_inventory_trace 5 (shortInitial p) _ groups cert
  have acceptance : literal 5 (shortInitial p) (shortAll p)=some M := by
    rw [small_literal_reduces_to_trace p hp hs ht]
    exact hm
  exact ⟨k,kb,M,groups,old,acceptance,cert,real,exactPairs,exactAbsent⟩

#print axioms actual_old_word_is_recognized
#print axioms actual_old_trace_inventory
end PetersenFiveBase

namespace PetersenFrameInventory

private theorem framed_at {α : Type} {xs p g s : List α}
    (E : p++g++s=xs) (i : Nat) (hi:i<g.length) :
    xs[p.length+i]'(by rw [←E]; simp only [List.length_append]; omega) = g[i] := by
  subst xs
  simp [List.append_assoc,hi]

/-- In a repetition-free word the predecessors and successors of a nonempty
contiguous block, whenever present, are uniquely determined. -/
theorem framed_infix_unique {α : Type} {xs run : List α} {a b c d : α}
    (nd : xs.Nodup) (hi : run ≠ [])
    (A : (a::run++[b]) <:+: xs) (C : (c::run++[d]) <:+: xs) :
    a=c ∧ b=d := by
  obtain ⟨p,s,P⟩ := A
  obtain ⟨q,t,Q⟩ := C
  have firsts (z w : α) (left right : List α) (E : left++(z::run++[w])++right=xs) :
      xs[left.length+1]'(by rw [←E]; simp only [List.length_append,List.length_cons,List.length_singleton]; omega)
        = run[0]'(List.length_pos_iff.mpr hi) := by
    have nz : 0<run.length := List.length_pos_iff.mpr hi
    have E' : (left++[z])++run++([w]++right)=xs := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using E
    have H := framed_at E' 0 nz
    simpa [List.length_append] using H
  have i_eq : p.length+1=q.length+1 :=
    nd.getElem_inj.mp ((firsts a b p s P).trans (firsts c d q t Q).symm)
  have eq : p.length=q.length := by omega
  have pa : xs[p.length]'(by rw [←P]; simp)=a := by simpa using framed_at P 0 (by simp)
  have qc : xs[q.length]'(by rw [←Q]; simp)=c := by simpa using framed_at Q 0 (by simp)
  have last (z w : α) (left right : List α) (E : left++(z::run++[w])++right=xs) :
      xs[left.length + (run.length+1)]'(by rw [←E]; simp only [List.length_append,List.length_cons,List.length_singleton]; omega) = w := by
    have H := framed_at E (run.length+1) (by simp)
    have ix : left.length+(run.length+1)<xs.length := by rw [←E]; simp only [List.length_append,List.length_cons]; simp; omega
    change xs[left.length+(run.length+1)]'ix = (z::(run++[w]))[run.length+1]'(by simp) at H
    rwa [List.getElem_cons_succ,List.getElem_concat_length rfl] at H
  exact ⟨pa.symm.trans ((nd.getElem_inj.mpr eq).trans qc),
    (last a b p s P).symm.trans ((nd.getElem_inj.mpr (by omega)).trans (last c d q t Q))⟩

#print axioms framed_infix_unique
end PetersenFrameInventory

namespace PetersenFiveBase
open PetersenFivePump

/-- The trace values agree with both orientations of any actual framed run
read off the ordered old graph path. -/
theorem exact_ordered_old_frame_pair {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    (p : (graph n hn).Walk s t) (hp : p.IsHamiltonian) (room : 15≤n)
    (groups : List StripFragment) (M : Array Nat)
    (cert : TraceInventory 5 (shortInitial p) (shortAll p).toArray groups)
    (real : ∀ run∈PetersenFiveCut.runs shortInside (oldVertices p), (∀ u∈run, u<10) →
      ∃ g∈groups, g.vertices=((10+g.enter)::run++[10+g.exit]) ∧
      (outPort n 5 g.enter :: run++[outPort n 5 g.exit]) <:+: oldVertices p)
    (matched : ∀ g∈groups, M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter)
    (run : List Nat) (hr : run∈PetersenFiveCut.runs shortInside (oldVertices p))
    (hi : ∀ u∈run, u<10) (i j : Nat) (il:i<12) (jl:j<12)
    (frame : (outPort n 5 i :: run++[outPort n 5 j]) <:+: oldVertices p) :
    M[i]! = j ∧ M[j]! = i := by
  obtain ⟨g,gm,_,f⟩ := real run hr hi
  have nz : run≠[] := List.ne_nil_of_mem_splitBy hr
  obtain ⟨a,b⟩ := PetersenFrameInventory.framed_infix_unique (old_path_nodup p hp) nz frame f
  obtain ⟨e,l,_,_⟩ := cert.geometry g gm
  have u := outside_port_injective (l:=5) (by decide) room il e a
  have v := outside_port_injective (l:=5) (by decide) room jl l b
  simpa [u,v] using matched g gm

#print axioms exact_ordered_old_frame_pair
end PetersenFiveBase
