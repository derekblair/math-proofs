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
  refine ⟨i,il,j,jl,first,last,fi ▸ List.head_mem used,fl ▸ List.getLast_mem used,unique,wire,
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
