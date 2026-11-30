-- Verified with the graph and short-word models by verify-lean.sh.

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
      ((10+i) :: run++[10+j]).Nodup ∧
      ((10+i) :: run++[10+j]).map (decodeStrip n 5) = outPort n 5 i :: run++[outPort n 5 j] ∧
      (outPort n 5 i :: run++[outPort n 5 j]) <:+: oldVertices p ∧
      PetersenFivePump.forcedRoute 5 (shortInitial p) (shortAll p).toArray (10+i) (run++[10+j]) := by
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
  exact ⟨i,il,j,jl,first,last,unique,wire,by simpa [fa,fb] using frame,forced⟩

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
