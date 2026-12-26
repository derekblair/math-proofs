-- Checked with the actual graph and literal strip models by verify-lean.sh.

namespace PetersenFiveBase

def decodeStrip (n l x : Nat) : Nat := if x<2*l then x else outPort n l (x-2*l)

theorem decodeStrip_bound {n l x : Nat} (hl:5≤l) (room:l+10≤n)
    (hx:x<2*l+12) : decodeStrip n l x<2*n := by
  unfold decodeStrip
  split
  · omega
  · exact (ports_are_crossing_edges (n:=n) (l:=l) hl (by omega) (by omega : x-2*l<12)).2.2.1

private theorem actual_spoke {n u v : Nat} (a:u/2=v/2) (b:u%2≠v%2) : allowed n u v :=
  Or.inl ⟨a,b⟩

private theorem actual_ring {n u v d : Nat} (layer:u%2=v%2)
    (hop:d=(if u%2=0 then 1 else 5))
    (edge:(u/2+d=v/2 ∧ v/2<n) ∨ (v/2+d=u/2 ∧ u/2<n)) :
    allowed n u v := by
  refine Or.inr ⟨layer,?_⟩
  rw [←hop]
  rcases edge with ⟨e,h⟩|⟨e,h⟩
  · left; rw [e,Nat.mod_eq_of_lt h]
  · right; rw [e,Nat.mod_eq_of_lt h]

private theorem decoded_port {n l i u : Nat} (hl:5≤l) (room:l+10≤n)
    (hi:i<12) (e:u=inPort l i) :
    allowed n u (decodeStrip n l (2*l+i)) := by
  have eq : decodeStrip n l (2*l+i) = outPort n l i := by
    unfold decodeStrip
    simp [show ¬2*l+i<2*l by omega,show 2*l+i-2*l=i by omega]
  rw [eq,e]
  exact (ports_are_crossing_edges hl (by omega) hi).2.2.2

theorem exit_decodes_actual_edge {n l mask i u : Nat} {bits : Array Nat}
    (hl:5≤l) (room:l+10≤n) (h:u∈PetersenFivePump.exitNbr l mask bits i) :
    i<12 ∧ u<2*l ∧ allowed n u (decodeStrip n l (2*l+i)) := by
  obtain ⟨il,ul⟩ := PetersenFivePump.exitNbr_bounds hl h
  have eq : u=inPort l i := by
    unfold PetersenFivePump.exitNbr inPort at *
    repeat' split at h
    all_goals simp_all
  exact ⟨il,ul,decoded_port hl room il eq⟩

theorem inside_decodes_actual_edge {n l mask u x : Nat} {bits : Array Nat}
    (hl:5≤l) (room:l+10≤n) (hu:u<2*l)
    (h:x∈PetersenFivePump.insideNbr l mask bits u) :
    allowed n u (decodeStrip n l x) := by
  have ju : u/2<l := by omega
  by_cases outer : u%2=0
  · simp only [PetersenFivePump.insideNbr,ite_eq_left outer,List.mem_append] at h
    rcases h with (prev|next)|spoke
    · by_cases zero : u/2=0
      · simp only [ite_eq_left zero] at prev
        split at prev <;> simp at prev
        rw [prev]
        apply decoded_port hl room (by decide : 6<12)
        simp [inPort]
        omega
      · simp only [ite_eq_right zero] at prev
        split at prev <;> simp at prev
        have hx : x<2*l := by omega
        simp only [decodeStrip,ite_eq_left hx]
        apply actual_ring (d:=1) (by omega) (by simp [outer])
        exact Or.inr ⟨by omega,by omega⟩
    · split at next <;> simp at next
      by_cases interior : u/2+1<l
      · simp only [ite_eq_left interior] at next
        have hx : x<2*l := by omega
        simp only [decodeStrip,ite_eq_left hx]
        apply actual_ring (d:=1) (by omega) (by simp [outer])
        exact Or.inl ⟨by omega,by omega⟩
      · simp only [ite_eq_right interior] at next
        rw [next,show 2*l = 2*l+0 by omega]
        apply decoded_port hl room (by decide : 0<12)
        simp [inPort]
        omega
    · split at spoke <;> simp at spoke
      have hx : x<2*l := by omega
      simp only [decodeStrip,ite_eq_left hx]
      exact actual_spoke (by omega) (by omega)
  · simp only [PetersenFivePump.insideNbr,ite_eq_right outer,List.mem_append] at h
    rcases h with (prev|next)|spoke
    · by_cases early : u/2<5
      · simp only [ite_eq_left early] at prev
        split at prev <;> simp at prev
        have ix : x=2*l+(7+u/2) := by omega
        rw [ix]
        apply decoded_port hl room (by omega : 7+u/2<12)
        simp [inPort,show ¬7+u/2=0 by omega,show ¬7+u/2<6 by omega,show ¬7+u/2=6 by omega]
        omega
      · simp only [ite_eq_right early] at prev
        split at prev <;> simp at prev
        have hx : x<2*l := by omega
        simp only [decodeStrip,ite_eq_left hx]
        apply actual_ring (d:=5) (by omega) (by simp [outer])
        exact Or.inr ⟨by omega,by omega⟩
    · split at next <;> simp at next
      by_cases interior : u/2+5<l
      · simp only [ite_eq_left interior] at next
        have hx : x<2*l := by omega
        simp only [decodeStrip,ite_eq_left hx]
        apply actual_ring (d:=5) (by omega) (by simp [outer])
        exact Or.inl ⟨by omega,by omega⟩
      · simp only [ite_eq_right interior] at next
        let i := 1+u/2+5-l
        have ix : x=2*l+i := by dsimp [i]; omega
        rw [ix]
        have ib : i<6 := by dsimp [i]; omega
        have i0 : i≠0 := by dsimp [i]; omega
        apply decoded_port hl room (by omega)
        simp only [inPort,ite_eq_right i0,ite_eq_left ib]
        dsimp [i]
        omega
    · split at spoke <;> simp at spoke
      have hx : x<2*l := by omega
      simp only [decodeStrip,ite_eq_left hx]
      exact actual_spoke (by omega) (by omega)

#print axioms exit_decodes_actual_edge
#print axioms inside_decodes_actual_edge
end PetersenFiveBase

namespace PetersenFiveBase

theorem allowed_symmetric (n : Nat) : Symmetric (allowed n) := by
  intro u v h
  unfold allowed at *
  rcases h with ⟨e,ne⟩|⟨e,d⟩
  · exact Or.inl ⟨e.symm,Ne.symm ne⟩
  · refine Or.inr ⟨e.symm,?_⟩
    rw [←e]
    exact Or.comm.mp d

theorem decoded_fragment_chain {n l mask : Nat} {bits : Array Nat}
    (hl : 5≤l) (room:l+10≤n) (g : PetersenFivePump.StripFragment)
    (h : PetersenFivePump.actualFragment l mask bits g) :
    (g.vertices.map (decodeStrip n l)).IsChain (allowed n) := by
  obtain ⟨u,tail,exitEq,vertices,_,_,chain⟩ := h
  have port : u∈PetersenFivePump.exitNbr l mask bits g.enter := by rw [exitEq]; simp
  obtain ⟨_,uBound,actual⟩ := exit_decodes_actual_edge (n:=n) hl room port
  have iu : decodeStrip n l u=u := by simp [decodeStrip,uBound]
  rw [vertices,List.map_cons,List.map_cons]
  apply List.IsChain.cons_cons (allowed_symmetric n (by simpa only [iu] using actual))
  change ((u::tail).map (decodeStrip n l)).IsChain (allowed n)
  apply (List.isChain_map (decodeStrip n l)).2
  exact chain.imp (fun x y h => by
    have dec : decodeStrip n l x=x := by simp [decodeStrip,h.1]
    rw [dec]
    exact inside_decodes_actual_edge hl room h.1 h.2)

theorem decoded_strip_injective {n l x y : Nat} (hl:5≤l) (room:l+10≤n)
    (hx : x<2*l+12) (hy : y<2*l+12)
    (e : decodeStrip n l x=decodeStrip n l y) : x=y := by
  by_cases ix : x<2*l <;> by_cases iy : y<2*l
  · simpa [decodeStrip,ix,iy] using e
  · have ym := (ports_are_crossing_edges (n:=n) (l:=l) hl (by omega) (by omega : y-2*l<12)).2.1
    simp [decodeStrip,ix,iy] at e
    omega
  · have xm := (ports_are_crossing_edges (n:=n) (l:=l) hl (by omega) (by omega : x-2*l<12)).2.1
    simp [decodeStrip,ix,iy] at e
    omega
  · simp [decodeStrip,ix,iy] at e
    have := outside_port_injective hl room (by omega) (by omega) e
    omega

#print axioms decoded_fragment_chain
#print axioms decoded_strip_injective
end PetersenFiveBase
