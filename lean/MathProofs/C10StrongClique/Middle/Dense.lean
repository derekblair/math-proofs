import MathProofs.C10StrongClique.Small.Count

/-! At degree cap eight, the degree-sum test sharpens the bound for
eleven vertices. A dense nine-vertex set cannot have an outside vertex
with two contacts. -/

namespace C10Profile.Middle
open Finset SimpleGraph

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem ten (free : Free G) (cap : ∀ v, G.degree v ≤ 8)
    (n : Fintype.card V = 10) : G.edgeFinset.card ≤ 36 := by
  classical
  obtain ⟨x,y,ne,b⟩ := Density.low_pair free (by omega)
  let S := ({x,y} : Finset V)
  have c : S.card = 2 := by simp [S,ne]
  have s := sum_add_sum_compl S (fun x => G.degree x)
  have t : ∑ v ∈ S, G.degree v = G.degree x + G.degree y := by simp [S,ne]
  have u : ∑ v ∈ Sᶜ, G.degree v ≤ 64 :=
    (sum_le_sum (fun v _ => cap v)).trans (by simp [card_compl,c,n])
  rw [sum_degrees_eq_twice_card_edges] at s
  omega

theorem eleven (free : Free G) (cap : ∀ v, G.degree v ≤ 8)
    (n : Fintype.card V = 11) : G.edgeFinset.card ≤ 39 := by
  classical
  obtain ⟨K,_,sub,safe,b⟩ := Density.closure free
  obtain ⟨a,h,_,lo⟩ := Density.low_pair safe (by omega)
  obtain ⟨x,dx⟩ : ∃ x, K.degree x ≤ 5 := by
    by_cases e : K.degree a ≤ 5
    · exact ⟨a,e⟩
    · exact ⟨h,by omega⟩
  by_cases small : K.degree x ≤ 3
  · let J := G.induce {x}ᶜ
    have no := free.pull J (Function.Embedding.subtype _) (fun _ _ e => e)
    have bd := ten no (Barrier.induced_cap cap _) (by
      rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V))]; omega)
    have eq : J.edgeFinset.card = G.edgeFinset.card - G.degree x :=
      (card_edgeFinset_induce_compl_singleton G x).trans (card_edgeFinset_deleteIncidenceSet G x)
    have le : G.degree x ≤ K.degree x := G.degree_le_of_le sub
    omega
  let S := K.neighborFinset x
  have c : S.card = K.degree x := K.card_neighborFinset_eq_degree x
  have m : x ∉ S := by simp [S]
  have out (v) (hv : v ∈ (insert x S)ᶜ) : G.degree v ≤ 11 - K.degree x := by
    have l := mem_compl.mp hv
    have g := b x v (fun e => l (by rw [e]; simp))
      (fun e => l (mem_insert_of_mem ((K.mem_neighborFinset _ _).mpr e)))
    have le : G.degree v ≤ K.degree v := G.degree_le_of_le sub
    omega
  have u := sum_le_sum out
  rw [sum_const,smul_eq_mul,card_compl,card_insert_of_notMem m,c,n] at u
  have t := sum_le_sum (s := S) (fun v _ => cap v)
  rw [sum_const,smul_eq_mul,c] at t
  have eq := sum_add_sum_compl (insert x S) (fun x => G.degree x)
  rw [sum_insert m,sum_degrees_eq_twice_card_edges] at eq
  have le : G.degree x ≤ K.degree x := G.degree_le_of_le sub
  rcases (show K.degree x = 4 ∨ K.degree x = 5 by omega) with e|e <;> rw [e] at u <;> omega


/-- In a nine-vertex graph with 32 edges, deleting any two vertices
leaves at most 21 edges, so their degree sum is at least eleven. -/
private theorem core_sum (free : Free G) (n : Fintype.card V = 9)
    (dense : 32 ≤ G.edgeFinset.card) {x y : V} (ne : x ≠ y) :
    11 ≤ G.degree x + G.degree y := by
  obtain ⟨W,_,J,_,_,m,e⟩ := Density.delete_pair free ne (by omega)
  have b := J.card_edgeFinset_le_card_choose_two
  rw [show Fintype.card W = 7 by omega,show Nat.choose 7 2 = 21 by decide] at b
  omega

omit [Fintype V] in
theorem scarce [DecidableEq V] (sub : H ≤ G) (free : Free G) (S : Finset V) (n : S.card = 9)
    (dense : 32 ≤ (H.induce (S : Set V)).edgeFinset.card)
    (x : V) (hx : x ∉ S) :
    (univ.filter fun i : S => G.Adj x i).card ≤ 1 := by
  classical
  let T := insert x S
  let J := G.induce (T : Set V)
  let L := H.induce (S : Set V)
  let a : T := ⟨x,mem_insert_self _ _⟩
  let f : ↥S ↪ ↥T := ⟨fun u => ⟨u,mem_insert_of_mem u.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val) h)⟩
  have nt : Fintype.card (↥(T : Set V)) = 10 := by simp [T,hx,n]
  have ns : Fintype.card (↥(S : Set V)) = 9 := by simpa using n
  obtain ⟨K,_,inc,safe,b⟩ := Density.closure
    (free.pull J (Function.Embedding.subtype _) (fun _ _ h => h))
  have low (v : S) : L.degree v ≤ K.degree (f v) := by
    have le : (L.neighborFinset v).map f ⊆ K.neighborFinset (f v) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
      exact (K.mem_neighborFinset _ _).mpr (inc (sub ((L.mem_neighborFinset _ _).mp hu)))
    simpa using card_le_card le
  have cl (u v : S) (ne : u ≠ v) : K.Adj (f u) (f v) := by
    by_contra no
    have hi := b _ _ (fun e => ne (f.injective e)) no
    have e := core_sum (free.pull L (Function.Embedding.subtype _) (fun _ _ h => sub h))
      ns dense ne
    have := Nat.add_le_add (low u) (low v)
    omega
  have high (v : T) (ne : v ≠ a) : 8 ≤ K.degree v := by
    have m : v.val ∈ S := (mem_insert.mp v.property).resolve_left
      (fun e => ne (Subtype.ext e))
    let u : S := ⟨v.val,m⟩
    have fit : (univ.erase u).map f ⊆ K.neighborFinset v := by
      intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
      exact (K.mem_neighborFinset _ _).mpr (cl u _ (mem_erase.mp hy).1.symm)
    have z := card_le_card fit
    rw [card_map,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_coe,n,card_neighborFinset_eq_degree] at z
    exact z
  have fit : (univ.filter fun i : S => G.Adj x i).map f ⊆ K.neighborFinset a := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact (K.mem_neighborFinset _ _).mpr (inc (mem_filter.mp hu).2)
  have z := card_le_card fit
  rw [card_map,card_neighborFinset_eq_degree] at z
  obtain ⟨u,v,ne,t⟩ := Density.low_pair safe (by omega)
  by_cases hu : u = a
  · subst u
    have := high v ne.symm
    omega
  have := high u hu
  by_cases hv : v = a
  · subst v; omega
  have := high v hv
  omega

end C10Profile.Middle
