import GeneralAttainment

namespace StrongCliqueWeighted

variable {V W : Type*}

/-- Inserting a vertex at the first compatible hole in the list proves the
directed Hamilton path theorem for a semicomplete relation. -/
theorem insert_semicomplete_chain (A : V → V → Prop)
    (hs : ∀ a b, a ≠ b → A a b ∨ A b a)
    (a : V) : ∀ l : List V, a ∉ l → l.IsChain A →
      ∃ t : List V, t.Perm (a::l) ∧ t.IsChain A ∧
        (∀ b, t.head? = some b → b = a ∨ l.head? = some b)
  | [], _, _ => ⟨[a],List.Perm.refl _,by simp,by simp⟩
  | b::l, hne, hch => by
    classical
    by_cases h : A a b
    · exact ⟨a::b::l,List.Perm.refl _,List.isChain_cons_cons.mpr ⟨h,hch⟩,
        by simp⟩
    have hab : a ≠ b := fun he ↦ hne (by simp [he])
    have hba := (hs a b hab).resolve_left h
    obtain ⟨t,hp,ht,hhead⟩ := insert_semicomplete_chain A hs a l
      (fun he ↦ hne (List.mem_cons_of_mem _ he)) (List.IsChain.tail hch)
    have hbt : (b::t).IsChain A := by
      cases t with
      | nil => simp
      | cons c d =>
        apply List.isChain_cons_cons.mpr
        refine ⟨?_, ht⟩
        rcases hhead c (by simp) with rfl | hc
        · exact hba
        · cases l with
          | nil => simp at hc
          | cons e f =>
            have hce : e = c := by simpa using hc
            subst e
            exact (List.isChain_cons_cons.mp hch).1
    refine ⟨b::t,(hp.cons b).trans ?_,hbt,by simp⟩
    first | exact List.Perm.swap a b l | exact List.Perm.swap b a l

theorem semicomplete_chain (A : V → V → Prop)
    (hs : ∀ a b, a ≠ b → A a b ∨ A b a) :
    ∀ l : List V, l.Nodup → ∃ t : List V, t.Perm l ∧ t.IsChain A
  | [], _ => ⟨[],List.Perm.refl _,by simp⟩
  | a::l, hn => by
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨t,hp,ht⟩ := semicomplete_chain A hs l hl
    obtain ⟨u,hu,hc,_⟩ :=
      insert_semicomplete_chain A hs a t (fun hm ↦ ha (hp.mem_iff.mp hm)) ht
    exact ⟨u,hu.trans (hp.cons a),hc⟩

/-- A simple cyclic vertex word defines a Mathlib simple cycle. -/
theorem walk_of_chain (G : SimpleGraph W) (a : W) :
    ∀ t : List W, (a::t).IsChain G.Adj →
      ∃ p : G.Walk a ((a::t).getLast (by simp)), p.support = a::t ∧ p.length = t.length
  | [], _ => ⟨.nil,by simp,by simp⟩
  | b::t, h => by
    obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨p,hs,hl⟩ := walk_of_chain G b t ht
    refine ⟨.cons hab p,?_,?_⟩
    · simp [hs]
    · simp [hl]

theorem actual_cycle_of_closed_chain (G : SimpleGraph W) (a : W) (t : List W)
    (hn : (a::t).Nodup)
    (hc : (a::(t++[a])).IsChain G.Adj)
    (hlen : 3 ≤ t.length+1) :
    ∃ p : G.Walk a a, p.IsCycle ∧ p.length = t.length+1 := by
  have h := walk_of_chain G a (t++[a]) hc
  have hlast : (a::(t++[a])).getLast (by simp) = a :=
    List.getLast_concat (l := a::t) (a := a)
  rw [hlast] at h
  obtain ⟨p,hs,hp⟩ := h
  have ht : p.support.tail.Nodup := by
    rw [hs,List.tail_cons]
    exact nodup_snoc (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn).1
  have hL : p.length = t.length+1 := by simpa using hp
  refine ⟨p,SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩, hL⟩
  rw [SimpleGraph.Walk.isPath_def]
  cases p with
  | nil => simp at hL
  | cons h q =>
    rw [SimpleGraph.Walk.tail_cons]
    simpa using ht

def zigList (u v : V → W) : List V → List W
  | [] => []
  | [a] => [u a]
  | a::b::t => u a :: v a :: zigList u v (b::t)

theorem zigList_mem (u v : V → W) (x : W) :
    ∀ s, x ∈ zigList u v s → ∃ a ∈ s, x = u a ∨ x = v a
  | [], h => by simp [zigList] at h
  | [a], h => by
    have hh : x = u a := by simpa [zigList] using h
    exact ⟨a,by simp,Or.inl hh⟩
  | a::b::t, h => by
    simp only [zigList, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨a,by simp,Or.inl h⟩
    · exact ⟨a,by simp,Or.inr h⟩
    · obtain ⟨c,hc,hx⟩ := zigList_mem u v x (b::t) h
      exact ⟨c,List.mem_cons_of_mem _ hc,hx⟩

theorem zigList_head (u v : V → W) (a : V) (t : List V) :
    (zigList u v (a::t)).head? = some (u a) := by
  cases t <;> simp [zigList]

theorem zigList_length (u v : V → W) :
    ∀ a (t : List V), (zigList u v (a::t)).length = 2*t.length+1
  | _, [] => by simp [zigList]
  | a, b::t => by
    simp only [zigList,List.length_cons,zigList_length u v b t]
    omega

theorem zigList_last (u v : V → W) :
    ∀ a (t : List V), (zigList u v (a::t)).getLast? = some (u ((a::t).getLast (by simp)))
  | _, [] => by simp [zigList]
  | a, b::t => by
    have hn : zigList u v (b::t) ≠ [] := by
      intro he
      have hh := zigList_head u v b t
      rw [he] at hh
      simp at hh
    simp [zigList, List.getLast?_cons, List.getLast_cons, zigList_last u v b t]

theorem zigList_nodup (u v : V → W)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ a b, u a ≠ v b) :
    ∀ s : List V, s.Nodup → (zigList u v s).Nodup
  | [], _ => by simp [zigList]
  | [a], _ => by simp [zigList]
  | a::b::t, hn => by
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have hno (x : W) (hx : x = u a ∨ x = v a) : x ∉ zigList u v (b::t) := by
      intro hm
      obtain ⟨c,hc,he⟩ := zigList_mem u v x _ hm
      rcases hx with rfl | rfl <;> rcases he with he | he
      · exact ha (hu he ▸ hc)
      · exact hd a c he
      · exact hd c a he.symm
      · exact ha (hv he ▸ hc)
    exact List.nodup_cons.mpr
      ⟨by simp [hd a a,hno _ (Or.inl rfl)],
        List.nodup_cons.mpr ⟨hno _ (Or.inr rfl),zigList_nodup u v hu hv hd (b::t) ht⟩⟩

theorem zigList_chain (G : SimpleGraph W) (u v : V → W) (hm : ∀ a, G.Adj (u a) (v a)) :
    ∀ s, s.IsChain (fun a b ↦ G.Adj (v a) (u b)) →
      (zigList u v s).IsChain G.Adj
  | [], _ => by simp [zigList]
  | [a], _ => by simp [zigList]
  | a::b::t, hc => by
    obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp hc
    have hh := zigList_head u v b t
    have hz := zigList_chain G u v hm (b::t) ht
    cases he : zigList u v (b::t) with
    | nil => simp [he] at hh
    | cons c d =>
      have hcu : c = u b := by simpa [he] using hh
      subst c
      rw [zigList,he]
      exact List.isChain_cons_cons.mpr ⟨hm a,List.isChain_cons_cons.mpr
        ⟨hab,he ▸ hz⟩⟩

/-- If both sides of a strong matching have no internal connectors and
a hub sees the first side, an exact even cycle follows. This is the
final (bipartite) case in the published matching-cap argument. -/
theorem cycle_of_semicomplete_spokes (G : SimpleGraph W) (u v : V → W)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ a b, u a ≠ v b) (hm : ∀ a, G.Adj (u a) (v a))
    (hc : ∀ a b, a ≠ b → G.Adj (v a) (u b) ∨ G.Adj (v b) (u a))
    (x : W) (hxU : ∀ a, x ≠ u a) (hxV : ∀ a, x ≠ v a)
    (hx : ∀ a, G.Adj x (u a)) (s : List V) (hn : s.Nodup)
    (hl : 2 ≤ s.length) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*s.length := by
  obtain ⟨t,hp,ht⟩ := semicomplete_chain _ hc s hn
  have htN : t.Nodup := hp.nodup_iff.mpr hn
  have hlen : t.length = s.length := hp.length_eq
  cases t with
  | nil => simp at hlen; omega
  | cons a l =>
    let z := zigList u v (a::l)
    have hnZ : z.Nodup := zigList_nodup u v hu hv hd _ htN
    have hxZ : x ∉ z := by
      intro he
      obtain ⟨i,_,hi⟩ := zigList_mem u v x _ he
      exact hi.elim (hxU i) (hxV i)
    have hZ := zigList_chain G u v hm _ ht
    have hhead := zigList_head u v a l
    have hlast := zigList_last u v a l
    have hz : z.length = 2*l.length+1 := zigList_length u v a l
    have hstart : (x::z).IsChain G.Adj := by
      change z.head? = some (u a) at hhead
      change z.IsChain G.Adj at hZ
      cases hzz : z with
      | nil => simp
      | cons f rest =>
        have he : f = u a := by simpa [hzz] using hhead
        exact List.isChain_cons_cons.mpr ⟨he.symm ▸ hx a,hzz ▸ hZ⟩
    have hclosed : (x::(z++[x])).IsChain G.Adj := by
      change ((x::z)++[x]).IsChain G.Adj
      apply List.IsChain.append hstart (by simp)
      change z.getLast? = _ at hlast
      rw [List.getLast?_cons, hlast]
      simpa using (hx ((a::l).getLast (by simp))).symm
    obtain ⟨p,hp,hL⟩ := actual_cycle_of_closed_chain G x z
      (List.nodup_cons.mpr ⟨hxZ,hnZ⟩) hclosed (by simp only [List.length_cons] at hlen; omega)
    exact ⟨p,hp,by simp only [List.length_cons] at hlen; omega⟩

#print axioms semicomplete_chain
#print axioms actual_cycle_of_closed_chain
#print axioms cycle_of_semicomplete_spokes
end StrongCliqueWeighted
