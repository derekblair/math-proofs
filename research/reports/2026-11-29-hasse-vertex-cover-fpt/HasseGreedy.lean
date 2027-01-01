import HasseInput

/-! Greedily take both endpoints of a still-uncovered Hasse
edge. Each addition consumes a new member of every vertex cover. -/
namespace HasseCounting
open HasseVertexCoverFPT

variable {V : Type} [DecidableEq V]

def addPair (p : V × V) (s : Finset V) :=
  if p.1 ∈ s ∨ p.2 ∈ s then s else insert p.1 (insert p.2 s)

def scanEdges (l : List (V × V)) := l.foldr addPair ∅

theorem scan_hits {l : List (V × V)} {e : V × V} (h : e ∈ l) :
    e.1 ∈ scanEdges l ∨ e.2 ∈ scanEdges l := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    change e.1 ∈ addPair p (scanEdges l) ∨ e.2 ∈ addPair p (scanEdges l)
    rcases List.mem_cons.mp h with rfl | h
    · unfold addPair
      split
      · assumption
      · exact .inl (Finset.mem_insert_self ..)
    · have b : scanEdges l ⊆ addPair p (scanEdges l) := by
        unfold addPair
        split
        · exact Finset.Subset.refl _
        · exact (Finset.subset_insert ..).trans (Finset.subset_insert ..)
      exact (ih h).imp (@b _) (@b _)

theorem paid {H s : Finset V} {p : V × V}
    (hit : p.1 ∈ H ∨ p.2 ∈ H) (h : s.card ≤ 2*(s ∩ H).card) :
    (addPair p s).card ≤ 2*(addPair p s ∩ H).card := by
  unfold addPair
  split
  · exact h
  next miss =>
    have sub : s ∩ H ⊆ insert p.1 (insert p.2 s) ∩ H := by
      intro i hi
      simp only [Finset.mem_inter,Finset.mem_insert] at hi ⊢
      exact ⟨.inr (.inr hi.1),hi.2⟩
    have grow : (s ∩ H).card < (insert p.1 (insert p.2 s) ∩ H).card := by
      apply Finset.card_lt_card
      refine ⟨sub,?_⟩
      intro back
      rcases hit with a | b
      · exact miss (.inl (Finset.mem_inter.mp (back (Finset.mem_inter.mpr ⟨by simp,a⟩))).1)
      · exact miss (.inr (Finset.mem_inter.mp (back (Finset.mem_inter.mpr ⟨by simp,b⟩))).1)
    have := Finset.card_insert_le p.1 (insert p.2 s)
    have := Finset.card_insert_le p.2 s
    omega

theorem scan_cost (H : Finset V) (l : List (V × V))
    (hit : ∀ p ∈ l, p.1 ∈ H ∨ p.2 ∈ H) :
    (scanEdges l).card ≤ 2*(scanEdges l ∩ H).card := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    exact paid (hit p List.mem_cons_self) (ih (fun q h => hit q (List.mem_cons_of_mem _ h)))

def edgeList (I : Input) : List (Fin I.n × Fin I.n) :=
  ((List.finRange I.n).product (List.finRange I.n)).filter fun p =>
    I.ltTable p.1 p.2 &&
      !(List.finRange I.n).any (fun v => I.ltTable p.1 v && I.ltTable v p.2)

theorem edge_list (I : Input) (p : Fin I.n × Fin I.n) :
    p ∈ edgeList I ↔ hasse I p.1 p.2 := by
  obtain ⟨x,y⟩ := p
  simp [edgeList,hasse]

def selected (I : Input) := scanEdges (edgeList I)

theorem selected_cover (I : Input) : cover I (selected I) :=
  fun i j e => scan_hits ((edge_list I (i,j)).mpr e)

theorem selected_le {I : Input} {k : ℕ} (h : hasCoverAtMost I k) : (selected I).card ≤ 2*k := by
  obtain ⟨H,hH,m⟩ := h
  have a := scan_cost H (edgeList I) fun p g => hH _ _ ((edge_list I p).mp g)
  exact a.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card Finset.inter_subset_right).trans m))

def chosen (I : Input) := (selected I).map (labels I).toEmbedding

theorem chosen_cover (I : Input) :
    ∀ ⦃a b : Vertex I⦄, a ⋖ b → a ∈ chosen I ∨ b ∈ chosen I := by
  intro a b e
  exact (selected_cover I _ _ ((edge_iff a b).mp e)).imp
    (fun h => Finset.mem_map.mpr ⟨a.id,h,rfl⟩) (fun h => Finset.mem_map.mpr ⟨b.id,h,rfl⟩)

theorem chosen_le {I : Input} {k : ℕ} (h : hasCoverAtMost I k) : (chosen I).card ≤ 2*k :=
  (Finset.card_map ..).le.trans (selected_le h)

end HasseCounting
