import Std

theorem filter_or_count_le (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at * <;> omega

def edgeUnion (edges : List β) (cross : β → α → Bool) (h : α) : Bool :=
  edges.any (fun e => cross e h)

theorem edgeUnion_count_le (hs : List α) (edges : List β)
    (cross : β → α → Bool) :
    (hs.filter (edgeUnion edges cross)).length ≤
      (edges.map (fun e => (hs.filter (cross e)).length)).sum := by
  induction edges with
  | nil => simp [edgeUnion]
  | cons e es ih =>
    simp only [edgeUnion, List.any_cons, List.map_cons, List.sum_cons] at *
    exact Nat.le_trans (filter_or_count_le hs (cross e) (fun h => es.any (fun e => cross e h)))
      (Nat.add_le_add_left ih _)

theorem edge_sum_le (hs : List α) (edges : List β) (cross : β → α → Bool)
    (b : Nat) (bound : ∀ e ∈ edges, (hs.filter (cross e)).length ≤ b) :
    (edges.map (fun e => (hs.filter (cross e)).length)).sum ≤ edges.length * b := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have he := bound e (by simp)
    have hrs : ∀ e ∈ es, (hs.filter (cross e)).length ≤ b := by
      intro a ha
      exact bound a (by simp [ha])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h := Nat.add_le_add he (ih hrs)
    simpa [Nat.add_comm] using h

theorem segment_conflict_count_le (hs : List α) (edges : List β) (cross : β → α → Bool)
    (b : Nat) (bound : ∀ e ∈ edges, (hs.filter (cross e)).length ≤ b) :
    (hs.filter (edgeUnion edges cross)).length ≤ edges.length * b :=
  Nat.le_trans (edgeUnion_count_le hs edges cross) (edge_sum_le hs edges cross b bound)

#print axioms segment_conflict_count_le

def simplexEdges : List β → List (β × β)
  | [] => []
  | a :: xs => xs.map (fun b => (a,b)) ++ simplexEdges xs

def opposed (f : β → Int) (e : β × β) : Prop :=
  (0 < f e.1 ∧ f e.2 < 0) ∨ (f e.1 < 0 ∧ 0 < f e.2)

theorem simplex_opposed_edge (vs : List β) (f : β → Int)
    (pos : ∃ v ∈ vs, 0 < f v) (neg : ∃ w ∈ vs, f w < 0) :
    ∃ e ∈ simplexEdges vs, opposed f e := by
  induction vs with
  | nil => simp at pos
  | cons a xs ih =>
    obtain ⟨v, hv, hvp⟩ := pos
    obtain ⟨w, hw, hwn⟩ := neg
    simp only [List.mem_cons] at hv hw
    rcases hv with rfl | hv <;> rcases hw with rfl | hw
    · omega
    · exact ⟨(v,w), by simp [simplexEdges, hw], Or.inl ⟨hvp,hwn⟩⟩
    · exact ⟨(w,v), by simp [simplexEdges, hv], Or.inr ⟨hwn,hvp⟩⟩
    · obtain ⟨e, he, hb⟩ := ih ⟨v,hv,hvp⟩ ⟨w,hw,hwn⟩
      exact ⟨e, by simp [simplexEdges, he], hb⟩

#print axioms simplex_opposed_edge
