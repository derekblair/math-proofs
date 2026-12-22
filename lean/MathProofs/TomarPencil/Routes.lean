import MathProofs.TomarPencil.Reindex

/-! Two levels of witnesses. Transfer whole lists of panels to one of
the representative edge partitions. For each representative transfer
each triple of panels to the atlas. -/
namespace TomarPencil.Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}

def HasChart (B : Board P L) (cs : Atlas) :=
  ∃ G, cs.Contains G ∧ Nonempty (B.Naming G)

def Reaches (cs : Atlas) (B : Board P L) (b : Box) : Prop :=
  ∀ r : Picture, (∀ p, r p ∈ b p) → B.Naming (picture r) → HasChart B cs

def triples (b : Box) : List Picture :=
  (b 0).flatMap fun x => (b 1).flatMap fun y => (b 2).map fun z => three x y z

theorem triple_mem {r : Picture} {b : Box} (h : ∀ p, r p ∈ b p) : r ∈ triples b := by
  refine List.mem_flatMap.mpr ⟨_,h 0,List.mem_flatMap.mpr ⟨_,h 1,
    List.mem_map.mpr ⟨_,h 2,?_⟩⟩⟩
  funext p
  fin_cases p <;> rfl

/-- Check a witness for every item of a list in order. -/
def along {α β : Type} (v : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => v x y && along v xs ys

theorem along_mem {α β : Type} {v : α → β → Bool} {xs : List α} {ys : List β} {x : α}
    (t : along v xs ys = true) (h : x ∈ xs) : ∃ y, v x y = true := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a l ih =>
    cases ys with
    | nil => contradiction
    | cons b k =>
      rw [along,Bool.and_eq_true] at t
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨b,t.1⟩
      exact ih t.2 m

def every (f : Fin 3 → Bool) := f 0 && f 1 && f 2

theorem every_eq {f : Fin 3 → Bool} (h : every f = true) (p : Fin 3) : f p = true := by
  simp only [every,Bool.and_eq_true] at h
  fin_cases p
  · exact h.1.1
  · exact h.1.2
  exact h.2

structure Route where
  index : ℕ
  warp : Warp
  moves : Picture

noncomputable def matchChart (cs : Atlas) (r : Picture) (w : Route) :=
  match cs[w.index]? with
  | none => false
  | some (G,_) =>
    decide (swaps w.warp.zeros) && every fun p =>
      w.warp.changeGrid p (w.moves p) (r (w.warp.packet p)) == (G.atPacket p).cells

omit [DecidableEq P] [DecidableEq L] in
theorem from_chart {cs : Atlas} {r : Picture} {w : Route} (N : B.Naming (picture r))
    (t : matchChart cs r w = true) : HasChart B cs := by
  unfold matchChart at t
  split at t
  · contradiction
  rename_i G dirs k
  rw [Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨G,⟨dirs,List.mem_of_getElem? k⟩,N.reindex _ t.1 w.moves
    (fun p => eq_of_beq (every_eq t.2 p))⟩

omit [DecidableEq P] [DecidableEq L] in
theorem direct {cs : Atlas} {b : Box} {w : List Route}
    (t : along (matchChart cs) (triples b) w = true) : Reaches cs B b := by
  intro r v N
  obtain ⟨_,k⟩ := along_mem t (triple_mem v)
  exact from_chart N k

structure Bridge where
  index : ℕ
  warp : Warp
  moves : Fin 3 → List ℕ

noncomputable def connects (bs : List Box) (b : Box) (w : Bridge) :=
  match bs[w.index]? with
  | none => false
  | some d =>
    decide (swaps w.warp.zeros) && every fun p =>
      along (fun m n => (d p).contains (w.warp.changeGrid p n m))
        (b (w.warp.packet p)) (w.moves p)

def Reached (cs : Atlas) (B : Board P L) (bs : List Box) :=
  ∀ b ∈ bs, Reaches cs B b

omit [DecidableEq P] [DecidableEq L] in
theorem through_bridge {cs : Atlas} {bs : List Box} {b : Box} {w : Bridge}
    (h : Reached cs B bs) (t : connects bs b w = true) : Reaches cs B b := by
  unfold connects at t
  split at t
  · contradiction
  rename_i d k
  rw [Bool.and_eq_true,decide_eq_true_eq] at t
  intro r hr N
  choose f hf using fun p => along_mem (every_eq t.2 p) (hr (w.warp.packet p))
  let s (p) := w.warp.changeGrid p (f p) (r (w.warp.packet p))
  have v (p) : s p ∈ d p := List.contains_iff_mem.mp (hf p)
  obtain ⟨M⟩ := N.reindex w.warp t.1 f (G := picture s) (fun p => by rw [panel_at]; rfl)
  exact h d (List.mem_of_getElem? k) s v M

omit [DecidableEq P] [DecidableEq L] in
theorem Reached.append {a b : List Box} {cs : Atlas} (h : Reached cs B a) (k : Reached cs B b) :
    Reached cs B (a ++ b) :=
  fun _ i => (List.mem_append.mp i).elim (h _) (k _)

end TomarPencil.Tiles
