import MathProofs.HasseJump.BagLeafLayoutHost

/-! # Two adjacent connected sets competing for a clique

A connected set outside a clique can touch at most k members at width k.
Two disjoint adjacent connected sets can each touch k members only if
the union of those contacts still has size k. Contracting one set then
leaves the other touching a clique of size k+1.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {A B Q C D : Area n}
  {x y : Fin n}

def CompleteSet (G : Fin n → Fin n → Bool) (Q : Area n) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → G i j = true

def Contacts (G : Fin n → Fin n → Bool) (C Q : Area n) : Prop :=
  ∀ v ∈ Q, ∃ i ∈ C, G i v = true

theorem contact_bound (w : TreewidthLE (fun u v => G u v = true) k)
    (cl : CompleteSet G Q) (con : ConnectedSet (fun u v => G u v = true) C)
    (ne : C.Nonempty) (off : Disjoint C Q) (touch : Contacts G C Q) : Q.card ≤ k := by
  obtain ⟨T⟩ := w
  have pairs : Exact.Completion.CliqueOn (Profile.together T) Q := by
    intro i mi j mj
    by_cases eq : i = j
    · subst j
      exact ⟨T.home i,T.occurs i,T.occurs i⟩
    exact T.edge _ _ (cl i mi j mj eq)
  obtain ⟨z,mz,more⟩ := Profile.pivot T con ne pairs touch
  have size := Profile.clique_bound T more
  rw [card_insert_of_notMem (disjoint_left.mp off mz)] at size
  omega

theorem join_connected (left : ConnectedSet (fun i j => G i j = true) C)
    (right : ConnectedSet (fun i j => G i j = true) D)
    (mx : x ∈ C) (my : y ∈ D) (e : G x y = true) :
    ConnectedSet (fun i j => G i j = true) (C ∪ D) := by
  intro P start closed i mi
  obtain ⟨z,mz,pz⟩ := start
  have l (a : Fin n) (ma : a ∈ C) (pa : P a) : ∀ b ∈ C, P b :=
    left P ⟨a,ma,pa⟩ (fun u mu v mv => closed u (mem_union_left _ mu) v (mem_union_left _ mv))
  have r (a : Fin n) (ma : a ∈ D) (pa : P a) : ∀ b ∈ D, P b :=
    right P ⟨a,ma,pa⟩ (fun u mu v mv => closed u (mem_union_right _ mu) v (mem_union_right _ mv))
  have px : P x := by
    rcases mem_union.mp mz with h | h
    · exact l z h pz x mx
    exact closed y (mem_union_right _ my) x (mem_union_left _ mx) (r z h pz y my) (.inr e)
  have py := closed x (mem_union_left _ mx) y (mem_union_right _ my) px (.inl e)
  exact (mem_union.mp mi).elim (l x mx px i) (r y my py i)

/-- Collapse C to its member x, keeping all other names unchanged. -/
def pinch (C : Area n) (x i : Fin n) := if i ∈ C then x else i

theorem pinch_connected (con : ConnectedSet (fun i j => G i j = true) C) (mx : x ∈ C) :
    ConnectedFibres G (pinch C x) := by
  intro v
  by_cases eq : v = x
  · subst v
    have eq : univ.filter (fun i => pinch C x i = x) = C := by
      ext i
      by_cases m : i ∈ C
      · simp [pinch,m]
      have ne : i ≠ x := fun h => m (h.symm ▸ mx)
      simp [pinch,m,ne]
    rw [eq]
    exact con
  intro P start _ j mj
  obtain ⟨i,mi,pi⟩ := start
  have val (u : Fin n) (e : pinch C x u = v) : u = v := by
    unfold pinch at e
    split at e
    · exact (eq e.symm).elim
    exact e
  exact ((val i (mem_filter.mp mi).2).trans (val j (mem_filter.mp mj).2).symm) ▸ pi

theorem double_bound (sym : ∀ i j, G i j = G j i)
    (w : TreewidthLE (fun u v => G u v = true) k) (cl : CompleteSet G Q)
    (left : ConnectedSet (fun i j => G i j = true) C)
    (right : ConnectedSet (fun i j => G i j = true) D)
    (mx : x ∈ C) (my : y ∈ D) (e : G x y = true)
    (apart : Disjoint C D) (off : Disjoint (C ∪ D) Q)
    (tc : Contacts G C Q) (td : Contacts G D Q) : Q.card+1 ≤ k := by
  let f := pinch C x
  let J := fun u v => decide (∃ i j, f i = u ∧ f j = v ∧ G i j = true)
  let K := induced J univ
  have model : MinorMap G J univ f :=
    ⟨pinch_connected left mx,fun _ _ _ _ h => of_decide_eq_true h⟩
  have send (i : Fin n) (mi : i ∈ C) : f i = x := ite_eq_left mi
  have keep (i : Fin n) (mi : i ∈ D) : f i = i := ite_eq_right (disjoint_right.mp apart mi)
  have stay (i : Fin n) (mi : i ∈ Q) : f i = i :=
    ite_eq_right fun h => disjoint_left.mp off (mem_union_left _ h) mi
  have project {i j a b} (fi : f i = a) (fj : f j = b) (edge : G i j = true) : K a b = true :=
    induced_iff.mpr ⟨mem_univ _,mem_univ _,decide_eq_true ⟨i,j,fi,fj,edge⟩⟩
  have big : CompleteSet K (insert x Q) := by
    intro a ma b mb ne
    rcases mem_insert.mp ma with rfl | qa
    · obtain ⟨i,mi,ib⟩ := tc b ((mem_insert.mp mb).resolve_left ne.symm)
      exact project (send i mi) (stay b ((mem_insert.mp mb).resolve_left ne.symm)) ib
    rcases mem_insert.mp mb with rfl | qb
    · obtain ⟨j,mj,ja⟩ := tc a qa
      exact project (stay a qa) (send j mj) ((sym a j).trans ja)
    exact project (stay a qa) (stay b qb) (cl _ qa _ qb ne)
  have con : ConnectedSet (fun i j => K i j = true) D := by
    intro P start closed
    apply right P start
    intro i mi j mj pi e
    exact closed i mi j mj pi (e.imp (project (keep i mi) (keep j mj))
      (project (keep j mj) (keep i mi)))
  have border : Disjoint D (insert x Q) := by
    refine disjoint_left.mpr fun i mi h => ?_
    rcases mem_insert.mp h with rfl | q
    · exact disjoint_left.mp apart mx mi
    exact disjoint_left.mp off (mem_union_right _ mi) q
  have touch : Contacts K D (insert x Q) := by
    intro a ma
    rcases mem_insert.mp ma with rfl | qa
    · exact ⟨y,my,project (keep y my) (send _ mx) ((sym _ _).trans e)⟩
    obtain ⟨i,mi,ia⟩ := td a qa
    exact ⟨i,mi,project (keep i mi) (stay a qa) ia⟩
  have size := contact_bound (model.width sym w) big con ⟨y,my⟩ border touch
  rwa [card_insert_of_notMem (disjoint_left.mp off (mem_union_left _ mx))] at size

theorem contact_conflict (sym : ∀ i j, G i j = G j i)
    (w : TreewidthLE (fun u v => G u v = true) k) (cl : CompleteSet G (A ∪ B))
    (left : ConnectedSet (fun i j => G i j = true) C)
    (right : ConnectedSet (fun i j => G i j = true) D)
    (mx : x ∈ C) (my : y ∈ D) (e : G x y = true)
    (apart : Disjoint C D) (off : Disjoint (C ∪ D) (A ∪ B))
    (tc : Contacts G C A) (td : Contacts G D B) (a : k ≤ A.card) (b : k ≤ B.card) :
    False := by
  have both : Contacts G (C ∪ D) (A ∪ B) := by
    intro v mv
    rcases mem_union.mp mv with m | m
    · obtain ⟨i,mi,h⟩ := tc v m
      exact ⟨i,mem_union_left _ mi,h⟩
    obtain ⟨i,mi,h⟩ := td v m
    exact ⟨i,mem_union_right _ mi,h⟩
  have le := contact_bound w cl (join_connected left right mx my e)
    ⟨x,mem_union_left _ mx⟩ off both
  have ea : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (le.trans a)
  have eb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (le.trans b)
  have bad := double_bound sym w cl left right mx my e apart off
    (fun v mv => tc v (ea.symm ▸ mv)) (fun v mv => td v (eb.symm ▸ mv))
  rw [← ea] at bad
  omega

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
