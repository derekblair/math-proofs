import MathProofs.HasseJump.BagDetourSearchPathCuts

/-! # Adjacency through a prescribed interior

Endpoints do not have to belong to the interior. Even a link from a
vertex to itself requires a nonempty walk. A direct edge needs no
interior vertex. This convention also applies to the executable test.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ}

def Link (G : Fin n → Fin n → Bool) (I : Area n) (x y : Fin n) : Prop :=
  ∃ l, Route G y x l ∧ ∀ z ∈ l, z ∈ I

variable {G : Fin n → Fin n → Bool} {I J R : Area n} {x y v : Fin n}

theorem Link.edge (e : G x y = true) : Link G I x y :=
  ⟨[],.edge e,by simp⟩

theorem Link.mono (h : Link G I x y) (sub : I ⊆ J) : Link G J x y := by
  obtain ⟨l,r,ok⟩ := h
  exact ⟨l,r,fun z hz => sub (ok z hz)⟩

theorem Link.prepend (e : G x v = true) (h : Link G I v y) (mem : v ∈ I) :
    Link G I x y := by
  obtain ⟨l,r,ok⟩ := h
  exact ⟨v :: l,.step e r,List.forall_mem_cons.mpr ⟨mem,ok⟩⟩

theorem Link.trans (h : Link G I x v) (g : Link G I v y) (mem : v ∈ I) :
    Link G I x y := by
  obtain ⟨l,r,ok⟩ := h
  induction r with
  | edge e => exact Link.prepend e g mem
  | step e _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact Link.prepend e (ih b) a

theorem Link.flip (h : Link G I x y) (sym : ∀ u v, G u v = G v u) :
    Link G I y x := by
  obtain ⟨l,r,ok⟩ := h
  induction r with
  | edge e => exact .edge ((sym _ _).trans e)
  | step e _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact (ih b).trans (.edge ((sym _ _).trans e)) a

theorem link_iff : Link G I x y ↔ ¬ Separates (paths G x y) (univ \ I) := by
  constructor
  · rintro ⟨l,r,ok⟩ cut
    obtain ⟨P,path,_,sub⟩ := r.trim
    obtain ⟨z,mz,out⟩ := cut P path
    exact (mem_sdiff.mp out).2 (ok z (List.mem_toFinset.mp (sub mz)))
  intro no
  by_contra missing
  refine no fun P valid => ?_
  obtain ⟨l,r,_,_,_,rfl⟩ := valid
  by_contra noHit
  refine missing ⟨l,r,fun z hz => ?_⟩
  by_contra outside
  exact noHit ⟨z,List.mem_toFinset.mpr hz,mem_sdiff.mpr ⟨mem_univ _,outside⟩⟩

def linkBit (G : Fin n → Fin n → Bool) (I : Area n) (x y : Fin n) :=
  !(disconnected G x y (univ \ I))

theorem linkBit_iff : linkBit G I x y = true ↔ Link G I x y := by
  rw [link_iff,← disconnected_iff,linkBit]
  cases disconnected G x y (univ \ I) <;> simp

/-- Repeated visits to the extra vertex cause no difficulty. Use the
prefix up to its first occurrence and the suffix after its last. -/
theorem Link.insert_cases (h : Link G (insert v I) x y) :
    Link G I x y ∨ (Link G I x v ∧ Link G I v y) := by
  obtain ⟨l,r,ok⟩ := h
  induction r with
  | edge e => exact .inl (.edge e)
  | @step a b bs e _ ih =>
    obtain ⟨mb,tail⟩ := List.forall_mem_cons.mp ok
    rcases mem_insert.mp mb with eq | old
    · subst b
      exact .inr ⟨.edge e,(ih tail).elim id And.right⟩
    rcases ih tail with direct | via
    · exact .inl (Link.prepend e direct old)
    exact .inr ⟨Link.prepend e via.1 old,via.2⟩

theorem Link.split (h : Link G (insert v I) x y) (miss : ¬ Link G I x y) :
    Link G I x v ∧ Link G I v y :=
  h.insert_cases.resolve_left miss

theorem Link.exit (h : Link G (I ∪ R) v y) (mem : y ∈ R) :
    ∃ z ∈ R, Link G I v z := by
  obtain ⟨l,r,ok⟩ := h
  induction r with
  | edge e => exact ⟨y,mem,.edge e⟩
  | step e _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    rcases mem_union.mp a with old | found
    · obtain ⟨z,mz,g⟩ := ih b
      exact ⟨z,mz,Link.prepend e g old⟩
    exact ⟨_,found,.edge e⟩

end HasseJump.Frontier.Detour
