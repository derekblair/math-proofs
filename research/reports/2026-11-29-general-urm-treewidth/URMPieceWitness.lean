import URMSlotLift

namespace URMForestLift.Reduction.Piece

variable {I V W R : Type} [LinearOrder W]

/-- Work on active vertices and active-induced occurrences. All pieces use
the same ambient names, ranks and score assignment after alignment. -/
structure Data (I V W R : Type) where
  ends : I → V × V
  weight : I → W
  selected : W → Prop
  rank : V → R

variable (d : Data I V W R)

def Touch (i : I) (x : V) := (d.ends i).1 = x ∨ (d.ends i).2 = x

def Uses (a : Set I) (x : V) := ∃ i ∈ a, d.selected (d.weight i) ∧ Touch d i x

def Inside (a : Set I) (X : Set V) := ∀ i ∈ a, ∀ x, Touch d i x → x ∈ X

structure Fits (a : Set I) (X B : Set V) : Prop where
  rank : ∀ i ∈ a, d.selected (d.weight i) → d.rank (d.ends i).1 = d.rank (d.ends i).2
  unique : ∀ x i, i ∈ a → d.selected (d.weight i) → Touch d i x →
    ∀ j, j ∈ a → d.selected (d.weight j) → Touch d j x → i = j
  cover : ∀ x ∈ X, x ∉ B → Uses d a x

def Safe (a : Set I) (s : I → Prop) := ∀ i ∈ a, d.selected (d.weight i) → s i

def Witness (a : Set I) (X B : Set V) (s : I → Prop) := Fits d a X B ∧ Safe d a s

variable {a c : Set I} {X Y B : Set V} {s t u : I → Prop}

/-- A successful parent run certifies every child run, including ties. -/
theorem childSafe (sub : a ⊆ c) (child : On d.ends d.weight a s)
    (parent : On d.ends d.weight c t) (safe : Safe d c t) : Safe d a s := by
  intro i hi sel
  by_contra lost
  let f : a → c := fun j => ⟨j.val,sub j.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : c => z.val) h)
  obtain ⟨j,hj,eq⟩ := lostClass ((on_iff child.sub).mp child)
    ((on_iff parent.sub).mp parent) (f := f) (g := id) (fun _ => .inl rfl) inj
    strictMono_id (fun _ => rfl) ⟨i,hi⟩ lost
  change d.weight j.val = d.weight i at eq
  exact hj (safe j.val j.property (eq.symm ▸ sel))

omit [LinearOrder W] in
theorem introduceVertex (x : V) (fresh : x ∉ X) (inside : Inside d a X) :
    Witness d a (insert x X) (insert x B) s ↔ Witness d a X B s ∧ ¬ Uses d a x := by
  have free : ¬ Uses d a x := by
    rintro ⟨i,hi,_,h⟩
    exact fresh (inside i hi x h)
  constructor
  · rintro ⟨m,h⟩
    refine ⟨⟨⟨m.rank,m.unique,?_⟩,h⟩,free⟩
    intro y hy nb
    exact m.cover y (Set.mem_insert_of_mem _ hy)
      (by simp only [Set.mem_insert_iff]; grind)
  · rintro ⟨⟨m,h⟩,_⟩
    refine ⟨⟨m.rank,m.unique,?_⟩,h⟩
    intro y hy nb
    simp only [Set.mem_insert_iff] at hy nb
    exact m.cover y (by grind) (by grind)

omit [LinearOrder W] in
theorem forget (x : V) (hx : x ∈ X) :
    Witness d a X (B \ {x}) s ↔ Witness d a X B s ∧ Uses d a x := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨⟨m.rank,m.unique,fun y hy nb => m.cover y hy (fun z => nb z.1)⟩,h⟩,
      m.cover x hx (by simp)⟩
  · rintro ⟨⟨m,h⟩,used⟩
    refine ⟨⟨m.rank,m.unique,?_⟩,h⟩
    intro y hy nb
    by_cases eq : y = x
    · exact eq.symm ▸ used
    exact m.cover y hy (fun by' => nb ⟨by',eq⟩)

theorem join (left : Inside d a X) (right : Inside d c Y)
    (sep : ∀ x ∈ X, x ∈ Y → x ∈ B) (dis : Disjoint a c)
    (ga : On d.ends d.weight a s) (gc : On d.ends d.weight c t)
    (gp : On d.ends d.weight (a ∪ c : Set I) u) :
    Witness d (a ∪ c) (X ∪ Y) B u ↔
      Witness d a X B s ∧ Witness d c Y B t ∧
      (∀ x ∈ B, Uses d a x → ¬ Uses d c x) ∧ Safe d (a ∪ c) u := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨⟨⟨fun i hi => m.rank i (.inl hi),
      fun x i hi si ti j hj => m.unique x i (.inl hi) si ti j (.inl hj),?_⟩,
      childSafe d Set.subset_union_left ga gp h⟩,
      ⟨⟨fun i hi => m.rank i (.inr hi),
      fun x i hi si ti j hj => m.unique x i (.inr hi) si ti j (.inr hj),?_⟩,
      childSafe d Set.subset_union_right gc gp h⟩,?_,h⟩
    · intro x hx nb
      obtain ⟨i,hi,si,ti⟩ := m.cover x (.inl hx) nb
      exact ⟨i,(show i ∈ a ∨ i ∈ c from hi).resolve_right (fun hc => nb (sep x hx (right i hc x ti))),si,ti⟩
    · intro x hx nb
      obtain ⟨i,hi,si,ti⟩ := m.cover x (.inr hx) nb
      exact ⟨i,(show i ∈ a ∨ i ∈ c from hi).resolve_left (fun ha => nb (sep x (left i ha x ti) hx)),si,ti⟩
    · rintro x _ ⟨i,hi,si,ti⟩ ⟨j,hj,sj,tj⟩
      have eq := m.unique x i (.inl hi) si ti j (.inr hj) sj tj
      exact Set.disjoint_left.mp dis hi (eq.symm ▸ hj)
  · rintro ⟨⟨l,_⟩,⟨r,_⟩,compat,h⟩
    refine ⟨⟨?_,?_,?_⟩,h⟩
    · rintro i (hi|hi)
      · exact l.rank i hi
      · exact r.rank i hi
    · rintro x i (hi|hi) si ti j (hj|hj) sj tj
      · exact l.unique x i hi si ti j hj sj tj
      · exact (compat x (sep x (left i hi x ti) (right j hj x tj))
          ⟨i,hi,si,ti⟩ ⟨j,hj,sj,tj⟩).elim
      · exact (compat x (sep x (left j hj x tj) (right i hi x ti))
          ⟨j,hj,sj,tj⟩ ⟨i,hi,si,ti⟩).elim
      · exact r.unique x i hi si ti j hj sj tj
    · rintro x (hx|hx) nb
      · obtain ⟨i,hi,p⟩ := l.cover x hx nb
        exact ⟨i,.inl hi,p⟩
      · obtain ⟨i,hi,p⟩ := r.cover x hx nb
        exact ⟨i,.inr hi,p⟩

theorem introduceEdge (i : I) (fresh : i ∉ a) (bag : ∀ x, Touch d i x → x ∈ B)
    (ga : On d.ends d.weight a s) (gp : On d.ends d.weight (insert i a : Set I) u) :
    Witness d (insert i a) X B u ↔ Witness d a X B s ∧
      (d.selected (d.weight i) → d.rank (d.ends i).1 = d.rank (d.ends i).2 ∧
        ∀ x, Touch d i x → ¬ Uses d a x) ∧ Safe d (insert i a) u := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨⟨⟨fun j hj => m.rank j (.inr hj),
      fun x j hj sj tj k hk => m.unique x j (.inr hj) sj tj k (.inr hk),?_⟩,
      childSafe d (Set.subset_insert i a) ga gp h⟩,?_,h⟩
    · intro x hx nb
      obtain ⟨j,hj,sj,tj⟩ := m.cover x hx nb
      exact ⟨j,(Set.mem_insert_iff.mp hj).resolve_left
        (fun eq => nb (bag x (eq ▸ tj))),sj,tj⟩
    · intro si
      refine ⟨m.rank i (.inl rfl) si,?_⟩
      rintro x ti ⟨j,hj,sj,tj⟩
      have eq := m.unique x i (.inl rfl) si ti j (.inr hj) sj tj
      exact fresh (eq.symm ▸ hj)
  · rintro ⟨⟨m,_⟩,ok,h⟩
    refine ⟨⟨?_,?_,?_⟩,h⟩
    · intro j hj sj
      rcases Set.mem_insert_iff.mp hj with rfl|ha
      · exact (ok sj).1
      · exact m.rank j ha sj
    · intro x j hj sj tj k hk sk tk
      rcases Set.mem_insert_iff.mp hj with e|ha <;>
        rcases Set.mem_insert_iff.mp hk with f|hb
      · exact e.trans f.symm
      · subst j; exact ((ok sj).2 x tj ⟨k,hb,sk,tk⟩).elim
      · subst k; exact ((ok sk).2 x tk ⟨j,ha,sj,tj⟩).elim
      · exact m.unique x j ha sj tj k hb sk tk
    · intro x hx nb
      obtain ⟨j,hj,p⟩ := m.cover x hx nb
      exact ⟨j,.inr hj,p⟩

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.childSafe
#print axioms URMForestLift.Reduction.Piece.introduceVertex
#print axioms URMForestLift.Reduction.Piece.forget
#print axioms URMForestLift.Reduction.Piece.join
#print axioms URMForestLift.Reduction.Piece.introduceEdge
