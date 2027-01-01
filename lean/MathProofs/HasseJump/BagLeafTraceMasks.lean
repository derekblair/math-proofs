import MathProofs.HasseJump.BagLeafTraceLabels

/-! # Mask, productivity and crossing tests on lists of vertex numbers

A mask is supplied in increasing order. Temporary unions may repeat
numbers, so equality of sets uses both inclusions.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Finset
open Transfer (pts_member)

abbrev Mask := List ℕ
abbrev Arcs := List (ℕ × ℕ)

variable {n : ℕ} {A B C : Area n}

def names (A : Area n) : Mask := (A.sort (· ≤ ·)).map Fin.val

theorem names_length (A : Area n) : (names A).length = A.card := by
  simp [names]

theorem mem_names {x : Fin n} : x.val ∈ names A ↔ x ∈ A := by
  simp [names,Fin.val_inj]

theorem names_inj : names A = names B ↔ A = B := by
  refine ⟨fun h => ?_,congrArg names⟩
  ext x
  rw [← mem_names,h,mem_names]

def sub (s t : Mask) := s.all fun i => decide (i ∈ t)
def both (s t : Mask) := s.filter fun i => decide (i ∈ t)
def agree (s t : Mask) := sub s t && sub t s

/-- This relation also describes the temporary, possibly duplicated lists. -/
def Lists (s : Mask) (A : Area n) := ∀ i, i ∈ s ↔ ∃ x ∈ A, x.val = i

theorem lists_names (A : Area n) : Lists (names A) A := by
  intro i
  simp [names]

variable {s t : Mask}

theorem Lists.append (p : Lists s A) (q : Lists t B) : Lists (s ++ t) (A ∪ B) := by
  intro i
  simp only [List.mem_append,p i,q i,mem_union]
  grind

theorem Lists.both (p : Lists s A) (q : Lists t B) : Lists (both s t) (A ∩ B) := by
  intro i
  simp only [Local.both,List.mem_filter,decide_eq_true_eq,p i,q i,mem_inter]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,y,k,e⟩
    obtain rfl := Fin.ext e
    exact ⟨_,⟨m,k⟩,rfl⟩
  rintro ⟨x,⟨m,k⟩,rfl⟩
  exact ⟨⟨x,m,rfl⟩,x,k,rfl⟩

theorem Lists.sub (p : Lists s A) (q : Lists t B) : sub s t = true ↔ A ⊆ B := by
  rw [Local.sub,List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h x m
    obtain ⟨y,k,e⟩ := (q _).mp (h x.val ((p _).mpr ⟨x,m,rfl⟩))
    exact Fin.ext e ▸ k
  intro h i m
  obtain ⟨x,k,rfl⟩ := (p i).mp m
  exact (q _).mpr ⟨_,h k,rfl⟩

theorem Lists.agree (p : Lists s A) (q : Lists t B) : agree s t = true ↔ A = B := by
  rw [Local.agree,Bool.and_eq_true,p.sub q,q.sub p]
  exact le_antisymm_iff.symm

def arcs (G : Fin n → Fin n → Bool) : Arcs :=
  (((List.finRange n) ×ˢ (List.finRange n)).filter fun e => G e.1 e.2).map
    fun e => (e.1.val,e.2.val)

def edge (E : Arcs) (i j : ℕ) :=
  E.any fun e => decide (e.1 = i) && decide (e.2 = j)

theorem edge_eq (G : Fin n → Fin n → Bool) (x y : Fin n) :
    edge (arcs G) x.val y.val = G x y := by
  apply Bool.eq_iff_iff.mpr
  simp [edge,arcs,Fin.val_inj]

def permits (E : Arcs) (Z B D V : Mask) :=
  sub (both B V) D && (V.all fun i =>
    decide (i ∈ B) || Z.all fun j => !(edge E i j) || decide (j ∈ V))

theorem permits_eq (G : Fin n → Fin n → Bool) (Z B D V : Area n) :
    permits (arcs G) (names Z) (names B) (names D) (names V) =
      allows G Z B (D,V) := by
  apply Bool.eq_iff_iff.mpr
  rw [permits,Bool.and_eq_true,((lists_names B).both (lists_names V)).sub (lists_names D),
    allows,decide_eq_true_eq]
  apply and_congr Iff.rfl
  simp only [List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro h i hi j hj e
    obtain ⟨m,off⟩ := mem_sdiff.mp hi
    have yes := (h i.val (mem_names.mpr m)).resolve_left (mt mem_names.mp off)
    have r := yes j.val (mem_names.mpr hj)
    rw [edge_eq,e] at r
    exact mem_names.mp (r.resolve_left (by decide))
  intro h i hi
  obtain ⟨x,m,rfl⟩ := (lists_names V i).mp hi
  by_cases on : x ∈ B
  · exact .inl (mem_names.mpr on)
  right
  intro j hj
  obtain ⟨y,k,rfl⟩ := (lists_names Z j).mp hj
  rw [edge_eq]
  by_cases e : G x y = true
  · exact .inr (mem_names.mpr (h x (mem_sdiff.mpr ⟨m,on⟩) y k e))
  exact .inl (Bool.eq_false_iff.mpr e)

variable {M : CostModel} {X : Type} [Code X] {u v w z : X → Mask}

theorem pts_sub (p : PTS M u) (q : PTS M v) : PTS M fun x => sub (u x) (v x) :=
  pts_allB p (pts_member (pts_up q) PTS.snd)

theorem pts_both (p : PTS M u) (q : PTS M v) : PTS M fun x => both (u x) (v x) :=
  PTS.filter₂ (P := fun x i => decide (i ∈ v x)) p (pts_member (pts_up q) PTS.snd)

theorem pts_agree (p : PTS M u) (q : PTS M v) : PTS M fun x => agree (u x) (v x) :=
  (pts_sub p q).and' (pts_sub q p)

theorem pts_edge {E : X → Arcs} {i j : X → ℕ} (e : PTS M E) (a : PTS M i) (b : PTS M j) :
    PTS M fun x => edge (E x) (i x) (j x) :=
  pts_anyB e ((PTS.eq' PTS.snd.fst' (pts_up a)).and' (PTS.eq' PTS.snd.snd' (pts_up b)))

theorem pts_permits {E : X → Arcs} (e : PTS M E) (a : PTS M u) (b : PTS M v)
    (d : PTS M w) (f : PTS M z) :
    PTS M fun x => permits (E x) (u x) (v x) (w x) (z x) := by
  have cond : PTS M fun q : (X × ℕ) × ℕ =>
      !(edge (E q.1.1) q.1.2 q.2) || decide (q.2 ∈ z q.1.1) :=
    (pts_edge (pts_up (pts_up e)) PTS.fst.snd' PTS.snd).not'.or'
      (pts_member (pts_up (pts_up f)) PTS.snd)
  exact (pts_sub (pts_both b f) d).and' (pts_allB f
    ((pts_member (pts_up b) PTS.snd).or' (pts_allB (pts_up a) cond)))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
