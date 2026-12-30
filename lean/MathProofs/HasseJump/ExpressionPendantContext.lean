import MathProofs.HasseJump.ExpressionPendantCut

/-! # Changing a tail inside an arbitrary expression

The parent may paint or link again. Every changed colour at the
interface must be inherited from an old internal path vertex. At a
fork above the chosen link none of these colours contacts the sibling.
-/

namespace HasseJump.Clique.Search.Pendant
open Term Finset Exterior

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def touches (G : V → V → Prop) (x y : V) := G x y ∨ G y x

structure Strip (V : Type) where
  d : Bool
  G : V → V → Prop
  v : Fin 5 → V
  E : Finset V
  D : Finset V → Prop
  path : ∀ i j, touches G (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
  base : ∀ i, v i ∉ E
  near : ∀ x y, ((∃ i : Fin 5, 0 < i.val ∧ x = v i) ∨ x ∈ E) →
    y ∉ E → touches G x y → ∃ j, y = v j
  small : ∀ A, (∀ x ∈ A, x ∉ E) → D A
  large : ∀ A, E ⊆ A → D A

namespace Strip
variable {s : Strip V} {t u l r : Term V K} {f : Future K}

def tip (s : Strip V) (x : V) := ∃ i : Fin 5, 0 < i.val ∧ x = s.v i

structure Ready (s : Strip V) (f : Future K) (t : Term V K) : Prop where
  fits : Fits s.d s.G f t
  all : ∀ i, s.v i ∈ t.verts
  bare : ∀ x ∈ t.verts, x ∉ s.E
  quiet : ∀ x, s.tip x → ∀ y ∈ t.verts,
    ¬ (f (t.color x,t.color y) = true ∨ f (t.color y,t.color x) = true)

structure Grown (s : Strip V) (f : Future K) (t u : Term V K) : Prop where
  fits : Fits s.d s.G f u
  guide : Guided s.D u
  mem : ∀ x, x ∈ u.verts ↔ x ∈ t.verts ∨ x ∈ s.E
  colors : ∀ x ∈ u.verts, ∃ z ∈ t.verts, u.color x = t.color z ∧
    (x = z ∨ ((s.tip x ∨ x ∈ s.E) ∧ s.tip z))

theorem Ready.flip (h : s.Ready f (fork l r)) : s.Ready f (fork r l) := by
  have eq : (fork r l).verts = (fork l r).verts := union_comm _ _
  refine ⟨flip_fits h.fits,fun i => eq.symm ▸ h.all i,fun x m => h.bare x (eq ▸ m),?_⟩
  intro x a y b
  rw [eq] at b
  obtain ⟨i,p,rfl⟩ := a
  rw [flip_color h.fits.valid _ (h.all i),flip_color h.fits.valid _ b]
  exact h.quiet _ ⟨i,p,rfl⟩ y b

theorem Grown.back (h : s.Grown f (fork r l) u) (ok : (fork l r).Valid) :
    s.Grown f (fork l r) u := by
  have eq : (fork r l).verts = (fork l r).verts := union_comm _ _
  refine ⟨h.fits,h.guide,fun x => by rw [h.mem,eq],?_⟩
  intro x m
  obtain ⟨z,a,b,c⟩ := h.colors x m
  rw [eq] at a
  exact ⟨z,a,b.trans (flip_color ok z a),c⟩

theorem Ready.left (h : s.Ready f (fork l r)) (first : s.v 0 ∈ l.verts) :
    s.Ready f l := by
  have all : ∀ i, s.v i ∈ l.verts := by
    refine Fin.induction first ?_
    intro i prev
    by_contra out
    have other := (mem_union.mp (h.all i.succ)).resolve_left out
    have skip : s.v i.succ ∉ l.verts := out
    have a := h.quiet _ ⟨i.succ,Nat.succ_pos _,rfl⟩ _ (h.all i.castSucc)
    rw [color,color,if_neg skip,if_pos prev] at a
    obtain ⟨p,q⟩ := between h.fits _ prev _ other
    exact a (((s.path i.castSucc i.succ).mpr (.inl rfl)).elim
      (fun e => .inr (p.mp e)) (fun e => .inl (q.mp e)))
  refine ⟨h.fits.left,all,fun x m => h.bare x (mem_union_left _ m),?_⟩
  rintro _ ⟨i,p,rfl⟩ y m
  have a := h.quiet _ ⟨i,p,rfl⟩ y (mem_union_left _ m)
  rwa [color,color,if_pos (all i),if_pos m] at a

theorem Grown.forkLeft (h : s.Ready f (fork l r)) (a : s.Ready f l)
    (g : s.Grown f l u) : s.Grown f (fork l r) (fork u r) := by
  have bare (x) (m : x ∈ r.verts) := h.bare x (mem_union_right _ m)
  have sep (x) (m : x ∈ u.verts) (n : x ∈ r.verts) : False :=
    h.fits.valid.2.2 x (((g.mem x).mp m).resolve_right (bare x n)) n
  have off (x) (m : s.tip x ∨ x ∈ s.E) (y) (n : y ∈ r.verts) : ¬ touches s.G x y := by
    intro e
    obtain ⟨j,rfl⟩ := s.near x y m (bare y n) e
    exact h.fits.valid.2.2 _ (a.all j) n
  have joins : Between s.G f u r := by
    intro x m y n
    obtain ⟨z,mz,c,rel⟩ := g.colors x m
    rw [c]
    have old := between h.fits z mz y n
    rcases rel with rfl | ⟨ax,az⟩
    · exact old
    have both : (s.G x y ↔ s.G z y) ∧ (s.G y x ↔ s.G y z) :=
      ⟨iff_of_false (fun e => off x ax y n (.inl e)) (fun e => off z (.inl az) y n (.inl e)),
       iff_of_false (fun e => off x ax y n (.inr e)) (fun e => off z (.inl az) y n (.inr e))⟩
    exact ⟨both.1.trans old.1,both.2.trans old.2⟩
  refine ⟨combine g.fits h.fits.right sep joins,⟨s.large _ ?_,g.guide,
    guided_subsets (fun _ sub => s.small _ fun x m => bare x (sub m))⟩,?_,?_⟩
  · exact fun x m => mem_union_left _ ((g.mem x).mpr (.inr m))
  · intro x
    simp only [verts,mem_union,g.mem,or_assoc,or_left_comm,or_comm]
  · intro x m
    rcases mem_union.mp m with p|p
    · obtain ⟨z,mz,c,rel⟩ := g.colors x p
      exact ⟨z,mem_union_left _ mz,by rw [color,color,if_pos p,if_pos mz,c],rel⟩
    · exact ⟨x,mem_union_right _ p,by
        rw [color,color,if_neg (fun b => sep _ b p),if_neg (fun b => h.fits.valid.2.2 _ b p)],
        .inl rfl⟩

end Strip
end HasseJump.Clique.Search.Pendant
