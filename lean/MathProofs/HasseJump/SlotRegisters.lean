import MathProofs.HasseJump.SlotLocal

/-! # Meaning of a completed stack frame -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {t l r : Term V ℕ}

def used (t : Term V ℕ) := t.verts.image t.color
def frame (t : Term V ℕ) (m : ℕ) : Frame := (m,listing (used t))

theorem ports_used (t : Term V ℕ) (b : Bool) :
    ports (used t) b = pins t.verts (ink t b) := by
  rw [ports,used,image_image]
  rfl

theorem used_union (h : (Term.fork l r).Valid) :
    used l ∪ used r = used (.fork l r) := by
  unfold used
  rw [Term.verts,image_union]
  have eq {A : Finset V} {f g : V → ℕ} (e : ∀ x ∈ A, f x = g x) :
      A.image f = A.image g := by
    ext i
    simp only [mem_image]
    exact exists_congr fun x => and_congr_right fun hx => by rw [e x hx]
  refine congrArg₂ (· ∪ ·) (eq ?_) (eq ?_)
  · intro x hx
    rw [Term.color,ite_eq_left hx]
  · intro x hx
    rw [Term.color,ite_eq_right (fun a => h.2.2 x a hx)]

def BoundedColours (k : ℕ) : Term V ℕ → Prop
  | .empty _ => True
  | .leaf _ i => i < k
  | .fork l r => BoundedColours k l ∧ BoundedColours k r
  | .paint _ j t => BoundedColours k t ∧ j < k
  | .link _ _ t => BoundedColours k t

variable {k : ℕ}

omit [DecidableEq V] in
theorem numbered_bound {K : Type} {c : K → ℕ} (lim : ∀ i, c i < k) (u : Term V K) :
    BoundedColours k (number c u) := by
  induction u with
  | empty i => trivial
  | leaf x i => exact lim i
  | fork l r il ir => exact ⟨il,ir⟩
  | paint i j t ih => exact ⟨ih,lim j⟩
  | link i j t ih => exact ih

theorem used_bound (ok : t.Valid) (h : BoundedColours k t) : used t ⊆ range k := by
  induction t with
  | empty i => simp [used,Term.verts]
  | leaf x i =>
    change i < k at h
    simp [used,Term.verts,Term.color,h]
  | fork l r il ir =>
    rw [← used_union ok]
    exact union_subset (il ok.1 h.1) (ir ok.2.1 h.2)
  | paint i j t ih =>
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have old : t.color x ∈ range k := ih ok h.1 (mem_image_of_mem t.color hx)
    rw [Term.color,Term.recode]
    split
    · exact mem_range.mpr h.2
    · exact old
  | link i j t ih => exact ih ok.1 h

variable [Fintype V]

def ordered (t : Term V ℕ) (b : Bool) := order (pins t.verts (ink t b)) (Fintype.card V)

variable [Nonempty V]

def content (t : Term V ℕ) (b : Bool) :=
  total t.verts (ink t b) (active t (fun _ _ => False))

def valueAt (t : Term V ℕ) (b : Bool) (u : Row) := content t b (test u)

theorem read_content (t : Term V ℕ) (b : Bool) :
    Extrema.read (rowsOf (ordered t b) (valueAt t b)) = content t b := by
  have raw : Extrema.read (rowsOf (layout t b) (valueAt t b)) = content t b :=
    read_total t.verts (ink t b) (active t (fun _ _ => False))
  have perm : (ordered t b).Perm (layout t b) := order_perm _ _
  refine Eq.trans ?_ raw
  funext f
  unfold Extrema.read rowsOf
  exact ((perm.map _).map _).sum_eq

def Stored (p : Plan) (t : Term V ℕ) (b : Bool) (m : ℕ) : Prop :=
  ∀ u ∈ ordered t b, Signed p (locate m (ordered t b) u) (valueAt t b u)

def Labels (p : Plan) (t : Term V ℕ) (b : Bool) (m : ℕ) : Tags :=
  (ordered t b).map fun u => (addr p (locate m (ordered t b) u).1,u.2)

def Done (t : Term V ℕ) (b : Bool) (p : Plan) (fs : List Frame) (s : State) : Prop :=
  ∃ (q : Plan) (m : ℕ), s = (q,frame t m :: fs,Labels q t b m) ∧
    Keeps p q ∧ Stored q t b m

variable {p : Plan} {b : Bool}

theorem finish_node (base : Keeps [] p) (ok : t.Valid) (small : BoundedColours k t)
    (o : OpCode) (x y : Frame) (fs : List Frame)
    (set : outputSet o x.2.toFinset y.2.toFinset = used t)
    (localRow : ∀ u, Denotes p
      (instructions (Fintype.card V) (b,o) x y (pins t.verts (ink t b)) u) (valueAt t b u)) :
    let z := rules (k,Fintype.card V,p.length,(b,o),x,y)
    Done t b p fs (p ++ z.2.1,(p.length,z.1) :: fs,z.2.2) := by
  let f := instructions (Fintype.card V) (b,o) x y (pins t.verts (ink t b))
  have eq : rules (k,Fintype.card V,p.length,(b,o),x,y) =
      (listing (used t),block p.length (ordered t b) f) := by
    simp only [rules,set,ite_eq_left (used_bound ok small),make,ports_used,ordered,f]
  dsimp only
  rw [eq]
  change Done t b p fs (p ++ (block p.length (ordered t b) f).1,
    frame t p.length :: fs,(block p.length (ordered t b) f).2)
  rw [append_block,block_tags]
  refine ⟨_,p.length,rfl,keep_batch p f _,?_⟩
  unfold Stored
  rw [locate_eq p f]
  exact batch_spec base f _ _ localRow

theorem Done.before {p' : Plan} {fs : List Frame} {s : State}
    (h : Done t b p fs s) (pre : Keeps p' p) : Done t b p' fs s := by
  obtain ⟨q,m,e,a,d⟩ := h
  exact ⟨q,m,e,pre.trans a,d⟩

end
end HasseJump.Clique.Slots.Syntax.Compiler
