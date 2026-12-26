import MathProofs.HasseJump.CliquePorts
import MathProofs.HasseJump.PrefixRank

/-! # Recovering a required subset from expression annotations

Ask two slot questions per vertex, and two matrices of label pairings at
each union. The questions never name an individual vertex at a union.
They separate feasible selections even when the presentation has redundant
arcs. This supplies the hypothesis of the ranking theorem for this order.
-/

namespace HasseJump.Clique
open HasseTreedepth Term Finset

abbrev Test (V : Type) := (V → V → Bool) → Bool

variable {V K : Type} [DecidableEq V] [Fintype V]
  {S T : V → V → Bool} {t u l r : Term V K}

/-- Once all internal arcs are known, only the remaining ports can
participate in future joins. -/
def Agree (t : Term V K) (S T : V → V → Bool) : Prop :=
  (∀ x ∈ t.verts, ∀ y ∈ t.verts, S x y = T x y) ∧
  ∀ x ∈ t.verts, ∀ b, x ∈ ports t S b ↔ x ∈ ports t T b

private theorem carries {C : V → V → Bool} (ok : Feasible C S)
    (sub : u.verts ⊆ t.verts) {x : V} (hx : x ∈ u.verts) (b : Bool) :
    x ∈ ports t S b ↔ x ∈ ports u S b ∧
      ¬ ∃ z ∈ t.verts, z ∉ u.verts ∧ (if b then S x z else S z x) = true := by
  constructor
  · intro h
    obtain ⟨_,y,hy,e⟩ := mem_filter.mp h
    refine ⟨mem_filter.mpr ⟨hx,y,fun k => hy (sub k),e⟩,?_⟩
    rintro ⟨z,hz,_,f⟩
    have eq : y = z := by
      cases b with
      | false => exact ok.2.2.1 x y z e f
      | true => exact ok.2.1 x y z e f
    exact hy (eq.symm ▸ hz)
  · rintro ⟨h,none⟩
    obtain ⟨_,y,hy,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub hx,y,fun ht => none ⟨y,ht,hy,e⟩,e⟩

private theorem agree_ports {C : V → V → Bool} (hs : Feasible C S) (ht : Feasible C T)
    (sub : u.verts ⊆ t.verts) (child : Agree u S T)
    (same : ∀ x ∈ t.verts, ∀ y ∈ t.verts, S x y = T x y)
    {x : V} (hx : x ∈ u.verts) (b : Bool) :
    x ∈ ports t S b ↔ x ∈ ports t T b := by
  rw [carries hs sub hx b,carries ht sub hx b,child.2 x hx b]
  apply and_congr_right
  intro _
  apply not_congr
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  rw [same x (sub hx) z hz,same z hz x (sub hx)]

def flag (t : Term V K) (x : V) (b : Bool) : Test V :=
  fun S => decide (x ∈ ports t S b)

variable [DecidableEq K]

def paired (l r : Term V K) (q : K × K) : Test V :=
  fun S => decide (∃ x ∈ l.verts, ∃ y ∈ r.verts,
    l.color x = q.1 ∧ r.color y = q.2 ∧ S x y = true)

def questions (ks : List K) : Term V K → List (Test V)
  | .empty _ => []
  | .leaf x i => [flag (.leaf x i) x false, flag (.leaf x i) x true]
  | .fork a b =>
    (questions ks a ++ questions ks b) ++
      ((ks.product ks).map (paired a b) ++ (ks.product ks).map (paired b a))
  | .paint _ _ a => questions ks a
  | .link _ _ a => questions ks a

variable {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] {D : V → V → Prop}

theorem read_cross (tl : l.Twins D) (tr : r.Twins D)
    (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) (ok : Feasible (coversB lt) S)
    {x y : V} (hx : x ∈ l.verts) (hy : y ∈ r.verts) :
    S x y = true ↔ x ∈ ports l S true ∧ y ∈ ports r S false ∧
      paired l r (l.color x,r.color y) S = true := by
  have both {a b : V} (ha : a ∈ l.verts) (hb : b ∈ r.verts) (e : S a b = true) :
      a ∈ ports l S true ∧ b ∈ ports r S false :=
    ⟨mem_filter.mpr ⟨ha,b,fun h => sep b h hb,e⟩,mem_filter.mpr ⟨hb,a,sep a ha,e⟩⟩
  rw [paired,decide_eq_true_eq]
  constructor
  · intro e
    exact ⟨(both hx hy e).1,(both hx hy e).2,x,hx,y,hy,rfl,rfl,e⟩
  · rintro ⟨px,py,a,ha,b,hb,ea,eb,ab⟩
    obtain ⟨pa,pb⟩ := both ha hb ab
    have ax : a = x := port_unique tl lo hi ok true pa px ea
    have by' : b = y := port_unique tr lo hi ok false pb py eb
    rwa [← ax,← by']

variable {ks : List K} (all : ∀ a, a ∈ ks)
  (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
  (hs : Feasible (coversB lt) S) (ht : Feasible (coversB lt) T)

include all lo hi hs ht in
private theorem cross_eq (tl : l.Twins D) (tr : r.Twins D)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) (a : Agree l S T) (b : Agree r S T)
    (bits : ∀ f ∈ (ks.product ks).map (paired l r), f S = f T)
    {x y : V} (hx : x ∈ l.verts) (hy : y ∈ r.verts) : S x y = T x y := by
  have e := bits _ (List.mem_map_of_mem (a := (l.color x,r.color y))
    (List.mem_product.mpr ⟨all _,all _⟩))
  apply Bool.eq_iff_iff.mpr
  rw [read_cross tl tr lo hi sep hs hx hy,read_cross tl tr lo hi sep ht hx hy,
    a.2 x hx true,b.2 y hy false,e]

include all lo hi hs ht in
theorem questions_agree (ctx : t.Context true D)
    (bits : ∀ f ∈ questions ks t, f S = f T) : Agree t S T := by
  induction t with
  | empty i => simp [Agree,verts]
  | leaf x i =>
    constructor
    · intro a ha b hb
      rw [verts,mem_singleton] at ha hb
      subst a
      subst b
      have no (U : V → V → Bool) (ok : Feasible (coversB lt) U) : U x x = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        exact irrefl_of lt x ((coversB_eq_true lt).mp (ok.1 x x e)).1
      exact (no S hs).trans (no T ht).symm
    · intro a ha b
      rw [verts,mem_singleton] at ha
      subst a
      have e := bits (flag (.leaf x i) x b) (by cases b <;> simp [questions])
      simpa only [flag,decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  | paint i j t ih =>
    have h := ih ctx.paint bits
    exact h
  | link i j t ih =>
    have h := ih ctx.link bits
    exact h
  | fork l r il ir =>
    rw [questions] at bits
    have a := il ctx.left (fun f hf => bits f (List.mem_append_left _
      (List.mem_append_left _ hf)))
    have b := ir ctx.right (fun f hf => bits f (List.mem_append_left _
      (List.mem_append_right _ hf)))
    have sep := ctx.valid.2.2
    have rev : ∀ y ∈ r.verts, y ∉ l.verts := fun y hy h => sep y h hy
    have same : ∀ x ∈ (fork l r).verts, ∀ y ∈ (fork l r).verts, S x y = T x y := by
      intro x hx y hy
      rw [verts,mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact a.1 x hx y hy
      · exact cross_eq all lo hi hs ht ctx.left.outside ctx.right.outside sep a b
          (fun f hf => bits f (List.mem_append_right _ (List.mem_append_left _ hf))) hx hy
      · exact cross_eq all lo hi hs ht ctx.right.outside ctx.left.outside rev b a
          (fun f hf => bits f (List.mem_append_right _ (List.mem_append_right _ hf))) hx hy
      · exact b.1 x hx y hy
    refine ⟨same,?_⟩
    intro x hx side
    rw [verts,mem_union] at hx
    rcases hx with hx | hx
    · exact agree_ports hs ht subset_union_left a same hx side
    · exact agree_ports hs ht subset_union_right b same hx side

include all lo hi in
theorem questions_separate (term : t.Presents true D) (s : Finset (V → V → Bool))
    (ok : ∀ S ∈ s, Feasible (coversB lt) S) : Separates (questions ks t) s := by
  intro A ha B hb bits
  have h := questions_agree all lo hi (ok A ha) (ok B hb) term.context bits
  funext x y
  exact h.1 x (term.2.1 x) y (term.2.1 y)

theorem questions_length (ks : List K) (t : Term V K) :
    (questions ks t).length ≤ t.nodes * (2 * ks.length * ks.length + 2) := by
  induction t with
  | empty i => simp [questions]
  | leaf x i =>
    simp only [questions,List.length_cons,List.length_nil,nodes,one_mul]
    omega
  | fork l r il ir =>
    simp only [questions,List.length_append,List.length_map,List.length_product,nodes]
    rw [Nat.add_mul,Nat.add_mul,one_mul, Nat.mul_assoc 2]
    rw [Nat.mul_assoc 2] at il ir
    omega
  | paint i j t ih =>
    rw [questions,nodes,Nat.add_mul]
    exact ih.trans (Nat.le_add_right _ _)
  | link i j t ih =>
    rw [questions,nodes,Nat.add_mul]
    exact ih.trans (Nat.le_add_right _ _)

end HasseJump.Clique
