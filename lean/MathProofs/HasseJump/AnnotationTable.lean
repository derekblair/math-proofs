import MathProofs.HasseJump.AnnotationLocal
import MathProofs.HasseJump.AnnotationTails

/-! # Counting prefixes with verifier reports

The recurrence uses child tables and the local matrix choices. The
separate sheet enumerates full words only to specify the answer.
-/

namespace HasseJump.Clique.Verifier.Counter
open Term Finset
open scoped Classical
noncomputable section

variable {V K : Type}

def advance (f : K → K) (r : K → K → Prop) (x : Row K) : Row K :=
  (Script.step f r x.1,x.2)

def combine (x : (Row K × Row K) × Panel K × Panel K) : Row K :=
  (Script.combine (request x.2.1) (request x.2.2) x.1.1.1 x.1.2.1,x.1.1.2 + x.1.2.2)

variable [DecidableEq K] [Fintype K]

def table (ks : List K) : Term V K → Block (Row K)
  | .empty _ => Block.literal 0 (nilRows K)
  | .leaf _ i => Block.literal 2 (leafRows i)
  | .paint i j t => (table ks t).map (advance (recode i j) (fun _ _ => False))
  | .link i j t => (table ks t).map (advance id (rect true i j))
  | .fork l r =>
    let m := matrixBlock ks
    (((table ks l).prod (table ks r)).prod (m.prod m)).map combine

def rows (ks : List K) : Term V K → Sheet (Row K)
  | .empty _ => nilRows K
  | .leaf _ i => leafRows i
  | .paint i j t => Block.relabel (advance (recode i j) (fun _ _ => False)) (rows ks t)
  | .link i j t => Block.relabel (advance id (rect true i j)) (rows ks t)
  | .fork l r => Block.relabel combine
      (Block.concat (Block.concat (rows ks l) (rows ks r)) (Block.concat (panels ks) (panels ks)))

variable {ks : List K} {t : Term V K}

theorem table_correct (all : ∀ i, i ∈ ks) (t : Term V K) :
    (table ks t).Correct (rows ks t) := by
  induction t with
  | empty i => exact nil_correct K
  | leaf v i => exact leaf_correct i
  | paint i j t ih => exact ih.map (advance (recode i j) (fun _ _ => False))
  | link i j t ih => exact ih.map (advance id (rect true i j))
  | fork l r il ir =>
    have m := matrix_correct all
    exact ((il.prod ir).prod (m.prod m)).map combine

def entry {X : Type} (w : List Bool) (s : Script K X) : List Bool × Row K :=
  (w,Script.run s,Script.tails s)

private theorem mem_choices {A B : Type} [Fintype A] {bits : A → List Bool} {val : A → B}
    {x : List Bool × B} : x ∈ choices bits val ↔ ∃ a, (bits a,val a) = x := by
  simp only [choices,mem_image,mem_univ,true_and]

private theorem mem_relabel {A B : Type} {g : A → B} {s : Sheet A} {x : List Bool × B} :
    x ∈ Block.relabel g s ↔ ∃ a ∈ s, (a.1,g a.2) = x := by
  rw [Block.relabel,mem_image]

private theorem put_matrix (ks : List K) (p : Panel K) : (cells ks p,p) ∈ panels ks :=
  by
    rw [panels,mem_choices]
    exact ⟨p,rfl⟩

private theorem put_pair {A B : Type} {s : Sheet A} {z : Sheet B}
    {x : List Bool × A} {y : List Bool × B} (hx : x ∈ s) (hy : y ∈ z) :
    Block.pack (x,y) ∈ Block.concat s z := by
  rw [Block.concat]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

private theorem unpack {A B : Type} {s : Sheet A} {z : Sheet B}
    {x : List Bool × A × B} (hx : x ∈ Block.concat s z) :
    ∃ a ∈ s, ∃ b ∈ z, Block.pack (a,b) = x := by
  rw [Block.concat] at hx
  obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp hx
  exact ⟨a,(mem_product.mp m).1,b,(mem_product.mp m).2,rfl⟩

theorem entry_mem {w : List Bool} {X : Type} {f : X → V} {s : Script K X}
    (parse : Spells ks t w X f s) : entry w s ∈ rows ks t := by
  induction parse with
  | empty i => exact mem_singleton_self _
  | leaf v i a b =>
    rw [rows,leafRows,mem_choices]
    exact ⟨(a,b),rfl⟩
  | paint i j _ ih =>
    rw [rows,mem_relabel]
    exact ⟨_,ih,rfl⟩
  | link i j _ ih =>
    rw [rows,mem_relabel]
    exact ⟨_,ih,rfl⟩
  | fork p q _ _ il ir =>
    rw [rows,mem_relabel]
    exact ⟨_,put_pair (put_pair il ir) (put_pair (put_matrix ks p) (put_matrix ks q)),rfl⟩

theorem mem_entry {x : List Bool × Row K} (hx : x ∈ rows ks t) :
    ∃ (w : List Bool) (X : Type) (f : X → V) (s : Script K X),
      Spells ks t w X f s ∧ entry w s = x := by
  induction t generalizing x with
  | empty i =>
    rw [rows,nilRows,mem_singleton] at hx
    exact ⟨[],Empty,Empty.elim,.empty,.empty i,hx.symm⟩
  | leaf v i =>
    rw [rows,leafRows,mem_choices] at hx
    obtain ⟨⟨a,b⟩,rfl⟩ := hx
    exact ⟨[a,b],Unit,fun _ => v,_,.leaf v i a b,rfl⟩
  | paint i j t ih =>
    rw [rows,mem_relabel] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨w,X,f,s,parse,rfl⟩ := ih hy
    exact ⟨w,X,f,_,.paint i j parse,rfl⟩
  | link i j t ih =>
    rw [rows,mem_relabel] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨w,X,f,s,parse,rfl⟩ := ih hy
    exact ⟨w,X,f,_,.link i j parse,rfl⟩
  | fork l r il ir =>
    rw [rows,mem_relabel] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨ab,hab,pq,hpq,rfl⟩ := unpack hz
    obtain ⟨a,ha,b,hb,rfl⟩ := unpack hab
    obtain ⟨u,X,f,s,pl,rfl⟩ := il ha
    obtain ⟨v,Y,h,d,pr,rfl⟩ := ir hb
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack hpq
    rw [panels,mem_choices] at hi hj
    obtain ⟨p,rfl⟩ := hi
    obtain ⟨q,rfl⟩ := hj
    exact ⟨_,X ⊕ Y,Sum.elim f h,_,.fork p q pl pr,rfl⟩

end
end HasseJump.Clique.Verifier.Counter
