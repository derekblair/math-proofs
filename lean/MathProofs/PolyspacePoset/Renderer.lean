import MathProofs.PolyspacePoset.ReadControl

/-! One bottom-up pass supplies both branch displacements. The
writer threads the following strip through the right and then
left child, so it never copies a serialized subtree. Its charge
is one visit per constructor plus one per emitted bit. -/
namespace PolyspacePoset.Store
open Machine Serial

structure WriterPlan where
  words : ℕ
  send : Strip → Strip
  charge : ℕ

variable {n k : ℕ} {p : Machine.Matrix n}

def leafLayout (c : Control p) : WriterPlan :=
  let w := emitWord c
  ⟨1,fun t => w ++ t,1+w.length⟩

def joinLayout (p : Machine.Matrix n) (j : Option ℕ) (x y : WriterPlan) : WriterPlan :=
  let op : Control p := match j with
    | none => .idle
    | some i => .test i x.words y.words
  let w := emitWord op
  ⟨x.words+y.words+1,fun t => w ++ x.send (y.send t),x.charge+y.charge+1+w.length⟩

def localLayout (p : Machine.Matrix n) : Code → WriterPlan
  | .done => leafLayout (p := p) .idle
  | .set i g => leafLayout (p := p) (.write i g)
  | .seq c d => joinLayout p none (localLayout p c) (localLayout p d)
  | .branch i c d => joinLayout p (some i) (localLayout p c) (localLayout p d)

def layout : Chunk p → WriterPlan
  | .block c => localLayout p c
  | .ask r => leafLayout (.ask r)
  | .seq c d => joinLayout p none (layout c) (layout d)
  | .branch i c d => joinLayout p (some i) (layout c) (layout d)

def Renders (a : WriterPlan) (u : ℕ) (x : Strip) :=
  a.words = u ∧ (∀ t, a.send t = x ++ t) ∧ a.charge = u+x.length

theorem leaf_renders (c : Control p) : Renders (leafLayout c) 1 (emitWord c) :=
  ⟨rfl,fun _ => rfl,rfl⟩

theorem Renders.join {a b : WriterPlan} {u v : ℕ} {x y : Strip}
    (l : Renders a u x) (r : Renders b v y) (p : Machine.Matrix n) (j : Option ℕ) :
    let op : Control p := match j with
      | none => .idle
      | some i => .test i u v
    Renders (joinLayout p j a b) (u+v+1) (emitWord op ++ x ++ y) := by
  simp only [Renders,joinLayout,l.1,r.1,l.2.1,r.2.1,l.2.2,r.2.2,List.append_assoc,
    List.length_append]
  exact ⟨trivial,fun _ => trivial,by omega⟩

theorem local_renders (p : Machine.Matrix n) (c : Code) :
    Renders (localLayout p c) (nodes c) (codeBits p c) := by
  induction c with
  | done => exact leaf_renders .idle
  | set i g => exact leaf_renders (.write i g)
  | seq _ _ a b => exact a.join b p none
  | branch i _ _ a b => exact a.join b p (some i)

theorem renders (x : Chunk p) : Renders (layout x) (cells x) (flatten x) := by
  induction x with
  | block c => exact local_renders p c
  | ask r => exact leaf_renders (.ask r)
  | seq _ _ a b => exact a.join b p none
  | branch i _ _ a b => exact a.join b p (some i)

theorem render_size (x : Chunk p) (g : Legal k x) (sz : cells x ≤ k) :
    (layout x).charge ≤ k+k*wordRoom n k := by
  rw [(renders x).2.2]
  exact Nat.add_le_add sz (le_trans (flatten_room g sz) (Nat.mul_le_mul_right _ sz))

theorem render_bits (x : Chunk p) : (layout x).charge ≤ 2*(flatten x).length := by
  have h : cells x ≤ (flatten x).length := by
    induction x with
    | block c =>
      change nodes c ≤ (codeBits p c).length
      induction c <;> simp only [nodes,codeBits,emitWord,List.length_append,List.length_cons,
        List.length_nil] <;> omega
    | ask r => simp only [cells,flatten,emitWord,List.length_cons]; omega
    | seq _ _ _ _ | branch _ _ _ _ _ =>
      simp only [cells,flatten,emitWord,List.length_append,List.length_cons]
      omega
  rw [(renders x).2.2]
  omega

end PolyspacePoset.Store
