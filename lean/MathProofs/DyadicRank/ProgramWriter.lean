import MathProofs.DyadicRank.TapeProgram

/-! Emit the formula directly into a dirty frame store. The list of gates
is a specification of the writes and need not be materialized. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots.Deferred Formula
variable {I : Type} [Fintype I] {b L : ℕ}

structure Writer (I : Type) [Fintype I] (b L : ℕ) where
  data : Store I b
  pos : Word L
  fee : ℕ

def writeRate (b a L : ℕ) := framePort b a L + L + 2

def writeOp (neg : Word b) (j : I) (g : Gate I) (w : Writer I b L) : Writer I b L :=
  let z := advance L w.pos.val 1
  ⟨w.data.setIfInBounds w.pos.val (instruction neg j g),z.1,
    w.fee + (framePort b (addrBits I) L + z.2 + 2)⟩

def writeList (neg : Word b) : Code I → Writer I b L → Writer I b L
  | [], w => w
  | (j,g)::ps, w => writeList neg ps (writeOp neg j g w)

theorem writeList_append (neg : Word b) (ps qs : Code I) (w : Writer I b L) :
    writeList neg (ps ++ qs) w = writeList neg qs (writeList neg ps w) := by
  induction ps generalizing w with
  | nil => rfl
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    exact ih (writeOp neg j g w)

/-- Left, right, then the destructive binary operation. A leaf emits
the unit followed by a product with the addressed input. -/
def generate (neg : Word b) (k : ℕ) :
    Formula I → ℕ → Writer (File I k) b L → Writer (File I k) b L
  | .lit z, s, w => writeOp neg (slot I k s) (.const z) w
  | .leaf i, s, w =>
    let u := slot I k s
    writeOp neg u (.mul u (.inl i)) (writeOp neg u (.const 1) w)
  | .node m f g, s, w =>
    let u := slot I k s
    let v := slot I k (s+1)
    let y := generate neg k f s w
    let z := generate neg k g (s+1) y
    writeOp neg u (if m then .mul u v else .add u v) z

theorem generate_eq (neg : Word b) (k : ℕ) (f : Formula I) (s : ℕ)
    (w : Writer (File I k) b L) :
    generate neg k f s w = writeList neg (emit k f s) w := by
  induction f generalizing s w with
  | lit | leaf => rfl
  | node m f g hf hg => simp only [generate,emit,writeList_append,writeList,hf,hg]

def sealProgram (w : Writer I b L) : Store I b × ℕ :=
  (w.data.setIfInBounds w.pos.val (halt I b),w.fee + framePort b (addrBits I) L)

/-- The unread suffix always ends in a real, addressable stop word. -/
def Loaded (neg : Word b) (m : Store I b) : ℕ → Code I → Prop
  | i, [] => m[i]? = some (halt I b)
  | i, (j,g)::ps => m[i]? = some (instruction neg j g) ∧ Loaded neg m (i+1) ps

private theorem keep_lower (m : Store I b) {i j : ℕ} (h : j < i) (v : Record I b) :
    (m.setIfInBounds i v)[j]? = m[j]? := by
  rw [Array.getElem?_setIfInBounds]
  split_ifs <;> first | rfl | omega

theorem writeList_spec (neg : Word b) (ps : Code I) (w : Writer I b L)
    (hc : w.pos.val + ps.length < w.data.size) (hs : w.data.size < 2^L) :
    let z := sealProgram (writeList neg ps w)
    z.1.size = w.data.size ∧ Loaded neg z.1 w.pos.val ps ∧
      (∀ j < w.pos.val, z.1[j]? = w.data[j]?) ∧
      z.2 = w.fee + ps.length * writeRate b (addrBits I) L + framePort b (addrBits I) L := by
  induction ps generalizing w with
  | nil =>
    have hi : w.pos.val < w.data.size := hc
    refine ⟨by simp only [writeList,sealProgram,Array.size_setIfInBounds],?_,fun _ h => keep_lower _ h _,?_⟩
    · simp [writeList,sealProgram,Loaded,Array.getElem?_setIfInBounds,hi]
    · simp [writeList,sealProgram]
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    rw [List.length_cons] at hc
    let u := writeOp neg j g w
    have ha := advance_spec (L := L) (x := w.pos.val) (y := 1) (by omega)
    have hu : u.pos.val = w.pos.val + 1 := ha.2
    have hd : u.data.size = w.data.size := by simp only [u,writeOp,Array.size_setIfInBounds]
    have hf : u.fee = w.fee + writeRate b (addrBits I) L := by
      simp only [u,writeOp,ha.1,writeRate]
    obtain ⟨hz,hl,hkeep,hprice⟩ := ih u (by rw [hd,hu]; omega) (hd.trans_lt hs)
    rw [hu] at hl
    refine ⟨hz.trans hd,⟨?_,hl⟩,?_,?_⟩
    · refine (hkeep w.pos.val (by omega)).trans ?_
      have hi : w.pos.val < w.data.size := by omega
      simp [u,writeOp,Array.getElem?_setIfInBounds,hi]
    · intro i hi
      exact (hkeep i (by omega)).trans (keep_lower w.data hi _)
    · rw [List.length_cons,Nat.succ_mul ps.length (writeRate b (addrBits I) L)]
      rw [hf] at hprice
      exact hprice.trans (by omega)

def assemble (neg : Word b) (L k : ℕ) (f : Formula I) (m : Store (File I k) b) :=
  sealProgram (generate neg k f 0 (L := L) ⟨m,narrow L 0,0⟩)

theorem assemble_spec (neg : Word b) (L k : ℕ) (f : Formula I) (m : Store (File I k) b)
    (hc : f.size < m.size) (hs : m.size < 2^L) :
    let z := assemble neg L k f m
    z.1.size = m.size ∧ Loaded neg z.1 0 (emit k f 0) ∧
      z.2 = f.size * writeRate b (addrBits (File I k)) L + framePort b (addrBits (File I k)) L := by
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  have h := writeList_spec neg (emit k f 0) (L := L) ⟨m,narrow L 0,0⟩
    (by simpa only [hz,zero_add,emit_length] using hc) hs
  simp only [assemble,generate_eq]
  simpa only [hz,zero_add,emit_length] using And.intro h.1 (And.intro h.2.1 h.2.2.2)

end DyadicRank.Tape.Ram
