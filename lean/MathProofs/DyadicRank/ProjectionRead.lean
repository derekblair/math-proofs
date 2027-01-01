import MathProofs.DyadicRank.ProjectionPass

/-! Reopen a hierarchy using only the final answers for the left
factors. Right factors and leaves keep their original heap readers.
No coefficient generation or projection is called by these readers. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
open Shared.Ram (Mem)

variable {n L d : ℕ} {vs : List (Fin n)}

def storedSlice (q : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) (a : Slice L xs) (b : ℕ → ℕ) :
    Strip (Fin n) (ZMod q) :=
  let s := keys a.z.ids
  let Z := answerRect xs.toFinset s q a.base.val b
  (univ : Finset s).toList.map fun j =>
    (fun x => if hx : x ∈ xs.toFinset then Z ⟨x,hx⟩ j else 0,
     fun y => ((wordProbe h p j.val.val y).1 : ZMod q))

theorem storedSlice_eq (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ)
    (h : Heap n) (p : ℕ) (xs ys : List (Fin n)) (mem : Array (CellWord n))
    (a : Slice L xs) (b : ℕ → ℕ) (he : (oneWrite E B q α mem a).check b) :
    storedSlice q h p xs a b = (openSlice E.1 B q w α h p xs ys mem a).1 := by
  dsimp only [oneWrite] at he
  simp only [storedSlice,openSlice,he]

def storedTree (q : ℕ) (v : Image n) (b : ℕ → ℕ) :
    (d : ℕ) → (vs : List (Fin n)) → ℕ → Guide L d vs → Store (Fin n) (ZMod q) d
  | 0, _, _, _ => fun x y => ((wordProbe v.mem v.host x y).1 : ZMod q)
  | d+1, vs, p, g =>
    let a := v.mem.read (p-1)
    let e := v.mem.read p
    ⟨storedTree q v b d (left vs) a.1 g.1,storedTree q v b d (right vs) a.2 g.2.1,
      storedSlice q v.mem e.1 (left vs) g.2.2.1 b,storedSlice q v.mem e.2 (right vs) g.2.2.2 b⟩

theorem storedTree_eq (E : Shared.Engine × Shared.Ram.Driver) (B q w α : ℕ)
    (v : Image n) (mem : Array (CellWord n)) (p : ℕ) (g : Guide L d vs) (b : ℕ → ℕ)
    (he : (pass E B q α mem d vs g).check b) :
    storedTree q v b d vs p g = (openTape E.1 B q w α v mem d vs p g).1 := by
  induction d generalizing vs p with
  | zero => rfl
  | succ d ih =>
    dsimp only [pass,Work.join] at he
    obtain ⟨⟨⟨hl,hu⟩,hx⟩,hy⟩ := he
    let a := v.mem.read (p-1)
    let e := v.mem.read p
    have el := ih a.1 g.1 hl
    have eu := ih a.2 g.2.1 hu
    have ex := storedSlice_eq E B q w α v.mem e.1 (left vs) (right vs) mem g.2.2.1 b hx
    have ey := storedSlice_eq E B q w α v.mem e.2 (right vs) (left vs) mem g.2.2.2 b hy
    dsimp only [a,e] at el eu ex ey
    simp only [storedTree,openTape,el,eu,ex,ey]
    rfl

theorem stored_opening {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (w α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices)
    (hg : q.Coprime (divisors (depth o) o.vertices (boards 0 o v)))
    (a : Mem) (ha : depth o*n*r + Shared.capacity n r ≤ a.size) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    let z := (pass (engines n B q α) B q α u.1 d o.vertices u.2.1).run a
    let t := storedTree q v (rawWord z.1) d o.vertices v.root u.2.1
    Holds (edge (ZMod q) N) d o.vertices t ∧ Fits r d t ∧
      MomentGrid.setup (side n) B +
        (z.2+BufferStack.controlCost (Shared.pointer n) (layout d o.vertices u.2.1).1) ≤
        opening n b w α r d := by
  let d := depth o
  let B := MomentGrid.bits (side n) b
  let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
  obtain ⟨hc,_,ht⟩ := checked_pass e hr hb w α hg a ha
  obtain ⟨hh,hf,_⟩ := openWritten_spec e hb w α hr hg
  have he := storedTree_eq (engines n B q α) B q w α v u.1 v.root u.2.1 _ hc
  dsimp only
  rw [he]
  exact ⟨hh,hf,ht⟩

end DyadicRank.Cache.Slots.Deferred.Direct
