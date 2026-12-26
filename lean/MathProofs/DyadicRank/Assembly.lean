import MathProofs.DyadicRank.Readers

/-! Compile an ordered input into an arena with just two root handles.
The extra whole-host index covers singleton leaves, including loops.
Reading the stored tree needs no subsequent access to the input lists. -/
namespace DyadicRank.Arena
open Route Heap Finset
variable {n : ℕ}

structure Image (n : ℕ) where
  mem : Heap n
  host : ℕ
  root : ℕ

def build (o : Order (Fin n)) (N : Input n) : Image n :=
  let a := writePanel N o.vertices o.vertices (start n)
  let t := writeTree N (depth o) o.vertices a.1
  ⟨t.1,a.2,t.2⟩

def entries (N : Input n) := ∑ i, (N i).length

def setup (n m : ℕ) :=
  (height n+1) * ((n+m)*rowFee n+n*(2*height n+1)) + directoryFee (height n)

theorem length_eq (o : Order (Fin n)) : o.vertices.length = n := by
  rw [← List.toFinset_card_of_nodup o.nodup,o.covers,card_univ,Fintype.card_fin]

theorem depth_eq (o : Order (Fin n)) : depth o = height n := by
  rw [depth,length_eq]
  rfl

theorem covered (o : Order (Fin n)) (x : Fin n) : x ∈ o.vertices := by
  rw [← List.mem_toFinset,o.covers]
  exact mem_univ _

structure Ready (o : Order (Fin n)) (N : Input n) (a : Image n) : Prop where
  good : Good a.mem
  cost : a.mem.ticks ≤ setup n (entries N)
  whole : Index a.mem a.host (panel N o.vertices o.vertices).1
  tree : Represents a.mem (depth o) a.root (route N (depth o) o.vertices).1

theorem ready (o : Order (Fin n)) (N : Input n) : Ready o N (build o N) := by
  have h := panel_written N o.vertices o.vertices o.nodup (good_start n)
  have t := tree_written N (depth o) o.vertices o.nodup h.1.good
  refine ⟨t.1.good,(h.1.thenDo t.1).cost.trans_eq ?_,
    h.2.persist h.1.good t.1.toExtends,t.2⟩
  simp only [buildFee,treeFee,volume,o.covers,length_eq,depth_eq,setup,entries,start]
  ring

variable {h : Heap n} {p : ℕ} {N : Input n} {xs ys : List (Fin n)}

def inputs (h : Heap n) (p : ℕ) : Input n := fun x => (extract h p x).1

theorem inputs_eq (a : Index h p (panel N xs ys).1) (x : Fin n) (hx : x ∈ xs) :
    (inputs h p x).toFinset = (N x).toFinset ∩ ys.toFinset := by
  obtain ⟨hg,he⟩ := panel_spec N xs ys x hx
  rw [inputs,extract_eq a _ hg.1]
  exact he

theorem data_eq (a : Index h p (panel N xs ys).1) :
    Sparse.support (inputs h p) xs.toFinset ys.toFinset =
      Sparse.support N xs.toFinset ys.toFinset := by
  funext i
  unfold Sparse.support
  rw [inputs_eq a i.val (List.mem_toFinset.mp i.property)]
  simp [inter_assoc]

variable {o : Order (Fin n)} {v : Image n}

theorem Ready.inputs (e : Ready o N v) (x : Fin n) :
    (Arena.inputs v.mem v.host x).toFinset = (N x).toFinset := by
  rw [inputs_eq e.whole x (covered o x),o.covers,inter_univ]

theorem Ready.mem (e : Ready o N v) (x y : Fin n) :
    test v.mem (get v.mem v.host x).2 y = true ↔ y ∈ N x := by
  obtain ⟨hg,he⟩ := panel_spec N o.vertices o.vertices x (covered o x)
  rw [(e.whole.spec x).seen,hg.2,← List.mem_toFinset,he,o.covers,inter_univ,List.mem_toFinset]

noncomputable section
open Hier Sparse
variable (K : Type) [Field K]

def lookup (v : Image n) (x y : Fin n) : K :=
  if test v.mem (get v.mem v.host x).2 y then 1 else 0

def assemble (v : Image n) : (d : ℕ) → List (Fin n) → ℕ → Store (Fin n) K d
  | 0, _, _ => lookup K v
  | d+1, vs, i =>
    let l := left vs
    let r := right vs
    let child := v.mem.read (i-1)
    let side := v.mem.read i
    ⟨assemble v d l child.1,assemble v d r child.2,
      asStrip K (inputs v.mem side.1) l.toFinset r.toFinset,
      asStrip K (inputs v.mem side.2) r.toFinset l.toFinset⟩

theorem strip_data (a : Index h p (panel N xs ys).1) :
    asStrip K (inputs h p) xs.toFinset ys.toFinset = asStrip K N xs.toFinset ys.toFinset := by
  unfold asStrip
  rw [data_eq a]

theorem assemble_eq (e : Ready o N v) (d : ℕ) (vs : List (Fin n)) (i : ℕ)
    (t : Represents v.mem d i (route N d vs).1) :
    assemble K v d vs i = buildOver K N d vs := by
  induction d generalizing vs i with
  | zero =>
    rw [assemble,buildOver]
    funext x y
    simp only [lookup,edge,e.mem]
  | succ d ih =>
    simp only [route,Represents] at t
    simp only [assemble,buildOver,ih _ _ t.2.1,ih _ _ t.2.2.1,
      strip_data K t.2.2.2.1,strip_data K t.2.2.2.2]
    rfl

end
end DyadicRank.Arena
