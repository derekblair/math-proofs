import MathProofs.DyadicRank.StoredArenaDivide
import MathProofs.DyadicRank.StoredThreadDelivery

/-! Eight separate working banks for the padded directory, compiler,
source, playback and signed recovery. Their lengths are layout
parameters. Graph input, weights, prime state and output stay outside
the arena. The copy model counts a transfer into each reserved bank,
without a claim about the allocator behind array reservation. -/
noncomputable section
namespace DyadicRank.StoredArena
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e p b r L B : ℕ} {d : Bank}

def lengths (n e p b r L B : ℕ) : List ℕ :=
  [StoredPath.dataEnd (n+n) (e+2*n), StoredPath.rootEnd (n+n) (e+2*n),
   StoredDispatch.area (n+n) b r, 2*r*StoredDispatch.addr b r,
   StoredSource.capacity n p L, StoredFile.capacity n p b L,
   StoredBatch.Packed.space n p b L, (2+p)*n*StoredFast.oddWide 2 B]

def capacity (n e p b r L B : ℕ) := (lengths n e p b r L B).sum

def price (n e p b r L B : ℕ) :=
  let H := capacity n e p b r L B
  H*bitFee (bits H) + 8*(bits H+1)

structure Banks where
  space : StoredIndex.Space
  work : StoredDispatch.Work
  source : Bank × Bank × Bank
  scratch : Bank
  cost : ℕ

def Banks.list (z : Banks) : List Bank :=
  [z.space.data,z.space.roots,z.work.main,z.work.pointers,
   z.source.1,z.source.2.1,z.source.2.2,z.scratch]

def bundle (xs : List Bank) (c : ℕ) : Banks :=
  match xs with
  | [a,b,d,e,f,g,h,i] => ⟨⟨a,b⟩,⟨d,e⟩,(f,g,h),i,c⟩
  | _ => ⟨⟨#[],#[]⟩,⟨#[],#[]⟩,(#[],#[],#[]),#[],c⟩

theorem bundle_spec {xs : List Bank} (c : ℕ)
    (h : xs.map Array.size = lengths n e p b r L B) :
    (bundle xs c).list = xs ∧ (bundle xs c).cost = c := by
  unfold lengths at h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨_,_,rfl,_,h⟩ := List.map_eq_cons_iff.mp h
  obtain rfl := List.map_eq_nil_iff.mp h
  exact ⟨rfl,rfl⟩

def prepare (n e p b r L B : ℕ) (d : Bank) : Banks :=
  let z := allocate (lengths n e p b r L B) d
  bundle z.banks z.cost

theorem prepare_layout (hd : capacity n e p b r L B ≤ d.size) :
    let z := prepare n e p b r L B d
    let ws := lengths n e p b r L B
    z.list = chunks d 0 ws ∧ z.list.map Array.size = ws ∧
      join z.list ++ d.extract ws.sum d.size = d ∧ z.cost = price n e p b r L B := by
  let ws := lengths n e p b r L B
  have hs := chunk_sizes (k := 0) (ws := ws) (d := d) (by rw [Nat.zero_add]; exact hd)
  obtain ⟨hl,hc⟩ := bundle_spec (fee (bits ws.sum) ws) hs
  dsimp only [prepare]
  rw [allocate_eq (ws := ws) hd]
  exact ⟨hl,hl ▸ hs,congrArg (fun xs => join xs ++ d.extract ws.sum d.size) hl |>.trans
    (join_suffix (ws := ws) hd),hc⟩

end DyadicRank.StoredArena
