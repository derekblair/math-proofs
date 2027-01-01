import MathProofs.DyadicRank.StoredRetainedLoad
import MathProofs.DyadicRank.StoredArchivePrice

/-! No peak or list of cuts is passed to the decoder. The bound on
each individual rank follows from rational sibling ranks, independently
of the total length of the saved file. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {p : Plan} {q r : ℕ} [Fact q.Prime] {o : Order (Fin p.n)}
  {G : Route.Input p.n} {f : Fin p.n → ℕ} {z : Emit.Sent}

def read (p : Plan) (b : Bank) := load p.w b p.depth 0 p.n p.top

def spaceBound (p : Plan) (r : ℕ) := 2*p.depth*p.n*r

def readBound (p : Plan) (r : ℕ) := 4*p.w*(p.n-1)+spaceBound p r*rate p.w

theorem root_cursor (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hz : Stored p q r (Raw.positioned o G) z) :
    Cursor q p.n p.w p.depth r (Raw.positioned o G) z.bank (cuts p.depth 0 p.n ++ []) p.top := by
  obtain ⟨xs,ht,_,hp⟩ := hz.tape
  have hh := generated_le q (Raw.compact_simple _ (List.range p.n)) (Raw.positioned_bound o G hb)
  unfold generate at hh
  rw [List.range_eq_range'] at hh
  rw [List.append_nil]
  exact ⟨safe_cuts (by omega) hh,xs,ht,hp⟩

theorem root (hG : ∀ x, x ∉ G x) (hf : Inverse o f)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hz : Stored p q r (Raw.positioned o G) z) :
    let u := read p z.bank
    Sound q r G f (depth o) 0 p.n o.vertices u.tree ∧
    u.next = p.top+p.w*z.count ∧ u.probes ≤ readBound p r := by
  have hs := load_spec hG hf hf.root (Nat.le_pow_clog (by decide) _) (root_cursor hb hz)
  have he : depth o = p.depth := by rw [depth,Arena.length_eq]; rfl
  have hw := load_probes p.w z.bank p.depth 0 p.n p.top
  rw [show (cuts p.depth 0 p.n).length = _ from p.count] at hw
  dsimp only [read]
  rw [he,load_next]
  refine ⟨hs,congrArg Prod.fst hz.scan_end,hw.trans ?_⟩
  exact Nat.add_le_add (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hs.words)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
