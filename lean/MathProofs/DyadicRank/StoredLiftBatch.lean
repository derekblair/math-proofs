import MathProofs.DyadicRank.StoredLiftPull

/-! Load the collision words into one repeated round. The structural
hypotheses refer only to the body on an all-zero prefix. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit.Stream StoredReuse.Machine
open StoredBit (partitions partitions_le)

structure Plan (q : ℕ) where
  n : ℕ
  p : ℕ
  anchor : Fin n
  body : Code (ZMod q)
  out : ℕ

variable {q : ℕ} (c : Plan q)

def count := (c.p+2)*(2*c.n)
def blank := ports (fun _ => (0 : ZMod q)) (count c)
def supplied :=
  legal (c.body ++ blank c) ∧ spaced (blank c) c.body ∧ c.out ∈ live (c.body ++ blank c)
def packet (v : Weight q) (u : List ℕ) :=
  ports (assign c.n c.anchor.val u v) (count c)
def requests := query c.n (count c)
def schedule (v : Weight q) : Round q :=
  ⟨blank c,c.body,c.out,requests c,(partitions c.p).map (packet c v)⟩

theorem packet_spec (h : supplied c) (v : Weight q) (u : List ℕ) :
    Input c.body (blank c) c.out (requests c) (packet c v u) := by
  have hv := ports_spec (assign c.n c.anchor.val u v) (count c)
  obtain ⟨hl,he⟩ := substitute (assign c.n c.anchor.val u v)
    (fun _ => (0 : ZMod q)) (count c) c.body h.1
  refine ⟨hv.1.trans (ports_spec (fun _ => (0 : ZMod q)) (count c)).1.symm,hv.2.1,hl,?_,fun _ hj => query_live _ hj⟩
  rw [show live (c.body ++ packet c v u) = live (c.body ++ blank c) from he]
  exact h.2.2

theorem fits (h : supplied c) (v : Weight q) :
    fitsRound (schedule c v) c.p.factorial := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · change (query c.n ((c.p+2)*(2*c.n))).length ≤ cursor (c.body ++ blank c)
    rw [query_length]
    refine le_trans ?_ (cursor_le _ _)
    unfold blank
    rw [(ports_spec _ _).1]
    unfold count address
    rw [show (c.p+2)*(2*c.n) = 2*((c.p+2)*c.n) by ring]
    omega
  · change ((partitions c.p).map (packet c v)).length ≤ _
    rw [List.length_map]
    exact partitions_le _
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact packet_spec c h v u

def answer (v : Weight q) (u : List ℕ) :=
  reply c.body c.out (requests c) (packet c v u)

def primal (v : Weight q) (u : List ℕ) := values (c.body ++ packet c v u) c.out

def deriv (v d : Weight q) (u : List ℕ) :=
  flow (tangent c.n (count c) u v d) (c.body ++ packet c v u) c.out

theorem one_word (h : supplied c) (v d : Weight q) (u : List ℕ) :
    applyTo d (distribute c.n u v (requests c) (answer c v u).2) = deriv c v d u := by
  obtain ⟨_,_,hl,hk,_⟩ := packet_spec c h v u
  exact pull_spec c.n c.anchor.val u v d c.body hl hk

end DyadicRank.StoredLift
