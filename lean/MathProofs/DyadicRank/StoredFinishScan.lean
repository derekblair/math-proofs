import MathProofs.DyadicRank.StoredFinishRound

/-! Process the screened list in pop order. The only common state
passed between rounds is the running modulus. No special first digit
is needed, since installation has already cleared the span. -/
noncomputable section
namespace DyadicRank.StoredFinish
open StoredReserve (Files Program emptyFiles)
open StoredTranslate (Block chain Runs)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Compaction (zero_load)
open Sieve.Pinned.Discovery.Bitmap.Slab (field_end)
variable {ws : List ℕ} {s k b B A U C : ℕ} {qs : List ℕ}

def scan (a : Block ws s k) (b B : ℕ) (y : Entry → Source ws s) :
    (qs : List ℕ) → (∀ q ∈ qs, Nat.Prime q) → Program ws ℕ
  | [], _ => .done 1
  | q::ps, hp =>
    chain (scan a b B y ps (fun p h => hp p (List.mem_cons_of_mem _ h))) fun m =>
    chain (turn a b B m q (y ⟨q,hp q List.mem_cons_self⟩)) fun _ =>
      .done (Wide.multiply k m (b+1) q).1

theorem blank (ws : List ℕ) : Sized (emptyFiles ws) := fun _ => Array.size_replicate

theorem initial (a : Block ws s k) (b B : ℕ) (z : Fin s → ℤ) :
    Holds a b B z [] (emptyFiles ws) := by
  intro i
  apply Fin.ext
  have hz := zero_load k _ _ ((field_end 0 k i.isLt).trans a.room)
  exact hz.trans (Arena.narrow_ok k 0 (by positivity)).symm

set_option maxHeartbeats 1800000 in
theorem scan_run (a : Block ws s k) (y : Entry → Source ws s) (z : Fin s → ℤ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, Nat.Prime q)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (hB : B < 2^k) (hk : qs.prod < 2^k)
    (hy : ∀ q ∈ qs, ∀ hq, Good a A U C q (y ⟨q,hq⟩) z) :
    ∃ f, Holds a b B z qs f ∧
      Runs A (emptyFiles ws) (scan a b B y qs hp) qs.prod f (qs.length*rate a A U C) := by
  induction qs with
  | nil => exact ⟨_,initial a b B z,Runs.done _ _ _ _⟩
  | cons q ps ih =>
    let pq := hp q List.mem_cons_self
    have ht : ∀ p ∈ ps, Nat.Prime p := fun p h => hp p (List.mem_cons_of_mem _ h)
    have hu : ∀ p ∈ ps, p ≤ 2^b := fun p h => hb p (List.mem_cons_of_mem _ h)
    have hc := (List.pairwise_cons.mp co).2
    rw [List.prod_cons] at hk
    have hv := (Nat.le_mul_of_pos_left ps.prod pq.pos).trans_lt hk
    obtain ⟨g,hg,hr⟩ := ih hc ht hu hv (fun p h => hy p (List.mem_cons_of_mem _ h))
    obtain ⟨f,hf,he⟩ := turn_run a (y ⟨q,pq⟩) z hc ht hu hB hv
      (hy q List.mem_cons_self pq) (sized (blank ws) hr) hg
    have hq : q < 2^(b+1) := by
      have := hb q List.mem_cons_self
      have hpos := pq.pos
      rw [pow_succ]
      omega
    have hm : (Wide.multiply k ps.prod (b+1) q).1 = q*ps.prod :=
      (congrArg Prod.fst (Wide.multiply_spec _ _ _ _ hv hq
        ((Nat.mul_comm ps.prod q).trans_lt hk))).trans (Nat.mul_comm _ _)
    refine ⟨f,hf,?_⟩
    rw [scan,List.length_cons,Nat.succ_mul,List.prod_cons]
    refine Runs.thenDo hr ?_
    refine Runs.more (c := rate a A U C + 0) ?_ (by omega)
    refine Runs.thenDo he ?_
    change Runs A f (.done (Wide.multiply k ps.prod (b+1) q).1) (q*ps.prod) f 0
    rw [hm]
    exact Runs.done _ _ _ _

end DyadicRank.StoredFinish
