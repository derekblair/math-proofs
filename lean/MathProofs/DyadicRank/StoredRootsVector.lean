import MathProofs.DyadicRank.StoredTrieCell

/-! Save absolute trie roots in traversal order. The reader knows
the count and address width. It needs no node allocation data and
it preserves zero entries for empty tries. -/
noncomputable section
namespace DyadicRank.StoredRoots
open StoredHit (port)
open StoredTrie (push push_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes load)
variable {A c : ℕ} {m : Bank}

def cost (A : ℕ) := port A A + A

def emit (A : ℕ) : List ℕ → ℕ → Bank → Bank × ℕ
  | [], _, m => (m,0)
  | i::is, c, m =>
    let p := push A A i c m
    let u := emit A is p.2.1 p.1
    (u.1,p.2.2+u.2)

def scan (A : ℕ) (m : Bank) : ℕ → ℕ → List ℕ × ℕ
  | 0, _ => ([],0)
  | n+1, c =>
    let z := fetch A c m
    let a := Bits.adc A c A 0
    let t := scan A m n a.1
    (z.1.val::t.1,port A z.2+a.2+t.2)

theorem emit_spec (rs : List ℕ) (hr : ∀ i ∈ rs, i < 2^A)
    (hm : c+rs.length*A ≤ m.size) (ha : c+rs.length*A < 2^A) :
    let z := emit A rs c m
    Window c (c+rs.length*A) m z.1 ∧ z.2 = rs.length*cost A ∧
      scan A z.1 rs.length c = (rs,rs.length*cost A) := by
  induction rs generalizing c m with
  | nil =>
    simp only [emit,scan,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,trivial,trivial⟩
  | cons i is ih =>
    have he : c+(i::is).length*A = c+A+is.length*A := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    rw [he] at hm ha
    obtain ⟨hp,hw,hv,hf⟩ := push_spec (hr i List.mem_cons_self)
      (by omega : c+A ≤ m.size) (by omega : c+A < 2^A)
    obtain ⟨hs,ht,hz⟩ := ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
      (hm.trans_eq hw.size.symm) ha
    have hx := (congrArg Fin.val (hs.read (Or.inl (le_refl (c+A))))).trans hv
    have hu := Bits.adc_spec A c A 0 (by omega) Nat.lt_two_pow_self (by decide)
    have hc : (i::is).length*cost A = cost A+is.length*cost A := by
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    unfold load at hx
    simp only [emit,hp,hf,ht,he,hc]
    simp only [List.length_cons,scan,hu,Nat.add_zero,hx,hz,fetch_probes]
    exact ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (hs.widen (Nat.le_add_right _ _) le_rfl),rfl,rfl⟩

def write (A : ℕ) (rs : List ℕ) (m : Bank) : Bank × ℕ := emit A rs 0 m

def read (A count : ℕ) (m : Bank) : List ℕ × ℕ := scan A m count 0

theorem write_spec (rs : List ℕ) (hr : ∀ i ∈ rs, i < 2^A)
    (hm : rs.length*A ≤ m.size) (ha : rs.length*A < 2^A) :
    let z := write A rs m
    Window 0 (rs.length*A) m z.1 ∧ z.2 = rs.length*cost A ∧
      read A rs.length z.1 = (rs,rs.length*cost A) := by
  simpa only [write,read,Nat.zero_add] using
    (emit_spec (c := 0) (m := m) rs hr (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add]))

end DyadicRank.StoredRoots
