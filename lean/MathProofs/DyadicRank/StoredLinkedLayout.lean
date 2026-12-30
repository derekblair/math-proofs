import MathProofs.DyadicRank.StoredLinkedCollect
import MathProofs.DyadicRank.StoredLinkedWrite

/-! An explicit source layout for every order and raw input. Reserve
one extra bit between headers and cells so even a zero-length table
cannot put the first cell at the null address. The fee covers cell
allocation and header writes from available values and head words. -/
noncomputable section
namespace DyadicRank.StoredLinked
open MomentStream (raw raw_eq)
open Route (Input)
open StoredPath (Heap Room)
open StoredTrie (stride buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A n : ℕ} {m : Bank}

def firstCell (A n : ℕ) := 1+(n+1)*A

def footprint (A n e : ℕ) := firstCell A n+(e+n)*stride A

def width (n e : ℕ) := StoredTrie.width (n+1+(e+n))

theorem widths (n e : ℕ) :
    n ≤ 2^width n e ∧ footprint (width n e) n e < 2^width n e := by
  let A := width n e
  have ha : 1+(n+1+(e+n))*stride A < 2^A := StoredTrie.width_spec _
  have hp : n+1 ≤ (n+1)*stride A := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hs : (n+1)*A ≤ (n+1)*stride A :=
    Nat.mul_le_mul_left _ (by unfold stride; omega)
  rw [Nat.add_mul (n+1) (e+n)] at ha
  change n ≤ 2^A ∧ 1+(n+1)*A+(e+n)*stride A < 2^A
  omega

def make (A : ℕ) (o : Order (Fin n)) (N : Input n) (m : Bank) : Bank × ℕ :=
  let t := collect A N o.vertices ⟨firstCell A n,m,0⟩ (List.finRange n)
  let u := StoredRoots.write A t.1 t.2.mem
  (u.1,t.2.fee+u.2)

def price (A n e : ℕ) := (e+n)*buildRate A+(n+1)*StoredRoots.cost A

theorem make_spec (o : Order (Fin n)) (N : Input n) (hn : n ≤ 2^A)
    (ha : footprint A n (Arena.entries N) < 2^A)
    (hm : footprint A n (Arena.entries N) ≤ m.size) :
    let z := make A o N m
    Window 0 (footprint A n (Arena.entries N)) m z.1 ∧ Image A o N z.1 ∧
      z.2 = price A n (Arena.entries N) := by
  let e := Arena.entries N
  let s : Heap := ⟨firstCell A n,m,0⟩
  let t := collect A N o.vertices s (List.finRange n)
  have hk : raw N (List.finRange n)+o.vertices.length = e+n := by rw [raw_eq,Arena.length_eq]
  have hr : Room A s (raw N (List.finRange n)+o.vertices.length) := by
    rw [hk]
    exact ⟨Nat.add_pos_left Nat.zero_lt_one _,hm,ha⟩
  obtain ⟨hs,hi,hc⟩ := collect_spec hn (le_refl s.endPos) N o.vertices (List.finRange n) hr
  rw [hk] at hs hc
  have ht : Window (firstCell A n) (footprint A n e) m t.2.mem :=
    hs.edit.widen le_rfl hs.bound
  have hl : t.1.length = n+1 := hi.length.trans (by rw [List.length_finRange])
  have hb : (n+1)*A ≤ firstCell A n := Nat.le_add_left _ _
  have hd : (n+1)*A ≤ footprint A n e := hb.trans (Nat.le_add_right _ _)
  have hf : (n+1)*A < 2^A := hd.trans_lt ha
  have hz : (n+1)*A ≤ t.2.mem.size := (hd.trans hm).trans_eq ht.size.symm
  obtain ⟨hw,hu,hv⟩ := StoredRoots.write_spec (m := t.2.mem) t.1 hi.fits
    (by rw [hl]; exact hz) (by rw [hl]; exact hf)
  rw [hl] at hw hu hv
  have hx : (StoredRoots.scan A (StoredRoots.write A t.1 t.2.mem).1
      ((List.finRange n).length+1) 0).1 = t.1 := by
    rw [List.length_finRange]
    exact congrArg Prod.fst hv
  obtain ⟨hg,ho⟩ := hi.read (hw.widen le_rfl hb) (c := 0)
    (by rw [List.length_finRange,Nat.zero_add]; exact hf) hx
  rw [List.length_finRange,Nat.zero_add] at ho
  have hy : t.2.fee = (e+n)*buildRate A := hc.trans (Nat.zero_add _)
  exact ⟨(ht.widen (Nat.zero_le _) le_rfl).trans (hw.widen le_rfl hd),
    ⟨hz.trans_eq hw.size.symm,hf,hg,ho⟩,congrArg₂ Nat.add hy hu⟩

theorem exists_image (o : Order (Fin n)) (N : Input n) :
    let e := Arena.entries N
    let W := width n e
    ∃ m : Bank, m.size = footprint W n e ∧ Image W o N m := by
  let e := Arena.entries N
  let W := width n e
  let a : Bank := Array.replicate (footprint W n e) (Arena.narrow 1 0)
  have he : a.size = footprint W n e := by simp [a]
  obtain ⟨hn,ha⟩ := widths n e
  obtain ⟨hw,hi,_⟩ := make_spec o N hn ha he.ge
  exact ⟨_,hw.size.trans he,hi⟩

end DyadicRank.StoredLinked
