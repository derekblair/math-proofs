import MathProofs.DyadicRank.BitmapLoad

/-! Logical storage and traffic of the bounded metadata. Account
for all table slots including vacancies. A successful scan ends at
the absolute stop stored by the writer, so reading the ticket suffices
for charging. No scan is repeated to recover its length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
open Packed (headWidth dataWidth payloadBits)
variable {n i : ℕ} {a b : Heap n} {t : Ticket n}

def ticketBits (n : ℕ) := 1 + 3*(headWidth n+dataWidth n) + Forward.width n

def bits (a : Heap n) :=
  payloadBits n a.mem.headers.size a.mem.images.size +
    a.heads.size + a.data.size + a.book.size*ticketBits n

theorem footprint (ha : Valid a) :
    let g := cursorWidth n
    bits a = g*(5*a.heads.size+a.data.size) + a.heads.size + a.data.size +
      a.book.size*(1+15*g+Forward.width n) := by
  simp only [bits,← ha.left,← ha.right,payloadBits,Packed.headBits,ticketBits,headWidth,dataWidth]
  ring

theorem Placed.bits_eq {p : ℕ} {N : Route.Input n} (h : Placed a b i t N p) (ha : Valid a) :
    bits b = bits a := by
  simp only [footprint h.valid,footprint ha,h.heads,h.data,h.size]

theorem Freed.bits_eq (h : Freed a b i t) (ha : Valid a) : bits b = bits a := by
  simp only [bits,h.mem,h.size,h.valid.left,h.valid.right,ha.left,ha.right]

/-- Two initial cursor writes. Each read gets an end check, a
cursor test, a bit transfer, a branch, an increment and a base
selection. Allow both tests at the last position even on overflow. -/
def searchFee (D r : ℕ) :=
  let checks := (2*D+1)+1 + (D+1)
  2*D + r*(checks + transfer D 1 + 1 + D + D) + checks

theorem searchFee_eq (D r : ℕ) : searchFee D r = r*(6*D+6) + (5*D+3) := by
  unfold searchFee transfer
  ring

theorem search_bound {D : ℕ} (u : Array Bool) (k : Arena.Word D) (hu : u.size < 2^D) :
    searchFee D (search u k).reads ≤ searchFee D u.size := by
  have h := (search_spec u k hu).bound
  rw [zero_add] at h
  rw [searchFee_eq,searchFee_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem probes (ha : Valid a) (h : Site a i t.count t.base) (hs : Sized t)
    (he : t.base = base a t.count) :
    (search a.heads t.count.heads).reads = t.h1.val ∧
      (search a.data t.count.data).reads = t.d1.val := by
  have hh := ((search_spec a.heads t.count.heads ha.heads).hit
    ((search_iff _ _ ha.heads).mpr ⟨_,h.heads⟩)).2
  have hd := ((search_spec a.data t.count.data ha.data).hit
    ((search_iff _ _ ha.data).mpr ⟨_,h.data⟩)).2
  rw [zero_add] at hh hd
  rw [hs.heads,hs.data,Ticket.h0,Ticket.d0,he]
  exact ⟨hh,hd⟩

/-- A full acquire, one resumed read and a release. Five table
transfers cover the three lookups and two updates. The two old
capacity comparisons in the reservation charge remain as slack. -/
def tariff (n m x y e u : ℕ) :=
  5*transfer (cursorWidth m) (ticketBits n) + 3 +
    searchFee (headWidth n) x + searchFee (dataWidth n) y +
    2*(writeFee (headWidth n) e + writeFee (dataWidth n) u)

def charge (m : ℕ) (t : Ticket n) :=
  tariff n m t.h1.val t.d1.val t.count.heads.val t.count.data.val

def limit (a : Heap n) :=
  tariff n a.book.size a.heads.size a.data.size a.heads.size a.data.size

theorem charge_le (ha : Valid a) (ht : slot a i = some t) :
    charge a.book.size t ≤ limit a := by
  have hh := ha.headers.bound i t ht
  have hd := ha.images.bound i t ht
  have hs := ha.lengths i t ht
  have he : t.count.heads.val ≤ a.heads.size :=
    (Nat.le_add_left _ _).trans (hs.heads.symm.trans_le hh)
  have hu : t.count.data.val ≤ a.data.size :=
    (Nat.le_add_left _ _).trans (hs.data.symm.trans_le hd)
  unfold charge limit tariff
  simp only [searchFee_eq,writeFee]
  gcongr

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
