import MathProofs.HasseJump.AnnotationSparseCount

/-! # Bounding actual stored records, without injectivity of the decoder -/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

def rawSize (m : ℕ) := 2 ^ (m + 3 * (m * m))

def size : ℕ → ℕ → ℕ
  | 0, m => rawSize m
  | d+1, m => rawSize m * 2 ^ size d (m * 2)

def reportSize (k : ℕ) := size 4 (k * 4) * 2

private def fields (K : Type) :
    Raw K ≃ Finset K × Finset (K × K) × Finset (K × K) × Finset (K × K) where
  toFun s := (s.used,s.apart,s.arcs,s.chosen)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance rawFintype (K : Type) [Fintype K] : Fintype (Raw K) :=
  Fintype.ofEquiv _ (fields K).symm

private theorem raw_card (K : Type) [Fintype K] :
    Fintype.card (Raw K) = rawSize (Fintype.card K) := by
  rw [Fintype.card_congr (fields K)]
  simp only [Fintype.card_prod,Fintype.card_finset,rawSize,← pow_add]
  congr 1
  ring

theorem card_store (K : Type) [Fintype K] : Nat.card (Store K) = size 4 (Fintype.card K) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Store,Next,Fintype.card_prod,Fintype.card_finset,raw_card,Fintype.card_bool,size]

theorem card_report (K : Type) [Fintype K] :
    Nat.card (Report K) = reportSize (Fintype.card K) := by
  have h := card_store (Ports K)
  rw [Nat.card_eq_fintype_card] at h ⊢
  unfold Report
  rw [Fintype.card_prod,h]
  simp only [Ports,Fintype.card_prod,Fintype.card_bool,reportSize,show 2 * 2 = (4 : ℕ) from rfl]

variable {V K : Type} [DecidableEq K] [Fintype K] [DecidableEq V]
  {ks : List K} {t : Term V K}

theorem stored_size (all : ∀ i, i ∈ ks) (valid : t.Valid) {p : List Bool}
    {x : Row K × ℕ} (hx : x ∈ (table ks t).query p) : x.1.2 ≤ t.verts.card := by
  have mem := (table_matches all t).stored hx
  obtain ⟨w,hw⟩ := (Counter.table_correct all t).stored p _ mem
  obtain ⟨u,X,f,s,parse,eq⟩ := Counter.mem_entry hw
  have len : Script.tails s = x.1.2 := congrArg (fun z : List Bool × Counter.Row K => z.2.2) eq
  rw [← len]
  exact parse.tails_le valid

theorem keys_bound (all : ∀ i, i ∈ ks) (valid : t.Valid) (p : List Bool) :
    ((table ks t).query p).card ≤ reportSize (Fintype.card K) * (t.verts.card + 1) := by
  let a := table ks t
  have sub : (a.query p).image Prod.fst ⊆
      (univ : Finset (Report K)) ×ˢ range (t.verts.card + 1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (stored_size all valid hx))⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (a.unique p),card_product,card_univ,card_range,
    ← Nat.card_eq_fintype_card,card_report] at le
  exact le

end HasseJump.Clique.Verifier.Sparse
