import MathProofs.DyadicRank.StoredPathPack

/-! Build a target mask once. Insert a record for every source,
including those whose list has no surviving entries. All temporary
masks and superseded paths count against the same frontier. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Row Panel Input height member)
variable {n A p : ℕ} {s : Heap} {r : Row n}

abbrev PanelAt (A : ℕ) (s : Heap) (P : Panel n) (p : ℕ) :=
  Tree A (RowAt A) s (height n) P p

def fill (A : ℕ) (N : Input n) (p : ℕ) (s : Heap) : List (Fin n) → ℕ × Heap
  | [] => (0,s)
  | x::xs =>
    let a := fill A N p s xs
    let b := pack A (some p) a.2 (N x)
    let z := insert A b.seen b.keys (height n) x.val a.1 b.heap
    (z.1,tick z.2 1)

set_option maxHeartbeats 1200000 in
theorem fill_spec (hn : n ≤ 2^A) (N : Input n)
    (h : Tree A blank s (height n) r.seen p) (xs : List (Fin n))
    (hm : Room A s (Route.fill N r xs).2) :
    let a := fill A N p s xs
    let b := Route.fill N r xs
    Step A s a.2 b.2 ∧ PanelAt A a.2 b.1 a.1 := by
  induction xs with
  | nil => exact ⟨Step.refl A s,.nil _⟩
  | cons x xs ih =>
    let v := Route.pack (member r) (N x)
    let c := (Route.fill N r xs).2
    have he : (Route.fill N r (x::xs)).2 = c+v.cost+(height n+1)+1 := by
      rw [Route.fill,Route.write_cost]
    rw [he] at hm
    obtain ⟨ha,ia⟩ := ih (hm.less (show c ≤ _ by omega))
    obtain ⟨hb,ib⟩ := pack_spec hn (FilterAt.mask (r := r) (h.keep (blank_stable A) ha))
      (N x) (ha.next (hm.less (show c+v.cost ≤ _ by omega)))
    obtain ⟨ht,it⟩ := insert_spec (R := RowAt A) (stable A n) ib ib.seen.fits ib.keys.fits
      (ia.keep (stable A n) hb) ((ha.thenDo hb).next (hm.less (Nat.le_succ _))) x.val
    have hk : 1 ≤ 1*rate A := by rw [Nat.one_mul,rate]; omega
    dsimp only
    rw [he]
    exact ⟨((ha.thenDo hb).thenDo ht).thenDo (tick_spec _ hk),
      it.keep (stable A n) (tick_spec _ hk)⟩

def panel (A : ℕ) (N : Input n) (xs ys : List (Fin n)) (s : Heap) :=
  let z := pack A none s ys
  fill A N z.seen z.heap xs

theorem panel_spec (hn : n ≤ 2^A) (N : Input n) (xs ys : List (Fin n))
    (hm : Room A s (Route.panel N xs ys).2) :
    let a := panel A N xs ys s
    let b := Route.panel N xs ys
    Step A s a.2 b.2 ∧ PanelAt A a.2 b.1 a.1 := by
  change Room A s ((Route.mask ys).cost + (Route.fill N (Route.mask ys) xs).2) at hm
  obtain ⟨ha,ia⟩ := pack_spec hn FilterAt.all ys (hm.less (Nat.le_add_right _ _))
  obtain ⟨hb,ib⟩ := fill_spec (r := Route.mask ys) hn N ia.seen xs (ha.next hm)
  exact ⟨ha.thenDo hb,ib⟩

end DyadicRank.StoredPath
