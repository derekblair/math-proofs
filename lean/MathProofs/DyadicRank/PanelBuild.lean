import MathProofs.DyadicRank.PanelSelection
import MathProofs.DyadicRank.PanelProduct
import MathProofs.DyadicRank.BoardSpace
import MathProofs.DyadicRank.SelectionCost

/-! Build the panel tree with the signed feeds, payload writes and
one selection bank. No rank or basis is an input to the builder. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Finset
variable {n p d r : ℕ} {h : Heap n} {N : Input n} {xs ys vs : List (Fin n)}

def rectangleUnits (n w : ℕ) (cells : Array Arena.Sum) :=
  queryUnits n w (total Arena.Sum.reads cells) (total Arena.Sum.columns cells)

theorem rectangleUnits_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    rectangleUnits n w (rectangleCells h p xs (chosen h p xs)) ≤
      (2*xs.toFinset.card+arcs N xs.toFinset ys.toFinset)*r*probeUnit n w := by
  let z := chosen h p xs
  let a := field h p xs
  let m := fun (i : xs.toFinset) (j : keys z.ids) => a i j.val
  have he (f : Arena.Sum → ℕ) : total f (pack (rowOrder xs) (winnerOrder z) m) =
      box a f univ (keys z.ids) :=
    (pack_total (rowOrder xs) (winnerOrder z) m f).trans ((total_eq m f).symm.trans (rectangle_total a _ f))
  have hm : mass (support N xs.toFinset ys.toFinset) univ = arcs N xs.toFinset ys.toFinset :=
    sum_attach xs.toFinset (fun i => ((N i).toFinset ∩ ys.toFinset).card)
  have hq := queryUnits_le w t univ (keys z.ids)
  dsimp only at hq
  rw [card_univ,Fintype.card_coe,hm] at hq
  change queryUnits n w
    (total Arena.Sum.reads (pack (rowOrder xs) (winnerOrder z) m))
    (total Arena.Sum.columns (pack (rowOrder xs) (winnerOrder z) m)) ≤ _
  rw [he,he]
  exact hq.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (chosen_rank t hr)))

theorem rowOrder_size (xs : List (Fin n)) :
    (uniqueIds xs).1.toArray.size = xs.toFinset.card := by
  have e := List.toFinset_card_of_nodup (unique_spec xs).1
  rw [(unique_spec xs).2.1] at e
  simpa using e.symm

theorem packedBits_le (α : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    boardBits (payload (packedRun α h p xs).1) ≤
      xs.toFinset.card * perVertex n r + (spanBits n r+1) := by
  let z := chosen h p xs
  let b := payload (packedRun α h p xs).1
  have he : z.ids.size = (keys z.ids).card := (key_count z.ids z.nodup).symm
  have hi : z.ids.size ≤ xs.toFinset.card := by
    rw [he]
    simpa only [Fintype.card_coe] using card_le_univ (keys z.ids)
  have hc : b.coeffs.size = xs.toFinset.card * z.ids.size := by
    simp only [b,payload,packedRun,packOutputs,pack,Array.size_ofFn,rowOrder_size,z]
  have hd : (keys z.ids).card ≤ r := chosen_rank t hr
  have hm := hc.le.trans (Nat.mul_le_mul_left _ (he.le.trans hd))
  change z.ids.size*height n + (b.coeffs.size+1)*(spanBits n (keys z.ids).card+1) ≤ _
  unfold perVertex
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ hi)
    (Nat.mul_le_mul (Nat.succ_le_succ hm) (Nat.succ_le_succ (span_mono n hd)))).trans ?_
  nlinarith

def buildPanel (α w : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  let z := chosen h p xs
  let cells := rectangleCells h p xs z
  let b := packOutputs α xs z (encode (bits (limit (Fin n))) cells)
  (b.1,selectionUnits n w z + rectangleUnits n w cells + b.2 + boardBits (payload b.1))

def arcRate (n w r : ℕ) := ((height n+1)*(2*r)+r)*probeUnit n w

def vertexRate (n w r α : ℕ) :=
  2*arcRate n w r + (height n+1)*voteRate n r +
    (Bits.uniformRate (Fin n) r α + Bits.divisorRate (Fin n) r) + perVertex n r

def fixedFee (n r : ℕ) := Bits.boardBudget (Fin n) 0 + (spanBits n r+1)

theorem buildPanel_spec (α w : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) (hp : 1 ≤ r) :
    (buildPanel α w h p xs).1 = (chosenRun α h p xs).1 ∧
    (buildPanel α w h p xs).2 ≤ arcs N xs.toFinset ys.toFinset * arcRate n w r +
      xs.toFinset.card * vertexRate n w r α + fixedFee n r := by
  have he := packedRun_eq α t
  have hc := packedRun_le α t hr
  have hb := packedBits_le α t hr
  dsimp only [packedRun,rectangleWords] at he hc hb
  dsimp only [buildPanel]
  constructor
  · have e := congrArg Prod.fst he
    exact e
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (chosen_le w t hr hp)
    (rectangleUnits_le w t hr)) hc) hb).trans_eq ?_
  unfold vertexRate arcRate fixedFee
  ring

/-- Two directory reads and two board writes at every internal node.
The boards themselves are returned with the charge. -/
def buildTree (α w : ℕ) (h : Heap n) : (d : ℕ) → (vs : List (Fin n)) → ℕ → Tree d vs × ℕ
  | 0, _, _ => ((),0)
  | d+1, vs, p =>
    let a := h.read (p-1)
    let b := h.read p
    let l := buildTree α w h d (left vs) a.1
    let u := buildTree α w h d (right vs) a.2
    let x := buildPanel α w h b.1 (left vs)
    let y := buildPanel α w h b.2 (right vs)
    ((l.1,u.1,x.1,y.1),l.2+u.2+x.2+y.2+2*traffic w)

def treeBudget (n w r α d a m : ℕ) :=
  m * arcRate n w r + d*a * vertexRate n w r α + directoryFee d*(fixedFee n r+traffic w)

theorem buildTree_spec (α w : ℕ) (t : Represents h d p (route N d vs).1)
    (hr : bounded (host N) r d vs) (hp : 1 ≤ r) (hn : vs.Nodup) :
    (buildTree α w h d vs p).1 = capture α h d vs p ∧
    (buildTree α w h d vs p).2 ≤
      treeBudget n w r α d vs.toFinset.card (arcs N vs.toFinset vs.toFinset) := by
  induction d generalizing vs p with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    obtain ⟨nl,nu,hj⟩ := shores hn
    obtain ⟨el,cl⟩ := ih t.2.1 hl nl
    obtain ⟨eu,cu⟩ := ih t.2.2.1 hu nu
    obtain ⟨ex,cx⟩ := buildPanel_spec α w t.2.2.2.1 hx hp
    obtain ⟨ey,cy⟩ := buildPanel_spec α w t.2.2.2.2 hy hp
    constructor
    · rw [buildTree,capture]
      have e := congrArg₂ Prod.mk el (congrArg₂ Prod.mk eu (congrArg₂ Prod.mk ex ey))
      exact e
    · rw [buildTree]
      refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cl cu) cx) cy)
        (le_refl (2*traffic w))).trans_eq ?_
      unfold treeBudget
      rw [← Sparse.partition vs,arcs_split N hj,card_union_of_disjoint hj,directoryFee]
      ring

def buildResident (α w : ℕ) (o : Order (Fin n)) (v : Image n) :=
  let z := buildTree α w v.mem (depth o) o.vertices v.root
  (z.1,v.mem.ticks*traffic w + bankCharge n + z.2)

def buildArchive (α : ℕ) (o : Order (Fin n)) (N : Input n) :=
  buildResident α (word n (Arena.entries N)) o (restore n (Arena.compile o N))

def archiveBudget (n m r α : ℕ) :=
  let w := word n m
  setup n m*traffic w + bankBudget n + treeBudget n w r α (height n) n m

theorem buildArchive_spec (α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) :
    (buildArchive α o N).1 = boards α o (restore n (Arena.compile o N)) ∧
    (buildArchive α o N).2 ≤ archiveBudget n (Arena.entries N) r α := by
  have e := (compiled o N).1
  let w := word n (Arena.entries N)
  obtain ⟨he,hc⟩ := buildTree_spec α w e.tree hr hp o.nodup
  have ha : arcs N univ univ ≤ Arena.entries N :=
    sum_le_sum fun i _ => (card_le_card inter_subset_left).trans (N i).toFinset_card_le
  rw [o.covers,card_univ,Fintype.card_fin] at hc
  refine ⟨he,Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ e.cost) (bank_le n))
    (hc.trans ?_)⟩
  rw [depth_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _) _

end DyadicRank.Cache.Slots
