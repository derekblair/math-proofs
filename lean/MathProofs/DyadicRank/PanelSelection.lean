import MathProofs.DyadicRank.PanelRates

/-! Selection on the packed host, including the actual candidate squares.
The winning identifiers can differ from those of the older sparse plan. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Finset
variable {n p r : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}
variable {I : Type}

/-- Reserve one overlap word write per heap read, which suffices since
every query reads at least one cell. -/
def queryUnits (n w reads adder : ℕ) :=
  reads * (traffic w + bits (limit (Fin n))) + adder

def probeUnit (n w : ℕ) := (height n+1)*(traffic w + bits (limit (Fin n)) + 1)

theorem queryUnits_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (s u : Finset xs.toFinset) :
    let a := field h p xs
    let R := support N xs.toFinset ys.toFinset
    queryUnits n w (box a Arena.Sum.reads s u) (box a Arena.Sum.columns s u) ≤
      (2*s.card + mass R s)*u.card*probeUnit n w := by
  intro a R
  have hg (i : xs.toFinset) := (panel_spec N xs ys i.val (List.mem_toFinset.mp i.property)).1
  have he (i j : xs.toFinset) := Arena.query_eq t _ _ (hg i) (hg j)
  have hr : box a Arena.Sum.reads s u = queryCost xs (panel N xs ys).1 s u :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => (he i j).2.1
  have hc := box_le a (fun i j => (he i j).2.2) s u
  unfold queryUnits
  refine (Nat.add_le_add le_rfl hc).trans_eq ?_
  rw [hr,Route.query_eq]
  unfold R probeUnit
  ring

/-- An equality test by opposite comparisons, or one positional gather. -/
def keyFee (n : ℕ) := 2 * bits (limit (Fin n)) + 2

def selectionUnits (n w : ℕ) (z : Selected I) :=
  queryUnits n w z.reads z.adder + z.algebra + z.tests * keyFee n

def voteRate (n r : ℕ) :=
  logs (2*r) (limit (Fin n)) * PanelVote.voteFee (2*r) (limit (Fin n)) +
    (1+4*r)*keyFee n

def levelUnits (n w r : ℕ) (R : I → Finset (Fin n)) (s : Finset I) :=
  (2*s.card+mass R s)*(2*r)*probeUnit n w + s.card*voteRate n r

theorem panelBatch_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (v : Array xs.toFinset) (hv : v.toList.Nodup) (s : Finset xs.toFinset)
    (hs : keys v ⊆ s) (hr : (keys v).card ≤ 2*r) (c : ℕ) (hc : c ≤ 2*(keys v).card^2) :
    selectionUnits n w (panelBatch h p xs v hv) + c*keyFee n ≤
      levelUnits n w r (support N xs.toFinset ys.toFinset) s := by
  let z := panelBatch h p xs v hv
  let R := support N xs.toFinset ys.toFinset
  let a := field h p xs
  let W := limit (Fin n)
  have hd := (card_le_card hs)
  have hm : mass R (keys v) ≤ mass R s :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have hx (f : Arena.Sum → ℕ) :
      total f (pack (positions v hv) (positions v hv) (fun i j => a i.val j.val)) =
        box a f (keys v) (keys v) := by
    let m := fun i j : keys v => a i.val j.val
    exact (pack_total (positions v hv) (positions v hv) m f).trans ((total_eq m f).symm.trans (square_total a _ f))
  have hq : queryUnits n w z.reads z.adder ≤ (2*s.card+mass R s)*(2*r)*probeUnit n w := by
    let m := fun i j : keys v => a i.val j.val
    let cells := pack (positions v hv) (positions v hv) m
    change queryUnits n w (total Arena.Sum.reads cells) (total Arena.Sum.columns cells) ≤ _
    unfold cells m
    rw [hx Arena.Sum.reads,hx Arena.Sum.columns]
    refine (queryUnits_le w t (keys v) (keys v)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.add_le_add (Nat.mul_le_mul_left _ hd) hm) hr)
  rw [key_count v hv] at hd hr hc
  have ha : z.algebra ≤ s.card * (logs (2*r) W * PanelVote.voteFee (2*r) W) := by
    rw [show z.algebra = _ from (panelBatch_spec t v hv).2]
    split
    · exact Nat.zero_le _
    next hn =>
      rw [← mul_assoc]
      exact Nat.mul_le_mul ((rounds_le hr (Nat.pos_of_ne_zero hn)).trans
        (Nat.mul_le_mul_right _ hd)) (PanelVote.voteFee_mono W hr)
  have hk : z.tests + c ≤ s.card * (1+4*r) := by
    change v.size + c ≤ _
    have hu := Nat.mul_le_mul hd hr
    nlinarith
  change queryUnits n w z.reads z.adder + z.algebra + z.tests*keyFee n + c*keyFee n ≤ _
  rw [add_assoc,← add_mul]
  refine (Nat.add_le_add (Nat.add_le_add hq ha) (Nat.mul_le_mul_right _ hk)).trans_eq ?_
  dsimp only [levelUnits,voteRate,R,W]
  ring

theorem panelTree_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) (hp : 1 ≤ r)
    (d : ℕ) (vs : List xs.toFinset) (hn : vs.Nodup) (hd : vs.length ≤ 2^d) :
    selectionUnits n w (panelTree h p xs d vs) ≤
      (d+1) * levelUnits n w r (support N xs.toFinset ys.toFinset) vs.toFinset := by
  have hb (j l) : (keys (panelTree h p xs j l).ids).card ≤ r := by
    have he := (panelTree_basis t j l).size
    rw [rows_eq] at he
    exact he.le.trans ((Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_submatrix_le _ _ _).trans hr))
  induction d generalizing vs with
  | zero =>
    let v := (uniqueIds vs).1.toArray
    have hv : v.toList.Nodup := by simpa [v] using (unique_spec vs).1
    have he : keys v = vs.toFinset := by simp [keys,v,(unique_spec vs).2.1]
    have hk : (keys v).card ≤ 2*r := by
      rw [he,List.toFinset_card_of_nodup hn]
      rw [pow_zero] at hd
      omega
    have hc : (uniqueIds vs).2 ≤ 2*(keys v).card^2 := by
      rw [he,List.toFinset_card_of_nodup hn]
      have := (unique_spec vs).2.2.2
      omega
    refine le_trans (le_of_eq ?_) (le_trans (panelBatch_le w t v hv vs.toFinset he.subset hk _ hc) ?_)
    · simp only [panelTree,selectionUnits,v,add_mul]
      ring
    · rw [zero_add,one_mul]
  | succ d ih =>
    obtain ⟨hl,hu,hj⟩ := shores hn
    rw [pow_succ] at hd
    have h₁ := ih (left vs) hl (by simp only [left,List.length_take]; omega)
    have h₂ := ih (right vs) hu (by simp only [right,List.length_drop]; omega)
    let a := panelTree h p xs d (left vs)
    let b := panelTree h p xs d (right vs)
    let u := mergeIds a.ids b.ids
    have he : keys u.1 = keys a.ids ∪ keys b.ids := (merge_spec _ _).2.1
    have hs : keys u.1 ⊆ vs.toFinset := by
      rw [he,← Sparse.partition vs]
      exact union_subset_union (panelTree_basis t d _).subset (panelTree_basis t d _).subset
    have hk : (keys u.1).card ≤ 2*r := by
      rw [he,two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (hb _ _) (hb _ _))
    have hz := panelBatch_le w t u.1 (merge_spec a.ids b.ids).1 _ hs hk u.2 (merge_tests a b)
    refine le_trans (le_of_eq ?_) ((Nat.add_le_add (Nat.add_le_add h₁ h₂) hz).trans_eq ?_)
    · simp only [panelTree,selectionUnits,queryUnits,u,a,b]
      ring
    · unfold levelUnits mass
      rw [← Sparse.partition vs, sum_union hj, card_union_of_disjoint hj]
      ring

theorem chosen_le (w : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) (hp : 1 ≤ r) :
    selectionUnits n w (chosen h p xs) ≤ (height n+1) *
      ((2*xs.toFinset.card+arcs N xs.toFinset ys.toFinset)*(2*r)*probeUnit n w +
        xs.toFinset.card*voteRate n r) := by
  let o := listing xs.toFinset
  have hh := panelTree_le w t hr hp (depth o) o.vertices o.nodup (Nat.le_pow_clog (by decide) _)
  have hm : mass (support N xs.toFinset ys.toFinset) univ = arcs N xs.toFinset ys.toFinset :=
    sum_attach xs.toFinset (fun i => ((N i).toFinset ∩ ys.toFinset).card)
  have he : depth o ≤ height n := by
    rw [show depth o = _ from listing_depth xs.toFinset]
    exact Nat.clog_mono_right 2 (by simpa using card_le_univ xs.toFinset)
  rw [o.covers,levelUnits,hm,card_univ,Fintype.card_coe] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ he))

end DyadicRank.Cache.Slots
