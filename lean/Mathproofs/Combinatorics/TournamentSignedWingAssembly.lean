import Mathproofs.Combinatorics.TournamentSignedWingRank
import Mathproofs.Combinatorics.TournamentMedianOrders

/-! Assembling the analytic rank theorem on a real median-order window. -/

namespace Sumner.SignedWing

open scoped BigOperators
open Sumner.MedianOrders
open Sumner.FourCore

variable {V K : Type*} [DecidableEq V]

/-- Recover the actual assignments in an allocator derivation, with the
    input order retained even when two different jobs happen to coincide. -/
private theorem indexed_allocation (rows : List (RankedJob V)) (U : Finset V)
    (alloc : Allocation (rows.map RankedJob.job) U) :
    ∃ pick : Fin rows.length → Finset V,
      (∀ i, pick i ⊆ rows[i].job.pool ∧ (pick i).card = rows[i].job.demand ∧
        pick i ⊆ U) ∧ Pairwise (fun i j => Disjoint (pick i) (pick j)) := by
  induction rows generalizing U with
  | nil =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | cons r rs ih =>
    simp only [List.map_cons] at alloc
    cases alloc with
    | @cons _ _ P Q hP hPc hPQ hRest =>
      obtain ⟨f,hf,hd⟩ := ih Q hRest
      let g : Fin (r :: rs).length → Finset V := Fin.cases P f
      refine ⟨g,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · refine ⟨hP,hPc,?_⟩
          intro u hu
          exact Finset.mem_union.mpr (Or.inl hu)
        · obtain ⟨h₁,h₂,h₃⟩ := hf i
          refine ⟨h₁,h₂,?_⟩
          intro u hu
          exact Finset.mem_union.mpr (Or.inr (h₃ hu))
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro hn
            exact (hn rfl).elim
          · intro _
            refine Finset.disjoint_left.mpr ?_
            intro u hu hv
            exact Finset.disjoint_left.mp hPQ hu ((hf j).2.2 hv)
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            refine Finset.disjoint_left.mpr ?_
            intro u hu hv
            exact Finset.disjoint_left.mp hPQ hv ((hf i).2.2 hu)
          · intro hn
            exact hd (fun he => hn (congrArg Fin.succ he))

/-- A contiguous middle and two exterior wings of a single maximum-forward
    order, with no multiplicities in any segment. -/
structure Frame (A : V → V → Prop) [DecidableRel A] (h L R : ℕ) where
  left : List V
  middle : List V
  right : List V
  lLength : left.length = L
  mLength : middle.length = h
  rLength : right.length = R
  simple : (left ++ (middle ++ right)).Nodup
  optimal : MaxForward A (left ++ (middle ++ right))

variable (A : V → V → Prop) [DecidableRel A]

/-- The exact prescribed widths can be cut from any finite host of their
    summed order. No choice of the core can affect these preselected cuts. -/
theorem exists_frame (host : Finset V) (h L R : ℕ) (size : host.card = L+h+R) :
    ∃ F : Frame A h L R, (F.left ++ (F.middle ++ F.right)).Perm host.toList := by
  obtain ⟨xs,hxs,hp,hm⟩ := exists_simple_maxForward A host
  have hlen : xs.length = L+h+R := by rw [hp.length_eq, Finset.length_toList, size]
  let l := xs.take L
  let remain := xs.drop L
  let m := remain.take h
  let r := remain.drop h
  have hsplit : l ++ (m ++ r) = xs := by
    change xs.take L ++ (remain.take h ++ remain.drop h) = xs
    rw [List.take_append_drop]
    exact List.take_append_drop L xs
  have cL : l.length = L := by
    change (xs.take L).length = L
    rw [List.length_take, min_eq_left (by omega)]
  have cRem : remain.length = h+R := by
    change (xs.drop L).length = h+R
    rw [List.length_drop]; omega
  have cM : m.length = h := by
    change (remain.take h).length = h
    rw [List.length_take, min_eq_left (by omega)]
  have cR : r.length = R := by
    change (remain.drop h).length = R
    rw [List.length_drop]; omega
  exact ⟨⟨l,m,r,cL,cM,cR,hsplit.symm ▸ hxs,
    hsplit.symm ▸ hm⟩, hsplit.symm ▸ hp⟩

private theorem get_split (ys : List V) (i : Fin ys.length) :
    ys = ys.take i.val ++ ys[i] :: ys.drop (i.val+1) := by
  calc
    ys = ys.take i.val ++ ys.drop i.val := (List.take_append_drop i.val ys).symm
    _ = _ := congrArg (fun tail => ys.take i.val ++ tail)
      (List.drop_eq_getElem_cons i.isLt)

private theorem in_count_le (x : V) (ys : List V) : toCount A x ys ≤ ys.length := by
  exact List.length_filter_le _ _

private theorem out_count_le (x : V) (ys : List V) : fromCount A x ys ≤ ys.length := by
  exact List.length_filter_le _ _

private theorem middle_nodup {h L R : ℕ} (F : Frame A h L R) :
    F.middle.Nodup := F.simple.of_append_right.of_append_left

/-- Left median credit and real exterior feedback for any actual middle
    position. The position may contain a core anchor or be unused. -/
theorem frame_left_credit {h L R : ℕ} (T : Tournament A) (F : Frame A h L R)
    (i : Fin F.middle.length) :
    ∃ c : ℕ, c ≤ i.val ∧
      (L : ℤ) - (c : ℤ) ≤ 2 * ((inPool A F.left.toFinset F.middle[i]).card : ℤ) := by
  let p := F.middle.take i.val
  let q := F.middle.drop (i.val+1)
  let x := F.middle[i]
  have hs : F.middle = p ++ x :: q := get_split F.middle i
  have hlen : p.length = i.val := by
    change (F.middle.take i.val).length = i.val
    rw [List.length_take, min_eq_left i.isLt.le]
  have hfx : (p ++ x :: q).Nodup := hs ▸ middle_nodup A F
  have hpn : x ∉ p := by
    have hx := (List.nodup_middle.mp hfx).notMem
    intro hx'
    exact hx (List.mem_append.mpr (Or.inl hx'))
  have hm : MaxForward A (F.left ++ ((p ++ [x]) ++ (q ++ F.right))) := by
    simpa [hs,List.append_assoc] using F.optimal
  have he := maxForward_last A T x p hpn
    (maxForward_interval A F.left (p ++ [x]) (q ++ F.right) hm)
  have hle := in_count_le A x p
  let c := 2 * toCount A x p - p.length
  have hcast : (c : ℤ) = 2 * (toCount A x p : ℤ) - (p.length : ℤ) := by
    dsimp [c]; omega
  have hlong : MaxForward A ([] ++ (((F.left ++ p) ++ [x]) ++ (q ++ F.right))) := by
    simpa [hs,List.append_assoc] using F.optimal
  have hnod : ((F.left ++ p) ++ x :: (q ++ F.right)).Nodup := by
    simpa [hs,List.append_assoc] using F.simple
  have hxn := (List.nodup_middle.mp hnod).notMem
  have hn : x ∉ F.left ++ p := fun hx => hxn (List.mem_append.mpr (Or.inl hx))
  have hb := left_exterior_finset_feedback A T [] F.left p (q ++ F.right) x hlong hn
    F.simple.of_append_left
  rw [F.lLength, ← hcast] at hb
  exact ⟨c, by omega,hb⟩

/-- Right median credit at any window position, with offset reversed. -/
theorem frame_right_credit {h L R : ℕ} (T : Tournament A) (F : Frame A h L R)
    (i : Fin F.middle.length) :
    ∃ c : ℕ, c ≤ h - 1 - i.val ∧
      (R : ℤ) - (c : ℤ) ≤ 2 * ((outPool A F.right.toFinset F.middle[i]).card : ℤ) := by
  let p := F.middle.take i.val
  let q := F.middle.drop (i.val+1)
  let x := F.middle[i]
  have hs : F.middle = p ++ x :: q := get_split F.middle i
  have hlen : q.length = h - 1 - i.val := by
    change (F.middle.drop (i.val+1)).length = h - 1 - i.val
    rw [List.length_drop]
    have hm := F.mLength
    omega
  have hfx : (p ++ x :: q).Nodup := hs ▸ middle_nodup A F
  have hqn : x ∉ q := hfx.of_append_right.notMem
  have hm : MaxForward A ((F.left ++ p) ++ ((x :: q) ++ F.right)) := by
    simpa [hs,List.append_assoc] using F.optimal
  have he := maxForward_first A T x q hqn
    (maxForward_interval A (F.left ++ p) (x :: q) F.right hm)
  have hle := out_count_le A x q
  let c := 2 * fromCount A x q - q.length
  have hcast : (c : ℤ) = 2 * (fromCount A x q : ℤ) - (q.length : ℤ) := by
    dsimp [c]; omega
  have hlong : MaxForward A ((F.left ++ p) ++ ((x :: (q ++ F.right)) ++ [])) := by
    simpa [hs,List.append_assoc] using F.optimal
  have hnod : ((F.left ++ p) ++ x :: (q ++ F.right)).Nodup := by
    simpa [hs,List.append_assoc] using F.simple
  have hn : x ∉ q ++ F.right := hnod.of_append_right.notMem
  have hb := right_exterior_finset_feedback A T (F.left ++ p) q F.right [] x hlong hn
    F.simple.of_append_right.of_append_right
  rw [F.rLength, ← hcast] at hb
  exact ⟨c, by omega,hb⟩


def support (keys : List K) (d : K → ℕ) : List K :=
  keys.filter (fun k => decide (0 < d k))

def demandTotal (keys : List K) (d : K → ℕ) : ℕ :=
  ((support keys d).map d).sum

def signedWidth (h : ℕ) (keys : List K) (d : K → ℕ) : ℕ :=
  (2 * (demandTotal keys d : ℤ) + wingExcess h (support keys d).length).toNat

private theorem support_mem (keys : List K) (d : K → ℕ) (k : K) :
    k ∈ support keys d ↔ k ∈ keys ∧ 0 < d k := by simp [support]

private theorem length_le_demand (keys : List K) (d : K → ℕ)
    (positive : ∀ k ∈ keys, 0 < d k) :
    keys.length ≤ (keys.map d).sum := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    have hk := positive k (by simp)
    have ht := ih (fun k hk => positive k (by simp [hk]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem signed_width_exact (h : ℕ) (keys : List K) (d : K → ℕ)
    (hKeys : keys.length ≤ h) :
    (signedWidth h keys d : ℤ) =
      2 * (demandTotal keys d : ℤ) + wingExcess h (support keys d).length := by
  have hSupport : (support keys d).length ≤ h :=
    (List.length_filter_le _ _).trans hKeys
  have hd : (support keys d).length ≤ demandTotal keys d :=
    length_le_demand (support keys d) d (fun k hk => ((support_mem keys d k).mp hk).2)
  unfold signedWidth
  apply Int.toNat_of_nonneg
  unfold wingExcess
  split <;> omega

private theorem assign_one_wing (h : ℕ) (W : ℤ) (keys : List K)
    (d offset credit : K → ℕ) (pool : K → Finset V)
    (simple : keys.Nodup) (complete : ∀ k : K, k ∈ keys)
    (offInj : Function.Injective offset)
    (range : ∀ k : K, credit k ≤ offset k ∧ offset k < h)
    (width : W = 2 * (demandTotal keys d : ℤ) + wingExcess h (support keys d).length)
    (feedback : ∀ k : K, W - (credit k : ℤ) ≤ 2 * ((pool k).card : ℤ)) :
    ∃ pick : K → Finset V,
      (∀ k, pick k ⊆ pool k ∧ (pick k).card = d k) ∧
      Pairwise (fun j k => Disjoint (pick j) (pick k)) := by
  classical
  let row (k : K) : RankedJob V := ⟨offset k,⟨d k,0,credit k,pool k⟩⟩
  let ks := support keys d
  let rows := ks.map row
  have nd : (rows.map RankedJob.offset).Nodup := by
    change ((ks.map row).map RankedJob.offset).Nodup
    rw [List.map_map]
    exact (List.Nodup.filter _ simple).map offInj
  have hRange : ∀ r ∈ rows, r.job.credit ≤ r.offset ∧ r.offset < h := by
    intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact range k
  have hZero : ∀ r ∈ rows, r.job.inside = 0 := by
    intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have hp : ∀ r ∈ rows, 0 < r.job.leaves := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact ((support_mem keys d k).mp hk).2
  have hw : W = 2 * (total (rows.map RankedJob.job) : ℤ) + wingExcess h rows.length := by
    have htotal : total (rows.map RankedJob.job) = demandTotal keys d := by
      unfold total demandTotal
      simp only [rows,ks,List.map_map] <;> rfl
    have hlength : rows.length = (support keys d).length := List.length_map row
    rw [htotal,hlength]
    exact width
  have hf : ∀ r ∈ rows, W - (r.job.credit : ℤ) ≤ 2 * (r.job.pool.card : ℤ) := by
    intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact feedback k
  obtain ⟨sorted,perm,U,alloc⟩ := rank_wing_allocation h W rows nd hRange hZero hp hw hf
  obtain ⟨pick,hpick,disj⟩ := indexed_allocation sorted U alloc
  have indexes (k : K) (hk : 0 < d k) : ∃ i : Fin sorted.length, sorted[i] = row k := by
    have hr : row k ∈ rows := List.mem_map.mpr
      ⟨k,(support_mem keys d k).mpr ⟨complete k,hk⟩,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr hr)
    exact ⟨⟨i,hi⟩,eq⟩
  let idx (k : K) (hk : 0 < d k) := Classical.choose (indexes k hk)
  have idx_eq (k : K) (hk : 0 < d k) : sorted[idx k hk] = row k :=
    Classical.choose_spec (indexes k hk)
  let pick' (k : K) := if hk : 0 < d k then pick (idx k hk) else ∅
  refine ⟨pick',?_,?_⟩
  · intro k
    by_cases hk : 0 < d k
    · have hs := hpick (idx k hk)
      rw [idx_eq k hk] at hs
      simpa [pick', dif_pos hk, row, WindowJob.demand] using
        (show pick (idx k hk) ⊆ (row k).job.pool ∧
            (pick (idx k hk)).card = (row k).job.demand from ⟨hs.1,hs.2.1⟩)
    · have hz : d k = 0 := by omega
      simp [pick',hk,hz]
  · intro j k hjk
    by_cases hj : 0 < d j <;> by_cases hk : 0 < d k
    · have hne : idx j hj ≠ idx k hk := by
        intro eq
        have hrow : row j = row k := (idx_eq j hj).symm.trans
          ((congrArg (fun i : Fin sorted.length => sorted[i]) eq).trans (idx_eq k hk))
        exact hjk (offInj (congrArg RankedJob.offset hrow))
      simpa [pick',hj,hk] using disj hne
    all_goals simp [pick',hj,hk]

/-- A grouped orientation-preserving copy in the original host: the heart
    is an actual embedding, and each bundle is a disjoint set of seats
    of the required cardinality. -/
structure AttachmentWitness (A : V → V → Prop) (B : K → K → Prop)
    (host : Finset V) (dIn dOut : K → ℕ) where
  core : K ↪ V
  ins : K → Finset V
  outs : K → Finset V
  core_mem : ∀ k, core k ∈ host
  core_arc : ∀ j k, B j k → A (core j) (core k)
  in_card : ∀ k, (ins k).card = dIn k
  out_card : ∀ k, (outs k).card = dOut k
  in_correct : ∀ k x, x ∈ ins k → x ∈ host ∧ A x (core k)
  out_correct : ∀ k x, x ∈ outs k → x ∈ host ∧ A (core k) x
  in_disj : Pairwise (fun j k => Disjoint (ins j) (ins k))
  out_disj : Pairwise (fun j k => Disjoint (outs j) (outs k))
  cross_disj : ∀ j k, Disjoint (ins j) (outs k)
  in_avoids_core : ∀ j k, core j ∉ ins k
  out_avoids_core : ∀ j k, core j ∉ outs k

private theorem disj_of_lists {l r : List V} (hd : l.Disjoint r) :
    Disjoint l.toFinset r.toFinset := by
  refine Finset.disjoint_left.mpr ?_
  intro x hl hr
  exact hd (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hr)

/-- The unbounded signed-wing theorem on an exact host: its only
    non-definitional combinatorial premise is that the given heart admits
    an arc-preserving injection into each h-vertex induced tournament
    of the host. The result does not require chosen anchor positions. -/
theorem exact_host_attachments (T : Tournament A) (B : K → K → Prop)
    (host : Finset V) (h : ℕ) (keys : List K)
    (keyUnique : keys.Nodup) (keyComplete : ∀ k : K, k ∈ keys) (keyBound : keys.length ≤ h)
    (dIn dOut : K → ℕ)
    (size : host.card = signedWidth h keys dIn + h + signedWidth h keys dOut)
    (heart : ∀ C : Finset V, C ⊆ host → C.card = h →
      ∃ e : K ↪ ↥C, ∀ j k, B j k → A (e j).val (e k).val) :
    Nonempty (AttachmentWitness A B host dIn dOut) := by
  classical
  let L := signedWidth h keys dIn
  let R := signedWidth h keys dOut
  obtain ⟨F,perm⟩ := exists_frame A host h L R size
  have lMem : F.left.toFinset ⊆ host := by
    intro x hx
    exact Finset.mem_toList.mp (perm.mem_iff.mp
      (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hx))))
  have mMem : F.middle.toFinset ⊆ host := by
    intro x hx
    exact Finset.mem_toList.mp (perm.mem_iff.mp
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hx))))))
  have rMem : F.right.toFinset ⊆ host := by
    intro x hx
    exact Finset.mem_toList.mp (perm.mem_iff.mp
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hx))))))
  have cm : F.middle.toFinset.card = h :=
    (List.toFinset_card_of_nodup (middle_nodup A F)).trans F.mLength
  obtain ⟨e,he⟩ := heart F.middle.toFinset mMem cm
  let f : K ↪ V := ⟨fun k => (e k).val, by intro j k hk; exact e.injective (Subtype.ext hk)⟩
  have pos_exists (k : K) : ∃ i : Fin F.middle.length, F.middle[i] = f k := by
    have hm : f k ∈ F.middle := List.mem_toFinset.mp (e k).property
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    exact ⟨⟨i,hi⟩,eq⟩
  let pos (k : K) := Classical.choose (pos_exists k)
  have pos_eq (k : K) : F.middle[pos k] = f k := Classical.choose_spec (pos_exists k)
  have pInj : Function.Injective pos := by
    intro j k hp
    apply f.injective
    exact (pos_eq j).symm.trans
      ((congrArg (fun i : Fin F.middle.length => F.middle[i]) hp).trans (pos_eq k))
  have posLt (k : K) : (pos k).val < h := by
    have hi := (pos k).isLt
    have hm := F.mLength
    omega
  let oL (k : K) := (pos k).val
  let oR (k : K) := h - 1 - (pos k).val
  have li : Function.Injective oL := fun _ _ he => pInj (Fin.ext he)
  have ri : Function.Injective oR := by
    intro j k he
    apply pInj
    apply Fin.ext
    have hj := posLt j
    have hk := posLt k
    dsimp [oR] at he
    omega
  let ls (k : K) := inPool A F.left.toFinset (f k)
  let rs (k : K) := outPool A F.right.toFinset (f k)
  have lCredit (k : K) : ∃ c : ℕ, c ≤ oL k ∧
      (L : ℤ) - (c : ℤ) ≤ 2 * ((ls k).card : ℤ) := by
    simpa [oL,ls,pos_eq k] using frame_left_credit A T F (pos k)
  have rCredit (k : K) : ∃ c : ℕ, c ≤ oR k ∧
      (R : ℤ) - (c : ℤ) ≤ 2 * ((rs k).card : ℤ) := by
    simpa [oR,rs,pos_eq k] using frame_right_credit A T F (pos k)
  let lc (k : K) := Classical.choose (lCredit k)
  let rc (k : K) := Classical.choose (rCredit k)
  have lh (k : K) : lc k ≤ oL k ∧
      (L : ℤ) - (lc k : ℤ) ≤ 2 * ((ls k).card : ℤ) := Classical.choose_spec (lCredit k)
  have rh (k : K) : rc k ≤ oR k ∧
      (R : ℤ) - (rc k : ℤ) ≤ 2 * ((rs k).card : ℤ) := Classical.choose_spec (rCredit k)
  obtain ⟨I,hI,dI⟩ := assign_one_wing h (L : ℤ) keys dIn oL lc ls keyUnique keyComplete li
    (fun k => ⟨(lh k).1,posLt k⟩) (signed_width_exact h keys dIn keyBound) (fun k => (lh k).2)
  have ro_lt (k : K) : oR k < h := by
    have hx := posLt k
    dsimp [oR]; omega
  obtain ⟨O,hO,dO⟩ := assign_one_wing h (R : ℤ) keys dOut oR rc rs keyUnique keyComplete ri
    (fun k => ⟨(rh k).1,ro_lt k⟩) (signed_width_exact h keys dOut keyBound) (fun k => (rh k).2)
  have lsep : F.left.Disjoint (F.middle ++ F.right) := F.simple.disjoint
  have rsep : F.middle.Disjoint F.right := F.simple.of_append_right.disjoint
  have dLR : Disjoint F.left.toFinset F.right.toFinset := by
    apply disj_of_lists
    intro x hl hr
    exact lsep hl (List.mem_append.mpr (Or.inr hr))
  have dLM : Disjoint F.left.toFinset F.middle.toFinset := by
    apply disj_of_lists
    intro x hl hm
    exact lsep hl (List.mem_append.mpr (Or.inl hm))
  have dMR : Disjoint F.middle.toFinset F.right.toFinset := disj_of_lists rsep
  have Ipool (k : K) {x : V} (hx : x ∈ I k) : x ∈ F.left.toFinset ∧ A x (f k) :=
    Finset.mem_filter.mp ((hI k).1 hx)
  have Opool (k : K) {x : V} (hx : x ∈ O k) : x ∈ F.right.toFinset ∧ A (f k) x :=
    Finset.mem_filter.mp ((hO k).1 hx)
  refine ⟨⟨f,I,O,(fun k => mMem (e k).property),he,(fun k => (hI k).2),
    (fun k => (hO k).2),?_,?_,dI,dO,?_,?_,?_⟩⟩
  · intro k x hx
    exact ⟨lMem (Ipool k hx).1,(Ipool k hx).2⟩
  · intro k x hx
    exact ⟨rMem (Opool k hx).1,(Opool k hx).2⟩
  · intro j k
    exact Finset.disjoint_left.mpr (fun _ hx hy =>
      Finset.disjoint_left.mp dLR (Ipool j hx).1 (Opool k hy).1)
  · intro j k hx
    exact Finset.disjoint_left.mp dLM (Ipool k hx).1 (e j).property
  · intro j k hx
    exact Finset.disjoint_left.mp dMR (e j).property (Opool k hx).1

/-- Restrict a larger host to the exact size needed by the construction. -/
theorem host_attachments (T : Tournament A) (B : K → K → Prop)
    (host : Finset V) (h : ℕ) (keys : List K)
    (keyUnique : keys.Nodup) (keyComplete : ∀ k : K, k ∈ keys) (keyBound : keys.length ≤ h)
    (dIn dOut : K → ℕ)
    (size : signedWidth h keys dIn + h + signedWidth h keys dOut ≤ host.card)
    (heart : ∀ C : Finset V, C ⊆ host → C.card = h →
      ∃ e : K ↪ ↥C, ∀ j k, B j k → A (e j).val (e k).val) :
    Nonempty (AttachmentWitness A B host dIn dOut) := by
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq size
  obtain ⟨W⟩ := exact_host_attachments A T B S h keys keyUnique keyComplete keyBound
    dIn dOut cS (fun C hC hc => heart C (hC.trans hS) hc)
  exact ⟨⟨W.core,W.ins,W.outs,(fun k => hS (W.core_mem k)),W.core_arc,
    W.in_card,W.out_card,(fun k x hx => ⟨hS (W.in_correct k x hx).1,(W.in_correct k x hx).2⟩),
    (fun k x hx => ⟨hS (W.out_correct k x hx).1,(W.out_correct k x hx).2⟩),
    W.in_disj,W.out_disj,W.cross_disj,W.in_avoids_core,W.out_avoids_core⟩⟩


/-- Literal heart vertices and individually indexed leaf vertices. -/
inductive WingVertex (dIn dOut : K → ℕ) where
  | heart (k : K)
  | incoming (k : K) (i : Fin (dIn k))
  | outgoing (k : K) (i : Fin (dOut k))

/-- The only demanded arcs are the heart arcs and the two pendant signs. -/
inductive WingArc (B : K → K → Prop) (dIn dOut : K → ℕ) :
    WingVertex dIn dOut → WingVertex dIn dOut → Prop where
  | heart {j k} : B j k → WingArc B dIn dOut (.heart j) (.heart k)
  | incoming (k) (i : Fin (dIn k)) :
      WingArc B dIn dOut (.incoming k i) (.heart k)
  | outgoing (k) (i : Fin (dOut k)) :
      WingArc B dIn dOut (.heart k) (.outgoing k i)

/-- Turn grouped finite assignments into one genuine injective, arc-preserving
    map on all individually indexed vertices. -/
theorem AttachmentWitness.toEmbedding {A : V → V → Prop} {B : K → K → Prop}
    {host : Finset V} {dIn dOut : K → ℕ}
    (W : AttachmentWitness A B host dIn dOut) :
    ∃ F : WingVertex dIn dOut ↪ ↥host,
      ∀ u v, WingArc B dIn dOut u v → A (F u).val (F v).val := by
  classical
  let ie (k : K) := (Finset.equivFinOfCardEq (W.in_card k)).symm
  let oe (k : K) := (Finset.equivFinOfCardEq (W.out_card k)).symm
  let g : WingVertex dIn dOut → ↥host
    | .heart k => ⟨W.core k,W.core_mem k⟩
    | .incoming k i => ⟨(ie k i).val,(W.in_correct k _ (ie k i).property).1⟩
    | .outgoing k i => ⟨(oe k i).val,(W.out_correct k _ (oe k i).property).1⟩
  have ginj : Function.Injective g := by
    intro u v eq
    have hv := congrArg Subtype.val eq
    cases u with
    | heart j =>
      cases v with
      | heart k =>
        change W.core j = W.core k at hv
        exact congrArg WingVertex.heart (W.core.injective hv)
      | incoming k i =>
        change W.core j = (ie k i).val at hv
        exact (W.in_avoids_core j k (hv.symm ▸ (ie k i).property)).elim
      | outgoing k i =>
        change W.core j = (oe k i).val at hv
        exact (W.out_avoids_core j k (hv.symm ▸ (oe k i).property)).elim
    | incoming j i =>
      cases v with
      | heart k =>
        change (ie j i).val = W.core k at hv
        exact (W.in_avoids_core k j (hv ▸ (ie j i).property)).elim
      | incoming k l =>
        change (ie j i).val = (ie k l).val at hv
        by_cases h : j = k
        · subst k
          exact congrArg (WingVertex.incoming j) ((ie j).injective (Subtype.ext hv))
        · exact (Finset.disjoint_left.mp (W.in_disj h)
            (ie j i).property (hv.symm ▸ (ie k l).property)).elim
      | outgoing k l =>
        change (ie j i).val = (oe k l).val at hv
        exact (Finset.disjoint_left.mp (W.cross_disj j k)
          (ie j i).property (hv.symm ▸ (oe k l).property)).elim
    | outgoing j i =>
      cases v with
      | heart k =>
        change (oe j i).val = W.core k at hv
        exact (W.out_avoids_core k j (hv ▸ (oe j i).property)).elim
      | incoming k l =>
        change (oe j i).val = (ie k l).val at hv
        exact (Finset.disjoint_left.mp (W.cross_disj k j)
          (ie k l).property (hv ▸ (oe j i).property)).elim
      | outgoing k l =>
        change (oe j i).val = (oe k l).val at hv
        by_cases h : j = k
        · subst k
          exact congrArg (WingVertex.outgoing j) ((oe j).injective (Subtype.ext hv))
        · exact (Finset.disjoint_left.mp (W.out_disj h)
            (oe j i).property (hv.symm ▸ (oe k l).property)).elim
  refine ⟨⟨g,ginj⟩,?_⟩
  intro u v h
  cases h with
  | heart h => exact W.core_arc _ _ h
  | incoming k i => exact (W.in_correct k _ (ie k i).property).2
  | outgoing k i => exact (W.out_correct k _ (oe k i).property).2

/-- Fully assembled unbounded host embedding, conditional only on the
    specified heart embedding in every h-seat induced host tournament. -/
theorem rank_signed_wing_embedding (T : Tournament A) (B : K → K → Prop)
    (host : Finset V) (h : ℕ) (keys : List K)
    (keyUnique : keys.Nodup) (keyComplete : ∀ k : K, k ∈ keys) (keyBound : keys.length ≤ h)
    (dIn dOut : K → ℕ)
    (size : signedWidth h keys dIn + h + signedWidth h keys dOut ≤ host.card)
    (heart : ∀ C : Finset V, C ⊆ host → C.card = h →
      ∃ e : K ↪ ↥C, ∀ j k, B j k → A (e j).val (e k).val) :
    ∃ F : WingVertex dIn dOut ↪ ↥host,
      ∀ u v, WingArc B dIn dOut u v → A (F u).val (F v).val := by
  obtain ⟨W⟩ := host_attachments A T B host h keys keyUnique keyComplete keyBound
    dIn dOut size heart
  exact W.toEmbedding

#print axioms Sumner.SignedWing.exists_frame
#print axioms Sumner.SignedWing.frame_left_credit
#print axioms Sumner.SignedWing.frame_right_credit
#print axioms Sumner.SignedWing.signed_width_exact
#print axioms Sumner.SignedWing.exact_host_attachments
#print axioms Sumner.SignedWing.host_attachments
#print axioms Sumner.SignedWing.AttachmentWitness.toEmbedding
#print axioms Sumner.SignedWing.rank_signed_wing_embedding

end Sumner.SignedWing
