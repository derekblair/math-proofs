import MathProofs.HasseJump.ExpressionCoreWindowTime
import MathProofs.HasseJump.ExpressionForestPeel

/-! # Searching over an unknown initial part of the leaf order

Try every prefix of the greedy deletion list. On this prefix a support
may be a singleton or an initial segment. On the other names allow
arbitrary membership when the full power set fits. Neither the length
of the prefix nor the minimum palette is supplied to the algorithm.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Finset
open Cuts.Numeric (Masks code code_length inside)
open Profiles (width target)
open Exterior (Guided Listed Fast Tapes)

def ListedTail {n : ℕ} (u : List ℕ) (S : Finset (Fin n)) : Prop :=
  S.card ≤ 1 ∨ ∃ i : ℕ, ∀ x : Fin n, x.val ∈ u → (x ∈ S ↔ x.val ∈ u.take i)

def Promise (d : Bool) (p : Poset) :=
  ∃ u : List ℕ, u <+: Woods.order p ∧ (Woods.live p u).length ≤ 36 * (width d p)^2 + 4 ∧
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      Guided (ListedTail u) t

theorem live_length {p : Poset} {u : List ℕ} (pref : u <+: Woods.order p) :
    (Woods.live p u).length = p.code.N - u.length := by
  have nd : (Woods.live p u).Nodup := List.nodup_range.filter _
  have distinct : u.Nodup := (Woods.order_nodup p).sublist pref.sublist
  have sub : u.toFinset ⊆ range p.code.N := by
    intro i hi
    exact mem_range.mpr (Woods.order_range p i (pref.subset (List.mem_toFinset.mp hi)))
  have eq : (Woods.live p u).toFinset = range p.code.N \ u.toFinset := by
    ext i
    rw [List.mem_toFinset,Woods.mem_live,mem_sdiff,mem_range,List.mem_toFinset]
  rw [← List.toFinset_card_of_nodup nd,eq,card_sdiff_of_subset sub,card_range,
    List.toFinset_card_of_nodup distinct]

def cap (d : Bool) (p : Poset) : ℕ := (2 ^ Cores.square d p)^36 * 2^4

theorem cap_bound (d : Bool) (p : Poset) :
    2^(36 * (width d p)^2 + 4) ≤ cap d p := by
  have le := (Probe.Table.improved_bounds d p).1
  rw [cap,← pow_mul,← pow_add,mul_comm (Cores.square d p) 36,pow_two]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul le le)) _)

def tailRows (p : Poset) (b : ℕ) (u : List ℕ) : Masks :=
  (List.range (u.length+1) ×ˢ Cores.prefixes b (Woods.live p u)).map fun z =>
    Probe.Numeric.merge p.code.N (u.take z.1) z.2

def directory (p : Poset) (b : ℕ) : Masks :=
  ([] :: (List.range p.code.N).map fun i => [i]) ++
    (List.range ((Woods.order p).length+1)).flatMap fun j =>
      tailRows p b ((Woods.order p).take j)

private theorem merge_support {n : ℕ} (u w : List ℕ) (S : Finset (Fin n))
    (eq : ∀ x : Fin n, (x.val ∈ u ∨ x.val ∈ w) ↔ x ∈ S) :
    Probe.Numeric.merge n u w = code S := by
  rw [Probe.Numeric.merge,← List.map_coe_finRange_eq_range,Frontier.listing,List.filter_map]
  conv_rhs => rw [code,Frontier.Exact.row,Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,decide_eq_true_eq,List.mem_toFinset,List.mem_append,eq]

private theorem tail_mem {p : Poset} {b i : ℕ} {u : List ℕ} {S : Finset (Fin p.code.N)}
    (fee : 2^(Woods.live p u).length ≤ b)
    (trace : ∀ x : Fin p.code.N, x.val ∈ u → (x ∈ S ↔ x.val ∈ u.take i)) :
    Listed (tailRows p b u) S := by
  let free := Woods.live p u
  have framed : Cores.Framed b free (free.toFinset ∩ (code S).toFinset) := by
    refine ⟨0,Nat.zero_le _,free.length,le_rfl,fee,by simp,?_⟩
    rw [zero_add,List.take_length]
    exact inter_subset_left
  obtain ⟨w,hw,eq⟩ := Cores.framed_mem framed
  have take := List.prefix_iff_eq_take.mp (List.take_prefix i u)
  refine List.mem_map.mpr ⟨((u.take i).length,w),List.mem_product.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le (List.length_take_le' i u)),hw⟩,?_⟩
  change Probe.Numeric.merge p.code.N (u.take (u.take i).length) w = code S
  rw [← take]
  apply merge_support
  intro x
  rw [← List.mem_toFinset (l := w),eq,mem_inter,List.mem_toFinset,List.mem_toFinset,
    inside,Woods.mem_live]
  by_cases h : x.val ∈ u
  · simp [h,trace x h]
  · have no : x.val ∉ u.take i := fun a => h (List.mem_of_mem_take a)
    simp [no,h,x.isLt]

theorem listed {p : Poset} {b : ℕ} {u : List ℕ} {S : Finset (Fin p.code.N)}
    (pref : u <+: Woods.order p) (fee : 2^(Woods.live p u).length ≤ b)
    (h : ListedTail u S) : Listed (directory p b) S := by
  rw [Listed,directory]
  rcases h with small | ⟨i,trace⟩
  · apply List.mem_append_left
    rcases eq_empty_or_nonempty S with empty | ne
    · have eq : code S = [] := List.length_eq_zero_iff.mp (by rw [code_length,empty,card_empty])
      rw [eq]
      exact List.mem_cons_self
    obtain ⟨x,rfl⟩ := card_eq_one.mp (small.antisymm (card_pos.mpr ne))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨x.val,List.mem_range.mpr x.isLt,(Probe.Numeric.singleton_code x).symm⟩)
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨u.length,List.mem_range.mpr
    (Nat.lt_succ_of_le pref.length_le),?_⟩
  rw [← List.prefix_iff_eq_take.mp pref]
  exact tail_mem fee trace

section
variable {M : CostModel} {X : Type} [Code X] {P : X → Poset} {B : X → ℕ} {U : X → List ℕ}

theorem pts_tailRows (p : PTS M P) (b : PTS M B) (u : PTS M U) :
    PTS M fun x => tailRows (P x) (B x) (U x) := by
  have ends := PTS.range' ((PTS.length' u).add (PTS.const 1))
  have free := Cores.pts_prefixes b (Woods.pts_live p u)
  have names := PTS.range' ((p.comp pts_posetCode).comp pts_N)
  exact PTS.map₂ (F := fun x (z : ℕ × List ℕ) =>
    Probe.Numeric.merge (P x).code.N ((U x).take z.1) z.2) (PTS.product' ends free)
    (Frontier.pts_listing (pts_up names)
      (PTS.append' (Frontier.pts_prefix (pts_up u) PTS.snd.fst') PTS.snd.snd'))

theorem pts_directory : PTS M fun q : Poset × ℕ => directory q.1 q.2 := by
  have order : PTS M fun q : Poset × ℕ => Woods.order q.1 := PTS.fst.comp Woods.pts_order
  have names : PTS M fun q : Poset × ℕ => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  have small := PTS.map₂ (F := fun _ (i : ℕ) => [i]) names (PTS.cons' PTS.snd (PTS.const []))
  exact PTS.append' (PTS.cons' (PTS.const []) small)
    (PTS.flatMap₂ (F := fun (q : Poset × ℕ) j => tailRows q.1 q.2 ((Woods.order q.1).take j))
      (PTS.range' ((PTS.length' order).add (PTS.const 1)))
      (pts_tailRows PTS.fst.fst' PTS.fst.snd' (Frontier.pts_prefix (pts_up order) PTS.snd)))

end

theorem directory_time (M : CostModel) (d : Bool) :
    Fast M d (fun _ => True) (fun p => directory p (cap d p)) := by
  have boost : PTS M fun a : ℕ => a^36 * 2^4 :=
    (PTS.ident.pow 36).mul (PTS.const (2^4))
  exact ((Exterior.fast_input M d (fun _ => True)).pair
    ((Cores.square_time d M).post boost)).post pts_directory

theorem tapes (M : CostModel) (d : Bool) {A : Poset → Prop} (h : ∀ p, A p → Promise d p) :
    Tapes M d A id := by
  refine Exterior.Guides.tapes ⟨_,Cores.restrict_fast (directory_time M d)
    (fun _ _ => trivial),fun p hp => ?_⟩
  obtain ⟨u,pref,small,t,pres,g⟩ := h p hp
  have fee := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (cap_bound d p)
  exact ⟨t,g.mono (fun _ a => listed pref fee a),pres⟩

end HasseJump.Clique.Search.Pendant
