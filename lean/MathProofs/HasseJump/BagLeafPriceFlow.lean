import MathProofs.HasseJump.BagLeafPrice
import MathProofs.HasseJump.BagGuideNetwork
import MathProofs.HasseJump.BagGuideFlow

/-! # An exact whole-graph minimum cut for each mask

Every surviving name, even a terminal, has a unit split arc.
Only graph arcs and connections to the source and sink have
multiplicity n+1. The number of augmentations gives the price,
and the last shore gives a minimum set of additional deletions.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price
open Finset Guide Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {D S C X : Area n}
  {T : Finset (Guide.Port n)}

def high (G : Fin n → Fin n → Bool) (D S C : Area n) :
    List (Guide.Port n × Guide.Port n) :=
  let V := (univ \ C).sort (· ≤ ·)
  (((D \ S) \ C).sort (· ≤ ·)).map (fun x => (source, pin x)) ++
    ((((univ \ D) \ C).sort (· ≤ ·)).map (fun x => (pout x, sink)) ++
    ((V ×ˢ V).filter (fun e => G e.1 e.2)).map (fun e => (pout e.1, pin e.2)))

def net (G : Fin n → Fin n → Bool) (D S C : Area n) :=
  repeatArcs (high G D S C) (n+1) ++ unitArcs (univ \ C)

theorem high_zero : Flow.cap T (high G D S C) = 0 ↔
    (∀ x ∈ (D \ S) \ C, source ∈ T → pin x ∈ T) ∧
    (∀ x ∈ (univ \ D) \ C, pout x ∈ T → sink ∈ T) ∧
    (∀ x y, x ∈ univ \ C → y ∈ univ \ C → G x y = true → pout x ∈ T → pin y ∈ T) := by
  have zero (es : List (Guide.Port n × Guide.Port n)) :
      Flow.cap T es = 0 ↔ ∀ e ∈ es, e.1 ∈ T → e.2 ∈ T := by
    induction es with
    | nil => simp [Flow.cap]
    | cons e es ih =>
      obtain ⟨x,y⟩ := e
      rw [Flow.cap,Nat.add_eq_zero_iff,ih,List.forall_mem_cons]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx,hy]
  simp only [zero,high,List.forall_mem_append,List.forall_mem_map,mem_sort,
    List.forall_mem_filter]
  simp only [Prod.forall,List.mem_product,mem_sort,and_imp]

def deleted (C : Area n) (T : Finset (Guide.Port n)) :=
  inputs univ C T \ outputs univ C T

theorem capacity (h : Flow.cap T (high G D S C) = 0) :
    Flow.cap T (net G D S C) = (deleted C T).card := by
  rw [net,Flow.cap_append,cap_repeatArcs,h,mul_zero,zero_add,cap_unitArcs]
  apply congrArg Finset.card
  ext x
  simp only [deleted,inputs,outputs,mem_sdiff,mem_filter]
  tauto

theorem decode (hs : source ∈ T) (hd : sink ∉ T) (low : Flow.cap T (net G D S C) ≤ n) :
    Blocks G D S (C ∪ deleted C T) ∧ Disjoint C (deleted C T) ∧
      (deleted C T).card = Flow.cap T (net G D S C) := by
  have h : Flow.cap T (high G D S C) = 0 := by
    rw [net,Flow.cap_append,cap_repeatArcs] at low
    by_contra bad
    have ge := Nat.mul_le_mul_left (n+1) (Nat.one_le_iff_ne_zero.mpr bad)
    rw [mul_one] at ge
    omega
  obtain ⟨feed,drain,edge⟩ := high_zero.mp h
  have out (x : Fin n) (mx : x ∈ outputs univ C T) : x ∉ deleted C T :=
    fun m => (mem_sdiff.mp m).2 mx
  refine ⟨Side.blocks (L := outputs univ C T) ⟨?_,?_,?_⟩,
    disjoint_left.mpr (fun _ mc m =>
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp m).1).1).2 mc),(capacity h).symm⟩
  · intro x mx
    obtain ⟨a,b⟩ := mem_sdiff.mp mx
    have off : x ∉ C := fun k => b (mem_union_left _ k)
    by_contra miss
    exact b (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,off⟩,feed x (mem_sdiff.mpr ⟨a,off⟩) hs⟩,miss⟩))
  · intro x mx
    obtain ⟨a,b⟩ := mem_filter.mp mx
    have off := (mem_sdiff.mp a).2
    refine mem_sdiff.mpr ⟨?_,fun m => (mem_union.mp m).elim off (out x mx)⟩
    by_contra miss
    exact hd (drain x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,miss⟩,off⟩) b)
  intro x mx y my e
  by_cases hit : y ∈ C
  · exact mem_union_left _ hit
  have free : y ∈ univ \ C := mem_sdiff.mpr ⟨mem_univ _,hit⟩
  obtain ⟨a,b⟩ := mem_filter.mp mx
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨free,edge x y a free e b⟩,my⟩)

theorem encode (h : Blocks G D S (C ∪ X)) :
    ∃ T : Finset (Guide.Port n), source ∈ T ∧ sink ∉ T ∧
      Flow.cap T (net G D S C) = (X \ C).card := by
  obtain ⟨L,s⟩ := h.side
  let I := L ∪ (X \ C)
  let T : Finset (Guide.Port n) := insert source (I.image pin ∪ L.image pout)
  have ip (x : Fin n) : pin x ∈ T ↔ x ∈ I := by simp [T,source,pin,pout]
  have op (x : Fin n) : pout x ∈ T ↔ x ∈ L := by simp [T,source,pin,pout]
  have off (x : Fin n) (m : x ∈ L) : x ∉ C ∪ X := (mem_sdiff.mp (s.region m)).2
  have add (x : Fin n) (free : x ∉ C) (hx : x ∈ L ∨ x ∈ C ∪ X) : x ∈ I :=
    mem_union.mpr (hx.imp_right fun m => mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left free,free⟩)
  refine ⟨T,mem_insert_self _ _,by simp [T,source,sink,pin,pout],?_⟩
  have z : Flow.cap T (high G D S C) = 0 := by
    refine high_zero.mpr ⟨?_,?_,?_⟩
    · intro x mx _
      obtain ⟨a,b⟩ := mem_sdiff.mp mx
      apply (ip x).mpr
      apply add x b
      by_cases hit : x ∈ C ∪ X
      · exact Or.inr hit
      exact Or.inl (s.start (mem_sdiff.mpr ⟨a,hit⟩))
    · intro x mx p
      exact ((mem_sdiff.mp (mem_sdiff.mp mx).1).2
        (mem_sdiff.mp (s.region ((op x).mp p))).1).elim
    intro x y _ my e p
    apply (ip y).mpr
    apply add y (mem_sdiff.mp my).2
    by_cases hit : y ∈ L
    · exact Or.inl hit
    exact Or.inr (s.closed x ((op x).mp p) y hit e)
  rw [capacity z]
  apply congrArg Finset.card
  ext x
  have miss : x ∈ L → x ∉ X := fun m k => off x m (mem_union_right _ k)
  simp only [deleted,inputs,outputs,mem_sdiff,mem_filter,mem_univ,ip,op,I,mem_union]
  tauto

/-- The search counter includes the last, unsuccessful augmentation. -/
def run (G : Fin n → Fin n → Bool) (D S C : Area n) :=
  Flow.run source sink (n+1) (net G D S C)

def price (G : Fin n → Fin n → Bool) (D S C : Area n) :=
  (run G D S C).2.1 - 1

def witness (G : Fin n → Fin n → Bool) (D S C : Area n) :=
  deleted C ((run G D S C).1.getD ∅)

theorem optimum (G : Fin n → Fin n → Bool) (D S C : Area n) :
    Blocks G D S (C ∪ witness G D S C) ∧ Disjoint C (witness G D S C) ∧
    (witness G D S C).card = price G D S C ∧
    ∀ X, Blocks G D S (C ∪ X) → price G D S C ≤ X.card := by
  have all : Blocks G D S (C ∪ univ) := by simp [Blocks]
  obtain ⟨U,u,v,eq⟩ := encode all
  have cap : Flow.cap U (net G D S C) ≤ n := by
    rw [eq]
    simpa using card_le_univ ((univ : Area n) \ C)
  obtain ⟨res,_,_⟩ := Flow.run_spec source sink (n+1) (net G D S C)
  unfold witness price run
  cases e : (Flow.run source sink (n+1) (net G D S C)).1 with
  | none =>
    rw [e] at res
    obtain ⟨_,low⟩ := res
    exact (Nat.not_succ_le_self n ((low U u v).trans cap)).elim
  | some T =>
    rw [e] at res
    obtain ⟨a,b,c,low⟩ := res
    obtain ⟨ok,off,size⟩ := decode a b ((low U u v).trans cap)
    rw [c,Nat.add_sub_cancel]
    refine ⟨ok,off,size,?_⟩
    intro X h
    obtain ⟨V,i,j,k⟩ := encode h
    exact (low V i j).trans (k.le.trans (card_le_card sdiff_subset))

theorem price_le (h : Blocks G D S (C ∪ X)) : price G D S C ≤ X.card :=
  (optimum G D S C).2.2.2 X h

theorem price_anti {B : Area n} (sub : B ⊆ C) : price G D S C ≤ price G D S B := by
  obtain ⟨ok,_,size,_⟩ := optimum G D S B
  exact (price_le (ok.more (union_subset_union sub (Subset.refl _)))).trans size.le

theorem price_adhesion (cut : Guards G D S) (C : Area n) :
    price G D S C ≤ (S \ C).card := by
  apply price_le
  apply (adhesion_blocks cut).more
  intro x m
  by_cases c : x ∈ C
  · exact mem_union_left _ c
  exact mem_union_right _ (mem_sdiff.mpr ⟨m,c⟩)

theorem price_flip (sym : ∀ x y, G x y = G y x) (sub : S ⊆ D) (C : Area n) :
    price G ((univ \ D) ∪ S) S C = price G D S C := by
  apply Nat.le_antisymm
  · obtain ⟨ok,_,size,_⟩ := optimum G D S C
    exact (price_le (ok.flip sym)).trans size.le
  obtain ⟨ok,_,size,_⟩ := optimum G ((univ \ D) ∪ S) S C
  have back := ok.flip sym
  have eq : (univ \ ((univ \ D) ∪ S)) ∪ S = D := by
    ext x
    have : x ∈ S → x ∈ D := fun m => sub m
    simp only [mem_union,mem_sdiff,mem_univ]
    tauto
  rw [eq] at back
  exact (price_le back).trans size.le

theorem price_charge {W : Area n} (linked : OpenLinked G W) (sub : S ⊆ D) :
    min (Slack.amount W D S) (W \ D).card ≤ price G D S (W ∩ S) := by
  obtain ⟨ok,_,size,_⟩ := optimum G D S (W ∩ S)
  exact (ok.charge linked sub).trans size.le

theorem net_length (G : Fin n → Fin n → Bool) (D S C : Area n) :
    (net G D S C).length ≤ (2*n+n*n)*(n+1)+n := by
  have size (A : Area n) : A.card ≤ n := by simpa using card_le_univ A
  have repeated (es : List (Guide.Port n × Guide.Port n)) (k : ℕ) :
      (repeatArcs es k).length = es.length*k := by
    induction k with
    | zero => simp [repeatArcs]
    | succ k ih => rw [repeatArcs,List.length_append,ih,Nat.mul_succ,add_comm]
  rw [net,List.length_append,repeated,unitArcs,List.length_map,length_sort]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (size _)
  simp only [high,List.length_append,List.length_map,length_sort]
  rw [two_mul,add_assoc n n]
  refine Nat.add_le_add (size _) (Nat.add_le_add (size _) ?_)
  apply (List.length_filter_le _ _).trans
  rw [List.length_product,length_sort]
  exact Nat.mul_le_mul (size _) (size _)

/-- Count residual arc inspections and discovery unwinds. -/
theorem run_cost (G : Fin n → Fin n → Bool) (D S C : Area n) :
    (run G D S C).2.2 ≤ (n+1)*((2*n+1)*((2*n+n*n)*(n+1)+n+1)) := by
  have h := Flow.run_cost source sink (n+1) (net G D S C)
  rw [card_port,show 2*n+2-1 = 2*n+1 by omega] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (net_length G D S C) _)))

end HasseJump.Frontier.Detour.Leaf.Port.Price
