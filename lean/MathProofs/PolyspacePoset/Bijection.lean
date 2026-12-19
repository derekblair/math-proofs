import MathProofs.PolyspacePoset.Cut

/-! A lossless midpoint encoding of a row. The suffix still contains its
extras, whose multiplicity was proved independently in Insertion. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {Q A L T : Finset α} {k d i r : ℕ} {p s : List α}

/-- Indices, prefix, extra set, and decorated suffix for one summand. -/
structure Packet (Q A : Finset α) (d k : ℕ) (L : Finset α) (i r : ℕ)
    (p : List α) (T : Finset α) (s : List α) : Prop where
  ideal : Ideal Q L d
  left : Row L (early (Q \ L) A) i p
  unused : T ⊆ early (Q \ L) A \ p.toFinset
  right : TailRow (Q \ L) (A \ early (Q \ L) A) r T s
  total : i + r + T.card = k

theorem Packet.join (h : Packet Q A d k L i r p T s) (f : Family Q A) :
    Row Q A k (p ++ s) := by
  let R := Q \ L
  let E := early R A
  have sub : R ⊆ Q := sdiff_subset
  have ts : T ⊆ E := fun _ hx => (mem_sdiff.mp (h.unused hx)).1
  have hp (x) (hx : x ∈ p) : x ∈ Q ∨ x ∈ A :=
    (h.left.allowed x hx).imp (fun u => h.ideal.sub u) (fun u => early_sub R A u)
  have hs (y) (hy : y ∈ s) : y ∈ R ∨ y ∈ A :=
    (h.right.row.allowed y hy).imp id (fun u =>
      (mem_union.mp u).elim (fun a => (mem_sdiff.mp a).1) (fun a => early_sub R A (ts a)))
  have ne (x) (hx : x ∈ p) (hy : x ∈ s) : False := by
    rcases h.right.row.allowed x hy with u | u
    · rcases h.left.allowed x hx with v|v
      · exact (mem_sdiff.mp u).2 v
      · exact f.apart x (early_sub R A v) (sub u)
    · rcases mem_union.mp u with v|v
      · obtain ⟨a,b⟩ := mem_sdiff.mp v
        exact (h.left.allowed x hx).elim (fun l => f.apart x a (h.ideal.sub l)) b
      · exact (mem_sdiff.mp (h.unused v)).2 (List.mem_toFinset.mpr hx)
  refine ⟨good_append.mpr ⟨h.left.good,h.right.row.good,?_⟩,?_,?_,?_⟩
  · intro x hx y hy
    refine ⟨fun e => ne x hx (e.symm ▸ hy),?_⟩
    rcases hs y hy with u|u
    · rcases h.left.allowed x hx with v|v
      · exact fun lt => (mem_sdiff.mp u).2 (h.ideal.down x v y (sub u) lt)
      · exact (mem_early.mp v).2 y u
    · exact f.maximal y u x (hp x hx)
  · intro x hx
    by_cases xl : x ∈ L
    · exact List.mem_append.mpr (.inl (h.left.core x xl))
    · exact List.mem_append.mpr (.inr (h.right.row.core x (mem_sdiff.mpr ⟨hx,xl⟩)))
  · intro x hx
    exact (List.mem_append.mp hx).elim (hp x) (fun u => (hs x u).imp (fun v => sub v) id)
  · rw [List.length_append, h.left.size, h.right.row.size]
    have := h.ideal.balance
    have := h.total
    omega

theorem Packet.unique (f : Family Q A) {L' T' : Finset α} {i' r' : ℕ} {p' s' : List α}
    (h : Packet Q A d k L i r p T s) (h' : Packet Q A d k L' i' r' p' T' s')
    (eq : p ++ s = p' ++ s') :
    L = L' ∧ i = i' ∧ r = r' ∧ p = p' ∧ T = T' ∧ s = s' := by
  have a := seen_left f h.ideal.sub (early_sub _ _) h.left
  have b := seen_left f h'.ideal.sub (early_sub _ _) h'.left
  have first {X : Finset α} {u : List α} (hf : Starts (Q \ X) u) : Starts Q u := by
    obtain ⟨z,hz,t,rfl⟩ := hf
    exact ⟨z,(mem_sdiff.mp hz).1,t,rfl⟩
  obtain ⟨rfl,rfl⟩ := cut_unique (h.join f).good.nodup
    (first h.right.first) (first h'.right.first) (by rw [a,b,h.ideal.size,h'.ideal.size]) eq
  have ll : L = L' := a.symm.trans b
  cases ll
  have c := seen_extra f sdiff_subset (early_sub _ _)
    (fun _ u => (mem_sdiff.mp (h.unused u)).1) h.right
  have e := seen_extra f sdiff_subset (early_sub _ _)
    (fun _ u => (mem_sdiff.mp (h'.unused u)).1) h'.right
  have tt := c.symm.trans e
  cases tt
  have ii := Nat.add_left_cancel (h.left.size.symm.trans h'.left.size)
  cases ii
  exact ⟨rfl,rfl,Nat.add_left_cancel (Nat.add_right_cancel (h.total.trans h'.total.symm)),
    rfl,rfl,rfl⟩

theorem packet_of_cut (f : Family Q A) (h : Row Q A k (p ++ s))
    (hc : (seen Q p).card = d) (hs : Starts Q s) :
    ∃ L i r T, Packet Q A d k L i r p T s := by
  let L := seen Q p
  let R := Q \ L
  let E := early R A
  let T := seen E s
  have hl : Ideal Q L d := cut_ideal h hc
  obtain ⟨gp,gs,cross⟩ := good_append.mp h.good
  have sep (x) (xp : x ∈ p) (xs : x ∈ s) : False := (cross x xp x xs).1 rfl
  have rc : ∀ x ∈ R, x ∈ s := by
    intro x hx
    obtain ⟨xq,xl⟩ := mem_sdiff.mp hx
    exact (List.mem_append.mp (h.core x xq)).resolve_left
      (fun xp => xl (mem_seen.mpr ⟨xp,xq⟩))
  have le : L.card ≤ p.length := by
    rw [← List.toFinset_card_of_nodup gp.nodup]
    exact card_le_card (inter_subset_left)
  have hp : Row L E (p.length - L.card) p := by
    refine ⟨gp,fun _ hx => (mem_seen.mp hx).1,?_,by omega⟩
    intro x hx
    rcases h.allowed x (List.mem_append.mpr (.inl hx)) with xq|xa
    · exact .inl (mem_seen.mpr ⟨hx,xq⟩)
    · exact .inr (mem_early.mpr ⟨xa,fun y hy => (cross x hx y (rc y hy)).2⟩)
  have ut : T ⊆ E \ p.toFinset := by
    intro x hx
    obtain ⟨xs,xe⟩ := mem_seen.mp hx
    exact mem_sdiff.mpr ⟨xe,fun e => sep x (List.mem_toFinset.mp e) xs⟩
  have extras : ∀ x ∈ T, x ∈ s := fun _ hx => (mem_seen.mp hx).1
  have re : R.card + T.card ≤ s.length := by
    have dis : Disjoint R T := by
      refine disjoint_left.mpr ?_
      intro x hx ht
      exact f.apart x (early_sub R A (mem_seen.mp ht).2) (mem_sdiff.mp hx).1
    rw [← card_union_of_disjoint dis, ← List.toFinset_card_of_nodup gs.nodup]
    exact card_le_card fun x hx => List.mem_toFinset.mpr ((mem_union.mp hx).elim (rc x) (extras x))
  have right : TailRow R (A \ E) (s.length - (R.card + T.card)) T s := by
    refine ⟨⟨gs,rc,?_,by omega⟩,?_,extras⟩
    · intro x hx
      rcases h.allowed x (List.mem_append.mpr (.inr hx)) with xq|xa
      · exact .inl (mem_sdiff.mpr ⟨xq, fun xl => sep x (mem_seen.mp xl).1 hx⟩)
      · by_cases xe : x ∈ E
        · exact .inr (mem_union.mpr (.inr (mem_seen.mpr ⟨hx,xe⟩)))
        · exact .inr (mem_union.mpr (.inl (mem_sdiff.mpr ⟨xa,xe⟩)))
    · obtain ⟨z,hz,t,rfl⟩ := hs
      exact ⟨z,mem_sdiff.mpr ⟨hz, fun e => sep z (mem_seen.mp e).1 List.mem_cons_self⟩,t,rfl⟩
  refine ⟨L,_,_,T,hl,hp,ut,right,?_⟩
  have bal : R.card + L.card = Q.card := hl.balance
  have len := h.size
  rw [List.length_append] at len
  omega

abbrev Encoding (α : Type*) :=
  Σ _ : Finset α, Σ _ : ℕ, Σ _ : ℕ, Σ _ : List α, Σ _ : Finset α, List α

noncomputable def packets (Q A : Finset α) (d k : ℕ) : Finset (Encoding α) :=
  (ideals Q d).sigma fun L =>
    (range (k+1)).sigma fun i =>
      (range (k-i+1)).sigma fun r =>
        (words L (early (Q \ L) A) i).sigma fun p =>
          ((early (Q \ L) A \ p.toFinset).powersetCard (k-i-r)).sigma fun T =>
            tails (Q \ L) (A \ early (Q \ L) A) r T

theorem mem_packets :
    (⟨L,i,r,p,T,s⟩ : Encoding α) ∈ packets Q A d k ↔ Packet Q A d k L i r p T s := by
  simp only [packets,mem_sigma,mem_ideals,mem_range,mem_words,mem_powersetCard,mem_tails]
  constructor
  · rintro ⟨hl,hi,hr,hp,⟨ht,hn⟩,hs⟩
    exact ⟨hl,hp,ht,hs,by omega⟩
  · intro h
    have ht := h.total
    exact ⟨h.ideal,by omega,by omega,h.left,⟨h.unused,by omega⟩,h.right⟩

def decode (c : Encoding α) : List α := c.2.2.2.1 ++ c.2.2.2.2.2

theorem decode_mem (f : Family Q A) {c : Encoding α} (h : c ∈ packets Q A d k) :
    decode c ∈ words Q A k := by
  rcases c with ⟨L,i,r,p,T,s⟩
  exact mem_words.mpr ((mem_packets.mp h).join f)

theorem decode_inj (f : Family Q A) {c c' : Encoding α}
    (h : c ∈ packets Q A d k) (h' : c' ∈ packets Q A d k)
    (e : decode c = decode c') : c = c' := by
  rcases c with ⟨L,i,r,p,T,s⟩
  rcases c' with ⟨L',i',r',p',T',s'⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := Packet.unique f (mem_packets.mp h) (mem_packets.mp h') e
  rfl

theorem decode_surj (f : Family Q A) (hd : d < Q.card) {w : List α}
    (h : w ∈ words Q A k) : ∃ c ∈ packets Q A d k, decode c = w := by
  have hw := mem_words.mp h
  have e : seen Q w = Q := by
    ext x
    rw [mem_seen]
    exact and_iff_right_of_imp (hw.core x)
  obtain ⟨p,s,rfl,hc,hs⟩ := cut_exists hw.good.nodup (Q := Q) (d := d) (by rwa [e])
  obtain ⟨L,i,r,T,ht⟩ := packet_of_cut f hw hc hs
  exact ⟨⟨L,i,r,p,T,s⟩,mem_packets.mpr ht,rfl⟩

theorem midpoint_bijection (f : Family Q A) (hd : d < Q.card) (k : ℕ) :
    Set.BijOn (decode (α := α)) (packets Q A d k : Set (Encoding α)) (words Q A k : Set (List α)) :=
  ⟨fun _ hc => decode_mem f hc, fun _ hc _ hc' he => decode_inj f hc hc' he,
    fun _ hw => decode_surj f hd hw⟩

theorem packets_card (f : Family Q A) (hd : d < Q.card) (k : ℕ) :
    (packets Q A d k).card = countRow Q A k :=
  card_bij (fun c _ => decode c) (fun _ h => decode_mem f h)
    (fun _ h _ h' e => decode_inj f h h' e) (fun _ hw => by
      obtain ⟨c,h,e⟩ := decode_surj f hd hw
      exact ⟨c,h,e⟩)

end PolyspacePoset
