import MathProofs.ATSPCore.Routing

/-! Each requested port link needs at most one pair of cover endpoints.
The matching side can certify the remainder using a bounded list of rows. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V] {P : Parts V} {N : Network V I}
  {m : V → Option I} {σ : Perm V} {i j : I} {v : V}

/-- Account for an incoming port by a prefix of the cover path, or
by a forced signal once it has returned to the assignment. -/
def Account (P : Parts V) (m : V → Option I) (σ : Perm V) (i : I) (x : V) :=
  (∃ B : Finset (V × V), B.card ≤ 1 ∧ Proper P B ∧
    (∀ b ∈ B, Route P.rows σ b.1 b.2) ∧ Signal P m σ B i x) ∨
  (x ∈ P.rows ∧ ∃ u ∈ P.R, m u = some i ∧ σ u ∈ P.exits ∧ Route P.rows σ (σ u) x)

lemma account (h : Matching N P m σ) (a : Origin m σ v i) : Account P m σ i (σ v) := by
  induction a with
  | @here x i he =>
    have hr : x ∈ P.R := by
      by_contra hn
      simp [h.marks _ hn] at he
    by_cases hx : σ x ∈ P.R
    · exact .inl ⟨∅,by simp,by simp [Proper],by simp,.start hr he hx⟩
    exact .inr ⟨mem_rows.mpr hx,x,hr,he,mem_sdiff.mpr ⟨h.bij.into _ hr,hx⟩,.nil⟩
  | @next x i _ hn ih =>
    rcases ih with ⟨B,hc,hp,hq,hs⟩|⟨hx,u,hr,he,ha,p⟩
    · exact .inl ⟨B,hc,hp,hq,.step hs hn (h.chain _ hs.inside hn)⟩
    have nextp := p.step hx
    by_cases ht : σ (σ x) ∈ P.R
    · have sink : σ (σ x) ∈ P.sinks :=
        mem_sdiff.mpr ⟨ht,fun e => mem_rows.mp hx ((h.column _).mp e)⟩
      left
      refine ⟨{(σ u,σ (σ x))},by simp,?_,?_,.jump hr he (mem_singleton_self _) ht⟩
      · intro b hb
        obtain rfl := mem_singleton.mp hb
        exact ⟨ha,sink⟩
      intro b hb
      obtain rfl := mem_singleton.mp hb
      exact nextp
    exact .inr ⟨mem_rows.mpr ht,u,hr,he,ha,nextp⟩

lemma pin_one (h : Matching N P m σ) (l : Link m σ i j) :
    ∃ B : Finset (V × V), B.card ≤ 1 ∧ Proper P B ∧
      (∀ b ∈ B, Route P.rows σ b.1 b.2) ∧ Forced P m σ B i j := by
  obtain ⟨x,ha,hj⟩ := l
  rcases account h ha with ⟨B,hc,hp,hq,s⟩|⟨hx,_⟩
  · exact ⟨B,hc,hp,hq,_,s,hj⟩
  simp [h.marks _ (mem_rows.mp hx)] at hj

theorem pin_tree (h : Matching N P m σ) (W : Finset (I × I))
    (links : ∀ e ∈ W, Link m σ e.1 e.2) :
    ∃ B : Finset (V × V), B.card ≤ W.card ∧ Proper P B ∧
      (∀ b ∈ B, Route P.rows σ b.1 b.2) ∧ ∀ e ∈ W, Forced P m σ B e.1 e.2 := by
  induction W using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [Proper],by simp,by simp⟩
  | @insert e W he ih =>
    obtain ⟨D,hc,hp,hq,hf⟩ := ih fun a ha => links a (mem_insert_of_mem ha)
    obtain ⟨B,bc,bp,bq,bf⟩ := pin_one h (links e (mem_insert_self ..))
    refine ⟨B ∪ D,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem he]
      exact (card_union_le ..).trans (by omega)
    · exact fun b hb => (mem_union.mp hb).elim (bp b) (hp b)
    · exact fun b hb => (mem_union.mp hb).elim (bq b) (hq b)
    intro a ha
    rcases mem_insert.mp ha with rfl|h'
    · obtain ⟨x,s,t⟩ := bf
      exact ⟨x,s.mono subset_union_left,t⟩
    obtain ⟨x,s,t⟩ := hf a h'
    exact ⟨x,s.mono subset_union_right,t⟩

variable {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ}
  {f : V → V} {B : Finset (V × V)}

/-- A signal depends only on the matching entries at a small set of rows.
The emitting row before the link and the next emitter are included. -/
theorem signal_support (shape : P.Shape S L) (hd : starts E S (L+1) = ∅)
    (h : Matching (N.overlay w S E D) P m f) (s : Signal P m f B i v) :
    ∃ H : Finset V, H ⊆ P.R ∧ v ∈ H ∧ H.card ≤ L+3 ∧
      ∀ P' : Parts V, H ⊆ P'.R →
        Signal P' m f B i v := by
  suffices aux : ∀ k ≤ L+1, (v ∈ S → v ∈ starts E S k) →
      ∃ H : Finset V, H ⊆ P.R ∧ v ∈ H ∧ H.card + k ≤ L+3 ∧
        ∀ P' : Parts V, H ⊆ P'.R →
          Signal P' m f B i v by
    simpa using aux 0 (by omega) (fun a => a)
  induction s with
  | @start u hr hi ha =>
    intro k hk _
    refine ⟨{u,f u},insert_subset hr (singleton_subset_iff.mpr ha),by simp,?_,?_⟩
    · have hc := card_insert_le u {f u}
      rw [card_singleton] at hc
      omega
    intro P' sub
    exact .start (sub (by simp)) hi (sub (by simp))
  | @jump u t hr hi hp ht =>
    intro k hk _
    refine ⟨{u,t},insert_subset hr (singleton_subset_iff.mpr ht),by simp,?_,?_⟩
    · have hc := card_insert_le u {t}
      rw [card_singleton] at hc
      omega
    intro P' sub
    exact .jump (sub (by simp)) hi hp (sub (by simp))
  | @step u prev hm ha ih =>
    intro k hk walk
    have hs : f u ∈ S := shape.columns (h.bij.into u prev.inside)
    have hw := walk hs
    have lt : k ≤ L := by
      by_contra bad
      rw [show k = L+1 by omega,hd] at hw
      simp at hw
    have inc (hu : u ∈ S) : u ∈ starts E S (k+1) := by
      have a := h.valid u prev.inside
      rw [hm,Network.allowed] at a
      exact mem_filter.mpr ⟨hu,_,hw,(a.resolve_left (not_not.mpr hu)).resolve_left (not_not.mpr hs)⟩
    obtain ⟨H,sub,mem,card,keep⟩ := ih (k+1) (by omega) inc
    refine ⟨insert (f u) H,insert_subset ha sub,mem_insert_self ..,?_,?_⟩
    · have hc := card_insert_le (f u) H
      omega
    intro P' inc'
    exact .step (keep P' (fun _ hx => inc' (mem_insert_of_mem hx))) hm (inc' (mem_insert_self ..))

end ATSPCore
