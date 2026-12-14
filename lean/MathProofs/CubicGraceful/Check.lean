import MathProofs.CubicGraceful.Enumerate

/-! Reflected checks for complete small orders, including row generation. -/
namespace CubicGraceful
open SimpleGraph Function

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem degree_count (hc : Cubic G) : 3 * n = 2 * Nat.card G.edgeSet := by
  classical
  have degree (v) : G.degree v = 3 := by
    simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using hc v
  simpa [degree,edgeFinset_card,Nat.card_eq_fintype_card,mul_comm] using
    G.sum_degrees_eq_twice_card_edges

def value (L : List ℕ) (i : Fin n) : ℕ := L[i.val]?.getD 0

def accepts (p : Table n) (L : List ℕ) : Bool :=
  let m := 3*n/2
  L.length == n && decide L.Nodup && L.all (fun x => decide (x ≤ m)) &&
    (List.finRange m).all fun d =>
      (List.finRange n).any fun x => (p[x.val]?.getD []).any fun y =>
        value L y == value L x + (d.val + 1)

def batch : List (Table n) → List (List ℕ) → Bool
  | [], [] => true
  | p::ps, L::Ls => accepts p L && batch ps Ls
  | _, _ => false

theorem batch_entry {ps : List (Table n)} {Ls : List (List ℕ)} {p : Table n}
    (hb : batch ps Ls = true) (hp : p ∈ ps) : ∃ L, accepts p L = true := by
  induction ps generalizing Ls with
  | nil => simp at hp
  | cons q qs ih =>
    cases Ls with
    | nil => simp [batch] at hb
    | cons L Ls =>
      simp only [batch,Bool.and_eq_true] at hb
      rcases List.mem_cons.mp hp with rfl | mem
      · exact ⟨L,hb.1⟩
      · exact ih hb.2 mem

theorem accepts_sound [DecidableRel G.Adj] (hc : Cubic G) {L : List ℕ}
    (h : accepts (table G) L = true) : Graceful G := by
  let m := 3*n/2
  have count : Nat.card G.edgeSet = m := by
    have := degree_count hc
    unfold m
    omega
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨len,nd⟩,bound⟩,all⟩ := h
  have atLabel (x : Fin n) : value L x = L[x.val]'(by omega) := by
    simp [value,List.getElem?_eq_getElem (show x.val < L.length by omega)]
  have inj : Injective (value (n := n) L) := by
    intro x y eq
    rw [atLabel,atLabel] at eq
    exact Fin.ext (nd.getElem_inj_iff.mp eq)
  have bounded (x : Fin n) : value L x ≤ m := by
    rw [atLabel]
    exact of_decide_eq_true ((List.all_eq_true.mp bound) _ (List.getElem_mem _))
  have occurs (d : Fin m) : ∃ e : G.edgeSet, gap (value L) e.val = d.val + 1 := by
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp ((List.all_eq_true.mp all) d (List.mem_finRange d))
    rw [table_row,Option.getD_some] at hx
    obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp hx
    refine ⟨⟨s(x,y),G.mem_edgeSet.mpr ((mem_neighbors G x y).mp hy)⟩,?_⟩
    change gap (value L) s(x,y) = _
    rw [gap_mk,beq_iff_eq.mp eq]
    omega
  choose edges spec using occurs
  have distinct : Injective edges := by
    intro i j eq
    have e := spec i
    rw [eq,spec] at e
    exact Fin.ext (Nat.add_right_cancel e.symm)
  have onto := ((Fintype.bijective_iff_injective_and_card edges).mpr
    ⟨distinct,by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,count]⟩).2
  exact ⟨_,(labeling_of_list inj bounded edges onto spec).2⟩

def AtOrder (n : ℕ) : Prop := ∀ G : SimpleGraph (Fin n), G.Connected → Cubic G → Graceful G

def Checked (ps : List (Table n)) : Prop := ∀ p ∈ ps, ∃ L, accepts p L = true

theorem of_checked (h : Checked (enumerate n n)) :
    AtOrder n := by
  classical
  intro G conn hc
  obtain ⟨H,⟨iso⟩,ho⟩ := normalize G
  have ch := Cubic.of_iso iso hc
  have hh := enumerate_complete ch (iso.connected_iff.mpr conn) ho
  obtain ⟨_,valid⟩ := h _ hh
  exact Graceful.of_iso iso.symm (accepts_sound ch valid)

theorem of_batch (labels : List (List ℕ)) (h : batch (enumerate n n) labels = true) :
    AtOrder n := of_checked (fun _ hp => batch_entry h hp)

end CubicGraceful
