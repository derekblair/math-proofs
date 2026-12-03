module

public import K4D9U3.UPathG

/-!
K4D9U3.UPathS — soundness item S3b (LEAN_PLAN rev 16; K4D9U3 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
`upath_G`: a `badUpT` entry (via its skeleton) and connector sets X(x,y) of G-common neighbours of uu x, uu y outside U
with |X(x,y)| ≥ rB x y give, for every A with |A| ≤ s avoiding U, a G-path of k distinct vertices uu v … uu u avoiding A.
-/

@[expose] public section
namespace K4D9U3
open SimpleGraph K4D9C3 K4D10M

variable {V : Type*} [DecidableEq V]

theorem zip_tail_ne : ∀ (sq : List Nat) (a b : Nat), sq.Nodup → (a, b) ∈ sq.zip sq.tail → a ≠ b := by
  intro sq
  induction sq with
  | nil => intro a b _ h; simp at h
  | cons x rest ih =>
    intro a b hnd h
    cases rest with
    | nil => simp at h
    | cons y r =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · intro e; subst e; exact hx (by simp)
      · exact ih a b hnd' (by simpa using h)

theorem cpsOf_zip {sq : List Nat} {st : List Bool} {p : Nat × Nat} (h : p ∈ cpsOf sq st) : (p.1, p.2) ∈ sq.zip sq.tail := by
  simp only [cpsOf, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨⟨a, b⟩, t⟩, ⟨hm, _⟩, rfl⟩ := h
  exact (List.of_mem_zip hm).1

theorem cpsOf_nodup : ∀ (sq : List Nat) (st : List Bool), sq.Nodup → (cpsOf sq st).Nodup := by
  intro sq
  induction sq with
  | nil => intro st _; simp [cpsOf]
  | cons x rest ih =>
    intro st hnd
    cases rest with
    | nil => simp [cpsOf]
    | cons y r =>
      cases st with
      | nil => simp [cpsOf]
      | cons b bs =>
        obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
        rw [cpsOf_cons]
        have ih' := ih bs hnd'
        cases b
        · simpa using ih'
        · simp only [if_true, List.singleton_append, List.nodup_cons]
          exact ⟨fun hm => hx (mem_cpsOf hm).1, ih'⟩

theorem upath_G (G : SimpleGraph V) (F : List (Nat × Nat)) (m : List Nat) (uu : Nat → V)
    (huu : ∀ x < 3, ∀ y < 3, uu x = uu y → x = y) (X : Nat → Nat → Finset V)
    (hXadj : ∀ x y z, z ∈ X x y → G.Adj (uu x) z ∧ G.Adj z (uu y))
    (hXU : ∀ x y z, z ∈ X x y → ∀ w < 3, z ≠ uu w)
    (hXc : ∀ x < 3, ∀ y < 3, x ≠ y → rB F m x y ≤ (X x y).card)
    (hUe : ∀ x < 3, ∀ y < 3, x ≠ y → isF F x y = false → G.Adj (uu x) (uu y))
    (v0 : V) {v u k s : Nat} (sk : USkel F m v u k s) (A : Finset V) (hA : A.card ≤ s) (hAU : ∀ w < 3, uu w ∉ A) :
    ∃ w : List V, w.length = k ∧ w.head? = some (uu v) ∧ w.getLast? = some (uu u) ∧ w.Nodup ∧ vchain G.Adj w ∧
      ∀ z ∈ w, z ∉ A := by
  obtain ⟨sq, st, hlen, hnd, hlt, hhead, hlast, hne, hedge, ord, hperm, hbound, hk⟩ := sk
  have hcps : ∀ p ∈ cpsOf sq st, p.1 < 3 ∧ p.2 < 3 ∧ p.1 ≠ p.2 := fun p hp =>
    ⟨hlt _ (mem_cpsOf hp).1, hlt _ (mem_cpsOf hp).2, zip_tail_ne sq _ _ hnd (cpsOf_zip hp)⟩
  have hperm' : ord.Perm (cpsOf sq st) := hperm
  have hordnd : ord.Nodup := hperm'.nodup_iff.2 (cpsOf_nodup sq st hnd)
  obtain ⟨c, hc1, hc2⟩ := greedy v0 (fun p => X p.1 p.2) ord A hordnd (by
    intro j hj
    have h1 := hbound j hj
    have hm : ord[j] ∈ cpsOf sq st := hperm'.subset (List.getElem_mem hj)
    have h2 := hXc _ (hcps _ hm).1 _ (hcps _ hm).2.1 (hcps _ hm).2.2
    omega)
  have hc1' : ∀ p ∈ cpsOf sq st, c p ∈ X p.1 p.2 ∧ c p ∉ A := fun p hp => hc1 p (hperm'.symm.subset hp)
  have hc2' : ∀ p ∈ cpsOf sq st, ∀ p' ∈ cpsOf sq st, c p = c p' → p = p' := fun p hp p' hp' =>
    hc2 p (hperm'.symm.subset hp) p' (hperm'.symm.subset hp')
  refine ⟨expand uu c sq st, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [expand_len uu c sq st hlen, hk, hperm'.length_eq]
  · cases sq with
    | nil => exact absurd rfl hne
    | cons x r => rw [expand_head]; simp only [List.headD_cons] at hhead; rw [hhead]
  · rw [expand_last uu c sq st hlen, hlast]
  · exact expand_nodup uu c sq st hlen hnd (fun x hx y hy e => huu x (hlt x hx) y (hlt y hy) e)
      (fun p hp x hx => hXU _ _ _ (hc1' p hp).1 x (hlt x hx))
      hc2'
  · refine expand_chain uu c G sq st hlen ?_ ?_
    · intro p hp hf
      have hz := (List.of_mem_zip hp).1
      have hne' := zip_tail_ne sq _ _ hnd hz
      have h1 := List.of_mem_zip hz
      exact hUe _ (hlt _ h1.1) _ (hlt _ (List.mem_of_mem_tail h1.2)) hne' (hedge p hp hf)
    · intro p hp
      exact hXadj _ _ _ (hc1' p hp).1
  · intro z hz
    rcases expand_mem uu c sq st z hz with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hAU x (hlt x hx)
    · exact (hc1' p hp).2

end K4D9U3
end
