import MathProofs.ATSPCore.Slack

/-! Re-root the alternating tree or augment at a free column. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type} {R U D L : Finset V} {t : Tree V} {w : Table V} {x y r : V}

def patch (f : V → V) (x y : V) : V → V := fun v => if v = x then y else f v

def grow (t : Tree V) (x y r : V) : Tree V :=
  ⟨insert r t.X,insert y t.Y,t.d,fun v => if v = r then patch (t.alt x) x y else t.alt v⟩

def close (t : Tree V) (L : Finset V) (x y : V) : Plan V :=
  ⟨insert y L,t.d,patch (t.alt x) x y⟩

lemma patch_tight {f : V → V} {d : Dual V} (hx : x ∈ D) (hy : y ∉ L)
    (h : Tight w (D.erase x) L d f) (he : w x y ≠ none)
    (eq : d.p x + d.q y = cost w x y) : Tight w D (insert y L) d (patch f x y) := by
  have rest (u : V) (hu : u ∈ D.erase x) : patch f x y u = f u :=
    ite_eq_right (mem_erase.mp hu).1
  have atx : patch f x y x = y := ite_eq_left rfl
  have iff (u : V) (hu : u ∈ D) : patch f x y u = y ↔ u = x := by
    by_cases e : u = x
    · simp only [e,atx]
    have a := mem_erase.mpr ⟨e,hu⟩
    rw [rest u a]
    exact iff_of_false (ne_of_mem_of_not_mem (h.bij.into u a) hy) e
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro u hu
    by_cases e : u = x
    · rw [e,atx]; exact mem_insert_self ..
    have a := mem_erase.mpr ⟨e,hu⟩
    rw [rest u a]
    exact mem_insert_of_mem (h.bij.into u a)
  · intro u hu v hv e
    have hvu : u = x ↔ v = x := by rw [← iff u hu,← iff v hv,e]
    by_cases a : u = x
    · exact a.trans (hvu.mp a).symm
    have i := mem_erase.mpr ⟨a,hu⟩
    have j := mem_erase.mpr ⟨mt hvu.mpr a,hv⟩
    rw [rest _ i,rest _ j] at e
    exact h.bij.inj _ i _ j e
  · intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact ⟨x,hx,atx⟩
    obtain ⟨u,hu,e⟩ := h.bij.onto _ a
    exact ⟨u,(mem_erase.mp hu).2,(rest _ hu).trans e⟩
  · intro u hu
    by_cases e : u = x
    · rwa [e,atx]
    have a := mem_erase.mpr ⟨e,hu⟩
    rw [rest u a]
    exact h.live u a
  intro u hu
  by_cases e : u = x
  · rwa [e,atx]
  have a := mem_erase.mpr ⟨e,hu⟩
  rw [rest u a]
  exact h.hit u a

lemma switch {d : Dual V} {f : V → V} (hx : x ∈ D) (a : Tight w (D.erase x) L d f)
    (hr : r ∈ D.erase x) (e : f r = y) (he : w x y ≠ none)
    (eq : d.p x + d.q y = cost w x y) : Tight w (D.erase r) L d (patch f x y) := by
  have n := (mem_erase.mp hr).1
  have hl : y ∈ L := e ▸ a.bij.into _ hr
  have del : Tight w ((D.erase x).erase r) (L.erase y) d f := by
    rw [← e]
    exact ⟨Packing.Bij_erase a.bij hr,fun u hu => a.live _ (mem_erase.mp hu).2,
      fun u hu => a.hit _ (mem_erase.mp hu).2⟩
  rw [erase_right_comm] at del
  have h := patch_tight (mem_erase.mpr ⟨Ne.symm n,hx⟩) (notMem_erase y L) del he eq
  rwa [insert_erase hl] at h

theorem grow_inv (h : Inv w R U D L t) (hx : x ∈ t.X) (hn : y ∉ t.Y)
    (he : w x y ≠ none) (eq : t.d.p x + t.d.q y = cost w x y)
    (hr : r ∈ D.erase x) (e : t.alt x r = y) : Inv w R U D L (grow t x y r) := by
  have nr : r ∉ t.X := fun a => hn (e ▸ (h.tree _ hx _ hr).mpr a)
  have hl : y ∈ L := e ▸ (h.tight x hx).bij.into _ hr
  have rd := (mem_erase.mp hr).2
  have edge (u : V) (hu : u ∈ t.X) (v : V) (hv : v ∈ D.erase u) :
      t.alt u v ∈ insert y t.Y ↔ v ∈ insert r t.X := by
    have r' := mem_erase.mpr ⟨ne_of_mem_of_not_mem hu nr |>.symm,rd⟩
    have a := (h.agree _ hu _ hx _ rd nr).trans e
    have b : t.alt u v = y ↔ v = r :=
      ⟨fun q => (h.tight u hu).bij.inj _ hv _ r' (q.trans a.symm),fun q => q.symm ▸ a⟩
    rw [mem_insert,mem_insert,b,h.tree _ hu _ hv]
  have outside (u : V) (hu : u ∈ insert r t.X) (v : V) (hv : v ∈ D)
      (n : v ∉ insert r t.X) : (grow t x y r).alt u v = t.alt x v := by
    have nv : v ∉ t.X := fun a => n (mem_insert_of_mem a)
    rcases mem_insert.mp hu with rfl|a
    · simp [grow,patch,ne_of_mem_of_not_mem hx nv |>.symm]
    simp only [grow,ite_eq_right (ne_of_mem_of_not_mem a nr)]
    exact h.agree u a x hx _ hv nv
  refine ⟨insert_subset rd h.rows,insert_subset hl h.cols,?_,h.dual,?_,?_,?_⟩
  · simp only [grow,card_insert_of_notMem nr,card_insert_of_notMem hn,h.size]
  · intro u hu
    rcases mem_insert.mp hu with rfl|a
    · simpa only [grow,ite_true] using switch (h.rows hx) (h.tight x hx) hr e he eq
    simpa only [grow,ite_eq_right (ne_of_mem_of_not_mem a nr)] using h.tight u a
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|a
    · by_cases hvx : v = x
      · subst v
        simp [grow,patch,hx]
      have h' := mem_erase.mpr ⟨hvx,(mem_erase.mp hv).2⟩
      simpa only [grow,ite_true,patch,ite_eq_right hvx] using edge x hx v h'
    simpa only [grow,ite_eq_right (ne_of_mem_of_not_mem a nr)] using edge u a v hv
  intro u hu z hz v hv n
  exact (outside _ hu _ hv n).trans (outside _ hz _ hv n).symm

end ATSPCore.Hungarian
