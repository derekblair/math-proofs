import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
namespace SidonClique

def Clique (adj : ℕ→ℕ→Bool) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y = true

def Separated (adj : ℕ→ℕ→Bool) (g : List ℕ) : Prop :=
  ∀ x ∈ g, ∀ y ∈ g, x ≠ y → adj x y = false

theorem color_card (adj : ℕ→ℕ→Bool) (G : List (List ℕ)) (A : Finset ℕ)
    (cl : Clique adj A) (sep : ∀ g ∈ G, Separated adj g)
    (cover : ∀ x ∈ A, ∃ g ∈ G, x ∈ g) : A.card ≤ G.length := by
  induction G generalizing A with
  | nil =>
    have he : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
      obtain ⟨g,hg,_⟩ := cover x hx
      simp at hg)
    simp [he]
  | cons g G ih =>
    let I := A.filter (fun x => x∈g)
    let R := A.filter (fun x => x∉g)
    have hi : I.card≤1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      by_contra h
      have ha := cl x hx'.1 y hy'.1 h
      have hb := sep g (List.mem_cons_self) x hx'.2 y hy'.2 h
      simp_all)
    have hr : R.card≤G.length := ih R
      (fun x hx y hy h => cl x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h)
      (fun g' hg' => sep g' (List.mem_cons_of_mem g hg'))
      (by
        intro x hx
        obtain ⟨g',hg',hx'⟩ := cover x (Finset.mem_filter.mp hx).1
        rcases List.mem_cons.mp hg' with he|he
        · subst g'; exact False.elim ((Finset.mem_filter.mp hx).2 hx')
        · exact ⟨g',he,hx'⟩)
    have hsum : I.card + R.card = A.card := Finset.card_filter_add_card_filter_not (fun x => x ∈ g)
    simp only [List.length_cons]
    omega

inductive Cert
  | color (groups : List (List ℕ))
  | split (v : ℕ) (yes no : Cert)
  deriving Inhabited

def check (adj : ℕ→ℕ→Bool) (P : List ℕ) (r : ℕ) : Cert → Bool
  | .color groups => decide (groups.length<r) &&
      P.all (fun x => groups.any (fun g => g.contains x)) &&
      groups.all (fun g => g.all (fun x => g.all (fun y => x==y || !(adj x y))))
  | .split v yes no => decide (0<r) && P.contains v &&
      check adj (P.filter (fun x => decide (x ≠ v) && adj v x)) (r-1) yes &&
      check adj (P.filter (fun x => decide (x ≠ v))) r no

theorem check_sound (adj : ℕ→ℕ→Bool) (c : Cert) (P : List ℕ) (r : ℕ)
    (h : check adj P r c = true) (A : Finset ℕ) (cl : Clique adj A)
    (sub : ∀ x ∈ A, x∈P) : A.card<r := by
  induction c generalizing P r A with
  | color groups =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
      List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hr,hcov⟩,hs⟩
    have hcov' : ∀ x ∈ A, ∃ g ∈ groups, x∈g := fun x hx => hcov x (sub x hx)
    have hs' : ∀ g ∈ groups, Separated adj g := by
      intro g hg x hx y hy hne
      rcases hs g hg x hx y hy with he|he
      · exact False.elim (hne he)
      · exact he
    exact lt_of_le_of_lt (color_card adj groups A cl hs' hcov') hr
  | split v yes no ihy ihn =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    rcases h with ⟨⟨⟨hr,hv⟩,hy⟩,hn⟩
    by_cases hm : v∈A
    · have hs : ∀ x∈A.erase v, x∈P.filter (fun x=>decide (x ≠ v) && adj v x) := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact List.mem_filter.mpr ⟨sub x hx'.2, by simp [hx'.1,cl v hm x hx'.2 (Ne.symm hx'.1)]⟩
      have hc : Clique adj (A.erase v) := fun x hx y hy hh => cl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hh
      have ht := ihy _ _ hy (A.erase v) hc hs
      rw [Finset.card_erase_of_mem hm] at ht
      omega
    · have hs : ∀ x∈A, x∈P.filter (fun x=>decide (x ≠ v)) := by
        intro x hx
        have hne : x≠v := fun he=>hm (he ▸ hx)
        exact List.mem_filter.mpr ⟨sub x hx,by simp [hne]⟩
      exact ihn _ _ hn A cl hs
end SidonClique
#print axioms SidonClique.color_card
#print axioms SidonClique.check_sound

