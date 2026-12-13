import MathProofs.SchreierDipole.Tape
import MathProofs.SchreierDipole.Cosets

/-! When the stabilizer contains the derived group, winding completely
determines the endpoint. A pair of vertices can be separated either
directly or after adding or subtracting the winding of the entire word. -/
namespace SchreierDipole

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

def periods : AddSubgroup Site where
  carrier := {p | marked x y p ∈ stabilizerImage H}
  zero_mem' := by simp [marked]; exact ⟨1, H.one_mem, map_one _⟩
  add_mem' := by
    intro a b ha hb
    have e : marked x y (a + b) = marked x y a * marked x y b := by
      simp only [marked, Prod.fst_add, Prod.snd_add, zpow_add]
      ac_rfl
    exact show marked x y (a + b) ∈ stabilizerImage H from e.symm ▸ (stabilizerImage H).mul_mem ha hb
  neg_mem' := by
    intro a ha
    have e : marked x y (-a) = (marked x y a)⁻¹ := by
      simp [marked, zpow_neg, mul_comm]
    exact show marked x y (-a) ∈ stabilizerImage H from e.symm ▸ (stabilizerImage H).inv_mem ha

def point (p : Site) := coset H (rep x y p)

variable (ab : commutator G ≤ H)

include ab in
theorem point_eq (p q : Site) : point H x y p = point H x y q ↔ q - p ∈ periods H x y := by
  change coset H _ = coset H _ ↔ marked x y (q - p) ∈ stabilizerImage H
  rw [coset_eq, marked_sub, ← rep_marked, ← rep_marked, ← map_inv, ← map_mul]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨a, ha, he⟩
    have h : a⁻¹ * (rep x y q * (rep x y p)⁻¹) ∈ commutator G := by
      rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    simpa using H.mul_mem ha (ab h)

include ab in
theorem point_north (p : Site) :
    move H y (point H x y p) = point H x y (p + (0, 1)) := by
  apply Eq.symm
  exact (coset_eq H _ _).mpr (ab (correction x y p).property)

theorem point_east (p : Site) :
    move H x (point H x y p) = point H x y (p + (1, 0)) :=
  congrArg (coset H) (east_rep x y p)

namespace Flat

def read (s : State) : Vertex (Coset H) := (s.right, point H x y s.site)

include ab in
theorem step (s : State) (c : ℕ) : Edge H x y (read H x y s) (read H x y (s.step c)) := by
  rcases s with ⟨b, p, f⟩
  match c, b with
  | 0, false | 0, true => exact Or.inl rfl
  | 1, false => exact Or.inr (Or.inl (point_east H x y p))
  | 1, true =>
    have h := point_east H x y (p - (1, 0))
    rw [sub_add_cancel] at h
    exact Or.inr (Or.inl h)
  | _ + 2, false => exact Or.inr (Or.inr (point_north H x y ab p))
  | _ + 2, true =>
    have h := point_north H x y ab (p - (0, 1))
    rw [sub_add_cancel] at h
    exact Or.inr (Or.inr h)

include ab in
theorem walk (s : State) (w : List ℕ) :
    Walk (Edge H x y) (read H x y s) ((s.trace w).map (read H x y))
      (read H x y (s.finish w)) := by
  induction w generalizing s with
  | nil => exact .nil _
  | cons c w ih => exact .cons (step H x y ab s c) (ih _)

def radius (d : Site) : ℕ := max (max d.1.natAbs d.2.natAbs) (d.1 + d.2).natAbs

def free (L : AddSubgroup Site) (n : ℕ) : Prop :=
  ∀ d ∈ L, radius d ≤ n → d = 0

def test (n : ℕ) (d : Site) : Bool := decide (radius d ≤ n ∧ d ≠ 0)

def apart (n : ℕ) (z : Site) (s t : State) : Bool :=
  let d := t.site - s.site
  s.right != t.right || test n d || test n (d + z) || test n (d - z)

def good (n : ℕ) (z : Site) : List State → Bool
  | [] => true
  | s :: l => l.all (apart n z s) && good n z l

def cert (n k : ℕ) (z : Site) (w : List ℕ) : Bool :=
  let t := State.initial.finish w
  w.length == 2^k && !t.right && t.site == z && good n z (State.initial.trace w)

variable {n k : ℕ} {z : Site}
    (hf : free (periods H x y) n) (hz : z ∈ periods H x y)

include ab hf hz in
theorem distinct {s t : State} (h : apart n z s t) : read H x y s ≠ read H x y t := by
  intro he
  obtain ⟨hb, hp⟩ := Prod.mk.inj he
  have hm := (point_eq H x y ab _ _).mp hp
  simp only [apart, hb, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, test,
    decide_eq_true_eq] at h
  rcases h with (⟨hd, hn⟩ | ⟨hd, hn⟩) | ⟨hd, hn⟩
  · exact hn (hf _ hm hd)
  · exact hn (hf _ ((periods H x y).add_mem hm hz) hd)
  · exact hn (hf _ ((periods H x y).sub_mem hm hz) hd)

include ab hf hz in
theorem nodup {l : List State} (h : good n z l) : (l.map (read H x y)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons s l ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨?_, ih h₂⟩
    intro hm
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
    exact distinct H x y ab hf hz (List.all_eq_true.mp h₁ _ ht) he.symm

include ab hf hz in
theorem simple {w : List ℕ} (h : cert n k z w) : Simple (Edge H x y) (2^k) := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hl, hb⟩, hp⟩, hd⟩ := h
  have hw := walk H x y ab .initial w
  have e : read H x y (State.initial.finish w) = read H x y State.initial := by
    unfold read
    rw [hb, hp]
    refine Prod.ext rfl (Eq.symm ((point_eq H x y ab 0 z).mpr ?_))
    rwa [sub_zero]
  rw [e] at hw
  exact ⟨_, _, hw, nodup H x y ab hf hz hd, by simpa using hl⟩

end Flat
end SchreierDipole
