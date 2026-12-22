import MathProofs.PrototypeMotifs.Recovery
import MathProofs.PrototypeMotifs.Leaves
import MathProofs.PrototypeMotifs.Eliminate

/-! Only the proof of acceptance sees the unknown centres and bags. -/
namespace PrototypeMotifs
open Finset
noncomputable section
variable {V : Type} {k r w : ℕ}

def cap (k r w : ℕ) := max (w+1+(4*r*(k-1)+k*r)) (2*r+1)

theorem Width.mono {A : Fields V} (h : Width A k) (m : k ≤ w) : Width A w := by
  obtain ⟨B,i,L,t,a⟩ := h
  exact ⟨B,i,L,t,fun x => (a x).trans m⟩

namespace Host
variable [LinearOrder V] [Fintype V] {G : Host V} {b : Bool} {C : Fields V}

structure Witness (G : Host V) (k r w : ℕ) (b : Bool) (C : Fields V) : Prop where
  count : ((G.shore b).image C).card ≤ k
  radius : ∀ x ∈ G.shore b, (delta (G.adj x) (C x)).card ≤ r
  width : Width (G.errors b C) (w+1)

def Promise (G : Host V) (k r w : ℕ) := ∃ b C, G.Witness k r w b C

theorem Witness.few (h : G.Witness k r w b C) : (G.reps k r b).card ≤ k := by
  have t := G.reps_sub k r b
  have i : Set.InjOn C ↑(G.reps k r b) := by
    intro x hx y hy e
    apply (G.packed k r _).far _ hx _ hy
    apply (G.near_iff _ _ _).mpr
    have q := triangle (G.adj x) (C x) (G.adj y)
    rw [e,delta_swap (C y)] at q
    have l := h.radius _ (t hx)
    rw [e] at l
    have := h.radius _ (t hy)
    omega
  rw [← card_image_iff.mpr i]
  exact (card_le_card (image_mono C t)).trans h.count

theorem Witness.distance (h : G.Witness k r w b C) {x : V} (a : x ∈ G.shore b) :
    (delta (C x) (C (G.rep k r b x))).card ≤ 4*r := by
  let y := G.rep k r b x
  have p := h.radius _ (G.reps_sub k r b (G.assigned k r b h.few a))
  have q := triangle (C x) (G.adj x) (C y)
  rw [delta_swap (C x) (G.adj x)] at q
  have z := triangle (G.adj x) (G.adj y) (C y)
  have u := h.radius _ a
  have v := G.close k r b x
  dsimp only [y] at q z
  omega

theorem Witness.recovered (h : G.Witness k r w b C) :
    Width (G.edits k r b) (w+1+(4*r*(k-1)+k*r)) := by
  let S := (G.shore b).image C
  let T := (G.reps k r b).biUnion (G.errors b C)
  obtain ⟨E,m,q⟩ := exception S (4*r) ∅
  have l : E.card ≤ 4*r*(k-1) := by
    simp only [card_empty,zero_add] at m
    exact m.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_image_le.trans h.count) _))
  have j : T.card ≤ k*r := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ r ?_).trans
      (Nat.mul_le_mul_right r h.few))
    intro x a
    have e := G.reps_sub k r b a
    simpa [errors,e] using h.radius _ e
  have z : ∀ x, G.edits k r b x ⊆ G.errors b C x ∪ (E ∪ T) := by
    intro x
    by_cases a : x ∈ G.shore b
    · let y := G.rep k r b x
      have i : y ∈ G.reps k r b := G.assigned k r b h.few a
      have s := G.reps_sub k r b i
      have d := q _ (mem_image_of_mem C a) _ (mem_image_of_mem C s) (h.distance a)
      intro v hv
      simp only [edits,errors,ite_eq_left a,Function.comp_apply] at hv ⊢
      rcases mem_union.mp (delta_sub _ (C x) _ hv) with f|f
      · exact mem_union_left _ f
      apply mem_union_right
      rcases mem_union.mp (delta_sub _ (C y) _ f) with g|g
      · exact mem_union_left _ (d g)
      apply mem_union_right
      exact mem_biUnion.mpr ⟨y,i,by rw [errors,ite_eq_left s,delta_swap]; exact g⟩
    · simp [edits,errors,a]
  exact (h.width.enlarge (E ∪ T) z).mono (Nat.add_le_add_left
    ((card_union_le E T).trans (Nat.add_le_add l j)) _)

def fields (G : Host V) (k r : ℕ) (b : Bool) := includeSelf (G.edits k r b)

theorem self (G : Host V) (k r : ℕ) (b : Bool) (x : V) : x ∈ G.fields k r b x :=
  mem_insert_self _ _

theorem fan (G : Host V) (k r : ℕ) (b : Bool) : Fan (G.fields k r b) (2*r+1) :=
  fun x => (card_insert_le _ _).trans (Nat.succ_le_succ (G.edits_small k r b x))

def passes (G : Host V) (k r w n : ℕ) (b : Bool) :=
  (G.reps k r b).card ≤ k ∧ accepts (G.fields k r b) (cap k r w) n

theorem Witness.passes (h : G.Witness k r w b C) (n : ℕ) : G.passes k r w n b :=
  ⟨h.few,width_accepts n (G.self k r b)
    (h.recovered.leaves (G.shore b) (G.other k r b h.few)
      (fun _ a => by simp [edits,errors,a]) (G.edits_small k r b))⟩

open Classical in
def chooseSide (G : Host V) (k r w n : ℕ) := if G.passes k r w n false then false else true

theorem Promise.passes (h : G.Promise k r w) (n : ℕ) :
    G.passes k r w n (G.chooseSide k r w n) := by
  unfold chooseSide
  split
  next a => exact a
  next a =>
    obtain ⟨_|_,C,e⟩ := h
    · exact (a (e.passes n)).elim
    · exact e.passes n

end Host
end
end PrototypeMotifs
