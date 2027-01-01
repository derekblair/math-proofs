import MathProofs.DyadicRank.StoredWalkMass
import MathProofs.DyadicRank.StoredLiftGraph

/-! Both coordinates of the same integer expansion. The scalar uses all
accepted labels, while the mark selects just those passing through its site. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk Finset
variable {p n : ℕ}

theorem scalar_sum {α : Type} [DecidableEq α] (w : α → ℤ) (i : α) (xs : List (List α))
    (h : ∀ m ∈ xs, m.Nodup) :
    (Jet.sum (Jet.prod (Jet.mark w i)) xs).1 = (xs.map (Jet.weight w)).sum := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    rw [Jet.sum, Jet.retain w i (h m List.mem_cons_self), List.map_cons, List.sum_cons]
    exact congrArg (Jet.weight w m + ·) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem accepts_iff (N : Graph n) (a : List ℕ) (ha : a.length = p) (f : Pattern.Label p n) :
    f ∈ Pattern.grouped (Pattern.loose p N) a ↔ accepts N a (label f) := by
  obtain ⟨hl,hr,hm⟩ := ends_label f
  simp only [Pattern.grouped, mem_filter, loose_iff, compatible_iff _ ha,
    accepts, hl, hr, hm, and_assoc]

theorem scalar_mass (hp : 0 < p) (N : Graph n) (a : List ℕ) (ha : a.length = p)
    (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n) :
    (Jet.sum (Jet.prod (Jet.mark (weights z) (slot j))) (StoredWalk.words N (StoredWalk.decode p a))).1 =
      Raw.mass (Pattern.grouped (Pattern.loose p N) a) z := by
  rw [scalar_sum _ _ _ (word_nodup N (decode_nodup p a)),
    ← List.sum_toFinset _ (words_once N p a), Raw.mass]
  symm
  apply Finset.sum_bij (fun f _ => StoredWalk.encode (label f) (StoredWalk.decode p a))
  · intro f hf
    exact List.mem_toFinset.mpr ((label_iff hp N a _).mpr ((accepts_iff N a ha f).mp hf))
  · intro f _ g _ he
    have h := encode_inj a he
    funext i
    simpa [label] using congrFun h ((unnumber p).symm i)
  · intro m hm
    obtain ⟨f,hf,rfl⟩ := (cover hp N a m).mp (List.mem_toFinset.mp hm)
    let g := f ∘ (unnumber p).symm
    have hg : label g = f := by funext i; simp [label, g]
    exact ⟨g, (accepts_iff N a ha g).mpr (by rw [hg]; exact hf), by rw [hg]⟩
  · exact fun f _ => (weight_encode a z f).symm

theorem marked_mass (hp : 0 < p) (N : Graph n) (a : List ℕ) (ha : a.length = p)
    (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n) :
    (Jet.sum (Jet.prod (Jet.mark (weights z) (slot j))) (StoredWalk.words N (StoredWalk.decode p a))).2 =
      Raw.mass (Pattern.grouped (Pattern.atSite N j) a) z :=
  (Jet.retain_sum (weights z) (slot j) _ (word_nodup N (decode_nodup p a))).trans
    (mass_eq hp N a ha z j)

end DyadicRank.StoredBody
