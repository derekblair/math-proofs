import MathProofs.HasseJump.ExpressionSaturateTable

/-! # Unrestricted recognition and an actual named witness

The induction keeps the future matrix as a proof parameter. The
algorithm never enumerates these matrices. Every constructor pays
for itself and at most one block of links.
-/

namespace HasseJump.Clique.Search.Saturated
open Term Slots.Syntax

variable {n k : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {d : Bool}
  {t : Term (Fin n) (Fin k)} {f : Future (Fin k)}

private theorem budget {a b : ℕ} (h : a ≤ b * charge k) :
    a + 1 + k*k ≤ (b+1) * charge k := by
  rw [Nat.add_mul,one_mul,Nat.add_assoc]
  exact Nat.add_le_add_right h _

theorem simulate (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x)
    (j : ℕ) (h : Fits d G f t) (size : t.nodes ≤ horizon n) (room : t.nodes ≤ j) :
    ∃ u ∈ table d G k j, Same t u ∧ Fits d G f u ∧ u.nodes ≤ t.nodes * charge k := by
  induction j generalizing t f with
  | zero => cases t <;> simp [nodes] at room
  | succ j ih =>
    have labels : ∀ i, i ∈ List.finRange k := by simp
    have self (v : Term (Fin n) (Fin k)) : Same v v := ⟨rfl,fun _ _ => rfl⟩
    cases t with
    | empty i =>
      exact store irr sym (self _) h size (by simp [nodes,charge]) (pool_empty (labels i))
    | leaf x i =>
      exact store irr sym (self _) h size (by simp [nodes,charge]) (pool_leaf (by simp) (labels i))
    | paint i l t =>
      rw [nodes] at room size
      obtain ⟨u,m,s,ok,le⟩ := ih (fits_paint.mp h) (by omega) (by omega)
      exact store irr sym (s.paint i l) (fits_paint.mpr ok) size (budget le)
        (pool_paint (labels i) (labels l) m)
    | link i l t =>
      rw [nodes] at room size
      obtain ⟨child,ne⟩ := fits_link.mp h
      obtain ⟨u,m,s,ok,le⟩ := ih child (by omega) (by omega)
      exact store irr sym (s.link i l) (fits_link.mpr ⟨ok,ne⟩) size (budget le)
        (pool_link (labels i) (labels l) m)
    | fork l r =>
      rw [nodes] at room size
      obtain ⟨a,ma,sa,ha,la⟩ := ih h.left (by omega) (by omega)
      obtain ⟨b,mb,sb,hb,lb⟩ := ih h.right (by omega) (by omega)
      have joint := Nat.add_le_add la lb
      rw [← Nat.add_mul] at joint
      exact store irr sym (sa.fork sb) (h.replace sa sb ha hb) size (budget joint)
        (pool_fork ma mb)

def find (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) :=
  best ((table d G k (horizon n)).filter (finalBit d G))

theorem found (e : find d G k = some t) :
    t.Presents d G ∧ (named t).length ≤ limit n k := by
  obtain ⟨m,p⟩ := List.mem_filter.mp (best_some e).1
  exact ⟨final_iff.mp p,by rw [named,encode_length]; exact (entry m).1⟩

theorem attain (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x)
    (h : t.Presents d G) :
    ∃ u, find d G k = some u ∧ u.nodes ≤ t.nodes * charge k := by
  have a : Fits d G (fun _ => false) t := ⟨h.1,fun x _ y _ => by simp [h.2.2]⟩
  have sz : t.verts.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨v,c,len,small⟩ := compress d h.1 sz
  obtain ⟨w,m,s,ok,le⟩ := simulate irr sym _ (a.copy c) small small
  have p : finalBit d G w = true := by
    rw [finalBit,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff,s.support,c.support]
    exact ⟨h.2.1,ok⟩
  have hit : w ∈ (table d G k (horizon n)).filter (finalBit d G) :=
    List.mem_filter.mpr ⟨m,p⟩
  obtain ⟨u,e,hu⟩ := best_le hit
  exact ⟨u,e,hu.trans (le.trans (Nat.mul_le_mul_right _ len))⟩

theorem exact_iff (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x) :
    (find d G k).isSome = true ↔ Admits d G k := by
  constructor
  · intro h
    cases e : find d G k with
    | none => simp [e] at h
    | some t => exact ⟨t,(found e).1⟩
  · rintro ⟨t,p⟩
    obtain ⟨u,e,_⟩ := attain irr sym p
    rw [e]; rfl

end HasseJump.Clique.Search.Saturated
