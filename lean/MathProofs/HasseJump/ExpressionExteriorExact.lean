import MathProofs.HasseJump.ExpressionExteriorFork
import MathProofs.HasseJump.ExpressionExteriorLength
import MathProofs.HasseJump.ExpressionExteriorTable

/-! # Exact guided recognition, preserving the shortest length -/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Term Slots.Syntax
open Cuts.Numeric (Masks)
open Profiles (target)

variable {d : Bool} {p : Poset} {D : Masks} {k : ℕ}
  {t : Term (Fin p.code.N) (Fin k)} {f : Future (Fin k)}

theorem simulate (j : ℕ) (g : Guided (Listed D) t) (c : t.Context d (target d p))
    (h : Fits d (target d p) f t) (size : t.nodes ≤ horizon p.code.N) (room : t.nodes ≤ j) :
    ∃ u ∈ table d p D k j, Tracks (target d p) t u ∧ Fits d (target d p) f u ∧
      u.nodes ≤ t.nodes := by
  induction j generalizing t f with
  | zero => cases t <;> simp [nodes] at room
  | succ j ih =>
    have labels : ∀ i, i ∈ List.finRange k := by simp
    have root := g.root
    cases t with
    | empty i =>
      exact store c.outside root (.refl _) h size le_rfl (pool_empty (labels i))
    | leaf x i =>
      exact store c.outside root (.refl _) h size le_rfl (pool_leaf (by simp) (labels i))
    | paint i z t =>
      rw [nodes] at size room
      change Guided (Listed D) t at g
      obtain ⟨u,m,s,ok,le⟩ := ih g c.paint (fits_paint.mp h) (by omega) (by omega)
      exact store c.outside root (s.paint i z) (fits_paint.mpr ok) size
        (Nat.succ_le_succ le) (pool_paint (labels i) (labels z) m)
    | link i z t =>
      rw [nodes] at size room
      obtain ⟨child,ne⟩ := fits_link.mp h
      change Guided (Listed D) t at g
      obtain ⟨u,m,s,ok,le⟩ := ih g c.link child (by omega) (by omega)
      exact store c.outside root (s.link i z) (fits_link.mpr ⟨ok,ne⟩) size
        (Nat.succ_le_succ le) (pool_link (labels i) (labels z) m)
    | fork l r =>
      rw [nodes] at size room
      obtain ⟨a,ma,sa,ha,la⟩ := ih g.2.1 c.left h.left (by omega) (by omega)
      obtain ⟨b,mb,sb,hb,lb⟩ := ih g.2.2 c.right h.right (by omega) (by omega)
      exact store c.outside root (sa.fork sb h.valid) (replace_pair h sa sb ha hb) size
        (Nat.succ_le_succ (Nat.add_le_add la lb)) (pool_fork ma mb)

def find (d : Bool) (p : Poset) (D : Masks) (k : ℕ) :=
  best ((table d p D k (horizon p.code.N)).filter (finalBit d (target d p)))

theorem found (e : find d p D k = some t) :
    t.Presents d (target d p) ∧ Guided (Listed D) t ∧ (named t).length ≤ horizon p.code.N := by
  obtain ⟨m,b⟩ := List.mem_filter.mp (best_some e).1
  exact ⟨final_iff.mp b,(entry m).2,by rw [named,encode_length]; exact (entry m).1⟩

theorem attain (g : Guided (Listed D) t) (h : t.Presents d (target d p)) :
    ∃ u, find d p D k = some u ∧ u.nodes ≤ t.nodes := by
  have sz : t.verts.card ≤ p.code.N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨v,c,gv,le,small⟩ := compress d h.1 g sz
  have a : Fits d (target d p) (fun _ => false) t :=
    ⟨h.1,fun x _ y _ => by simp [h.2.2]⟩
  have full : ∀ x, x ∈ v.verts := by rw [c.support]; exact h.2.1
  have pres : v.Presents d (target d p) :=
    ⟨c.valid,full,fun x y => (c.arcs x (h.2.1 x) y (h.2.1 y)).trans (h.2.2 x y)⟩
  obtain ⟨w,m,s,ok,len⟩ := simulate _ gv pres.context (a.copy c) small small
  have pass : finalBit d (target d p) w = true := by
    rw [finalBit,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff,s.support]
    exact ⟨full,ok⟩
  have hit : w ∈ (table d p D k (horizon p.code.N)).filter (finalBit d (target d p)) :=
    List.mem_filter.mpr ⟨m,pass⟩
  obtain ⟨u,e,z⟩ := best_le hit
  exact ⟨u,e,z.trans (len.trans le)⟩

def AdmitsOn (d : Bool) (p : Poset) (D : Masks) (k : ℕ) :=
  ∃ t : Term (Fin p.code.N) (Fin k), Guided (Listed D) t ∧ t.Presents d (target d p)

theorem exact_iff : (find d p D k).isSome = true ↔ AdmitsOn d p D k := by
  constructor
  · intro h
    cases e : find d p D k with
    | none => simp [e] at h
    | some t => exact ⟨t,(found e).2.1,(found e).1⟩
  · rintro ⟨t,g,h⟩
    obtain ⟨u,e,_⟩ := attain g h
    rw [e]; rfl

end HasseJump.Clique.Search.Exterior
