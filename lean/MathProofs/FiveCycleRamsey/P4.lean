import MathProofs.FiveCycleRamsey.Radius

namespace C5Radius
variable {V : Type*} (G : SimpleGraph V)

def Tri (v : V) : Prop := ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
def Busy (v : V) : Prop := ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b

theorem triangle_neighbors (h : NoP4 G) {u v w x : V}
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) (ux : G.Adj u x) :
    x = v ∨ x = w := by
  by_cases e : x = v
  · exact Or.inl e
  by_cases f : x = w
  · exact Or.inr f
  exact (h x u v w ux.symm uv vw e f uw.ne).elim

theorem tri_edge_share (h : NoP4 G) {u v : V} (uv : G.Adj u v) (t : Tri G u) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  obtain ⟨a, b, ua, ub, ab⟩ := t
  rcases triangle_neighbors G h ua ub ab uv with e | e
  · subst v
    exact ⟨b, ub, ab⟩
  · subst v
    exact ⟨a, ua, ab.symm⟩

theorem busy_pair_tri (h : NoP4 G) {u v : V} (uv : G.Adj u v)
    (bu : Busy G u) (bv : Busy G v) : Tri G u := by
  have others {x y : V} (xy : G.Adj x y) (bx : Busy G x) :
      ∃ z, G.Adj x z ∧ z ≠ y := by
    obtain ⟨a, b, xa, xb, ab⟩ := bx
    by_cases e : a = y
    · exact ⟨b, xb, fun f => ab (e.trans f.symm)⟩
    · exact ⟨a, xa, e⟩
  obtain ⟨a, ua, av⟩ := others uv bu
  obtain ⟨b, vb, bu⟩ := others uv.symm bv
  by_cases e : a = b
  · subst b
    exact ⟨v, a, uv, ua, vb⟩
  exact (h a u v b ua.symm uv vb av e bu.symm).elim

theorem not_busy_unique {u v w : V} (h : ¬ Busy G u) (uv : G.Adj u v)
    (uw : G.Adj u w) : v = w := by
  by_contra H
  exact h ⟨v, w, uv, uw, H⟩

section
variable [LinearOrder V]
def Earlier (u : V) : Prop := ∃ v, G.Adj u v ∧ v < u
def Later (u : V) : Prop := ∃ v, G.Adj u v ∧ u < v
def BusyNbr (u : V) : Prop := ∃ v, G.Adj u v ∧ Busy G v

noncomputable def colorP4 (u : V) : Nat := by
  classical
  exact if Tri G u then if Earlier G u then if Later G u then 1 else 2 else 0
    else if Busy G u then 1 else if BusyNbr G u then 0 else if Earlier G u then 1 else 0

theorem colorP4_lt (u : V) : colorP4 G u < 3 := by
  classical
  unfold colorP4
  split_ifs <;> decide

theorem colorP4_lt_two (nt : ∀ u, ¬ Tri G u) (u : V) : colorP4 G u < 2 := by
  classical
  simp only [colorP4, nt u, ite_false]
  split_ifs <;> decide

theorem colorP4_proper (h : NoP4 G) {u v : V} (uv : G.Adj u v) :
    colorP4 G u ≠ colorP4 G v := by
  classical
  suffices aux : ∀ {u v}, G.Adj u v → u < v → colorP4 G u ≠ colorP4 G v by
    rcases lt_or_gt_of_ne uv.ne with q | q
    · exact aux uv q
    · exact (aux uv.symm q).symm
  intro u v uv lt
  have euv : Earlier G v := ⟨u, uv.symm, lt⟩
  have luv : Later G u := ⟨v, uv, lt⟩
  by_cases tu : Tri G u
  · obtain ⟨w, uw, vw⟩ := tri_edge_share G h uv tu
    have tv : Tri G v := ⟨u, w, uv.symm, vw, uw⟩
    by_cases e : Earlier G u
    · obtain ⟨a, ua, au⟩ := e
      have e : Earlier G u := ⟨a, ua, au⟩
      have aw : a = w := (triangle_neighbors G h uv uw vw ua).resolve_left
        (fun q => (not_lt_of_ge lt.le) (q ▸ au))
      have lv : ¬ Later G v := by
        rintro ⟨b, vb, hb⟩
        rcases triangle_neighbors G h uv.symm vw uw vb with q | q
        · exact lt_asymm lt (q ▸ hb)
        · exact not_lt_of_ge ((aw ▸ au).trans lt).le (q ▸ hb)
      simp [colorP4, tu, tv, e, luv, euv, lv]
    · simp [colorP4, tu, tv, e, euv]
      split <;> decide
  · have tv : ¬ Tri G v := by
      intro tv
      obtain ⟨w, vw, uw⟩ := tri_edge_share G h uv.symm tv
      exact tu ⟨v, w, uv, uw, vw⟩
    by_cases bu : Busy G u
    · have bv : ¬ Busy G v := fun bv => tu (busy_pair_tri G h uv bu bv)
      have B : BusyNbr G v := ⟨u, uv.symm, bu⟩
      simp [colorP4, tu, tv, bu, bv, B]
    · by_cases bv : Busy G v
      · have B : BusyNbr G u := ⟨v, uv, bv⟩
        simp [colorP4, tu, tv, bu, bv, B]
      · have U : ¬ BusyNbr G u := by
          rintro ⟨w, uw, bw⟩
          exact bv ((not_busy_unique G bu uv uw).symm ▸ bw)
        have W : ¬ BusyNbr G v := by
          rintro ⟨w, vw, bw⟩
          exact bu ((not_busy_unique G bv uv.symm vw).symm ▸ bw)
        have E : ¬ Earlier G u := by
          rintro ⟨w, uw, wu⟩
          exact lt_asymm lt ((not_busy_unique G bu uv uw).symm ▸ wu)
        simp [colorP4, tu, tv, bu, bv, U, W, E, euv]

end
end C5Radius
