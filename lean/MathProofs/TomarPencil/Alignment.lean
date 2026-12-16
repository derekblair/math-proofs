import MathProofs.TomarPencil.Parallel

/-! If two marked triples are collinear in their respective affine
columns, pair coverage forces all four to be parallel. A violation
really rejects the search, with a single uncovered pair as witness. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable {S : T.Skeleton} {U V W X Y : Finset P} {a b c d : P}

theorem same_remainder {α : Type*} [DecidableEq α] {r s t u : α}
    (eq : ({r,s} : Finset α) = {t,u}) (_n : t ≠ u) :
    (r = t ∧ s = u) ∨ (r = u ∧ s = t) := by
  have i : r ∈ ({t,u} : Finset α) := by rw [← eq]; simp
  have j : s ∈ ({t,u} : Finset α) := by rw [← eq]; simp
  have k : t ∈ ({r,s} : Finset α) := by rw [eq]; simp
  have l : u ∈ ({r,s} : Finset α) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at i j k l
  grind

theorem Live.third (h : S.Live) (A : T.Subarray S.extra Y) (Q : S.Quad U V W X)
    (i : S.Straight Y W c) (j : S.Straight Y X d) : ∃ a, S.Straight Y U a := by
  by_contra n
  obtain ⟨a,ha,f⟩ := crooked A Q.u n
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (show 1 < S.axisPts.card by rw [S.axis_card]; decide) a
  obtain ⟨m,hm⟩ := any_block Q.v hb
  obtain ⟨t,u,tu,e⟩ := rest_dirs ha hb ne.symm
  have two (k : ℕ) (hk : k ≤ 2) :
      (k + S.weight Y m + cost c t + cost d u) % 3 = 0 ∨
      (k + S.weight Y m + cost c u + cost d t) % 3 = 0 := by
    obtain ⟨l,hl,eq⟩ := f k hk
    obtain ⟨v,w,_,rem,s,hs,r,hr,g⟩ := h.extend_pair A Q ha hb ne.symm hl hm
    have hv : v ∈ S.axisPts := (mem_sdiff.mp (show v ∈ S.axisPts \ {a,b} by rw [rem]; simp)).1
    have hw : w ∈ S.axisPts := (mem_sdiff.mp (show w ∈ S.axisPts \ {a,b} by rw [rem]; simp)).1
    have p := i.mod_three A Q.w hv hs
    have q := j.mod_three A Q.x hw hr
    have z : (k + S.weight Y m + cost c v + cost d w) % 3 = 0 := by omega
    rcases same_remainder (rem.symm.trans e) tu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl z
    exact Or.inr z
  have z := two 0 (by decide)
  have s := two 1 (by decide)
  have t := two 2 (by decide)
  omega

theorem Live.common (h : S.Live) (A : T.Subarray S.extra Y) (Q : S.Quad U V W X)
    (i : S.Straight Y U a) (j : S.Straight Y V b) (k : S.Straight Y W c)
    (t : S.Straight Y X d) : a = b := by
  obtain ⟨ha,l,hl,p⟩ := i
  obtain ⟨hb,m,hm,q⟩ := j
  by_contra n
  obtain ⟨u,v,uv,e,r,hr,s,hs,g⟩ := h.extend_pair A Q ha hb n hl hm
  have hu := mem_sdiff.mp (show u ∈ S.axisPts \ {a,b} by rw [e]; simp)
  have hv := mem_sdiff.mp (show v ∈ S.axisPts \ {a,b} by rw [e]; simp)
  have z := k.mod_three A Q.w hu.1 hr
  have w := t.mod_three A Q.x hv.1 hs
  have co := cost_le c u
  have dt := cost_le d v
  have cu : c = u := by
    by_contra nn
    rw [show cost c u = 1 by simp [cost,nn]] at z
    omega
  have dv : d = v := by
    by_contra nn
    rw [show cost d v = 1 by simp [cost,nn]] at w
    omega
  subst c
  subst d
  obtain ⟨l',hl'⟩ := any_block Q.u hb
  obtain ⟨m',hm'⟩ := any_block Q.v ha
  have z₁ := Straight.mod_three (show S.Straight Y U a from ⟨ha,l,hl,p⟩) A Q.u hb hl'
  have z₂ := Straight.mod_three (show S.Straight Y V b from ⟨hb,m,hm,q⟩) A Q.v ha hm'
  rw [show cost a b = 1 by simp [cost,n]] at z₁
  rw [show cost b a = 1 by simp [cost,Ne.symm n]] at z₂
  obtain ⟨i,j,_,e',r',hr',s',hs',g'⟩ := h.extend_pair A Q hb ha (Ne.symm n) hl' hm'
  rw [show ({b,a} : Finset P) = {a,b} by ext; simp [or_comm]] at e'
  rcases same_remainder (e'.symm.trans e) uv with ⟨i₁,i₂⟩|⟨i₁,i₂⟩
  · subst i; subst j
    have v₁ := k.mod_three A Q.w hu.1 hr'
    have v₂ := t.mod_three A Q.x hv.1 hs'
    simp [cost] at v₁ v₂
    omega
  subst i; subst j
  have v₁ := k.mod_three A Q.w hv.1 hr'
  have v₂ := t.mod_three A Q.x hu.1 hs'
  simp [cost,uv,uv.symm] at v₁ v₂
  omega

/-- Two aligned columns force all the marked triples onto one common
direction of the block design. -/
def Rigid (S : T.Skeleton) (Y : Finset P) : Prop :=
  ∀ U ∈ S.cols, ∀ V ∈ S.cols, U ≠ V → ∀ a b, S.Straight Y U a → S.Straight Y V b →
    ∀ W ∈ S.cols, S.Straight Y W a

theorem Live.rigid (h : S.Live) (A : T.Subarray S.extra Y) : S.Rigid Y := by
  intro U u V v n a b i j
  obtain ⟨W,X,Q⟩ := quad_of_pair u v n
  obtain ⟨c,k⟩ := h.third A Q.exchange i j
  obtain ⟨d,t⟩ := h.third A Q.exchange.flip i j
  have ab := h.common A Q i j k t
  have ac := h.common A (show S.Quad U W V X from
    ⟨u,Q.w,v,Q.x,Q.uw,n,Q.ux, Q.vw.symm,Q.wx,Q.vx⟩) i k j t
  have ad := h.common A (show S.Quad U X V W from
    ⟨u,Q.x,v,Q.w,Q.ux,n,Q.uw,Q.vx.symm,Q.wx.symm,Q.vw⟩) i t j k
  subst b
  subst c
  subst d
  intro Z z
  rw [Q.covers,mem_insert,mem_insert,mem_insert,mem_singleton] at z
  rcases z with rfl|rfl|rfl|rfl <;> assumption

theorem reject_misaligned (A : T.Subarray S.extra Y) (n : ¬ S.Rigid Y) : S.Rejected :=
  Classical.byContradiction fun h => n ((live_of_not_rejected h).rigid A)

end TomarPencil.TD.Skeleton
