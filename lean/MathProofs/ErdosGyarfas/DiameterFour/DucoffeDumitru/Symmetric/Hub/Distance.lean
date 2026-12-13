import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Endpoints

/-!
# Diameter witnesses in a graph padded with isolated vertices

The diameter condition is used only on the support. Two incident vertices must
have intersecting radius-two balls. At a terminal node, simple path prefixes
can shrink the possible neighbourhoods before testing the two balls.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub

open SimpleGraph Completion

variable {V W : Type*}

def Near (G : SimpleGraph V) (a b : V) : Prop :=
  a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b

def Local (G : SimpleGraph V) : Prop :=
  ∀ a x b y, G.Adj a x → G.Adj b y → ∃ m, Near G a m ∧ Near G b m

theorem Near.map {G : SimpleGraph V} {H : SimpleGraph W} {a b : V}
    (h : Near G a b) (f : G →g H) : Near H (f a) (f b) := by
  rcases h with rfl | he | ⟨c,hc,hb⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (f.map_rel he))
  · exact Or.inr (Or.inr ⟨f c, f.map_rel hc, f.map_rel hb⟩)

theorem Local.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (h : Local G)
    (e : H ≃g G) : Local H := by
  intro a x b y ha hb
  obtain ⟨m,hm,hm'⟩ := h _ _ _ _ (e.map_rel_iff.mpr ha) (e.map_rel_iff.mpr hb)
  exact ⟨e.symm m, by simpa using hm.map e.symm.toHom, by simpa using hm'.map e.symm.toHom⟩

theorem Local.pad {G : SimpleGraph V} (h : Local G) (f : V ↪ W) : Local (G.map f) := by
  intro a x b y ha hb
  obtain ⟨u,v,hu,rfl,rfl⟩ := (map_adj f G a x).mp ha
  obtain ⟨w,z,hw,rfl,rfl⟩ := (map_adj f G b y).mp hb
  obtain ⟨m,hm,hm'⟩ := h _ _ _ _ hu hw
  let e := (SimpleGraph.Embedding.map f G).toHom
  exact ⟨f m, hm.map e, hm'.map e⟩

variable {n P A S D : ℕ} {G : SimpleGraph (Fin n)}

theorem local_of_diam (h : DiamLE G 4) : Local G := by
  have near {a b : Fin n} (hab : G.dist a b ≤ 2) : Near G a b := by
    rcases (show G.dist a b = 0 ∨ G.dist a b = 1 ∨ G.dist a b = 2 by omega) with e | e | e
    · exact Or.inl ((h.1 a b).dist_eq_zero_iff.mp e)
    · exact Or.inr (Or.inl (dist_eq_one_iff_adj.mp e))
    obtain ⟨c,hc,he⟩ := exists_parent h.1 a (v := b) (by omega)
    exact Or.inr (Or.inr ⟨c,dist_eq_one_iff_adj.mp (by omega),hc⟩)
  intro a _ b _ _ _
  obtain ⟨m,ha,hb⟩ := exists_mid h.1 (h.2 a b)
  exact ⟨m,near ha,near hb⟩

private theorem in_ball (hI : Inv G P A S) {u m : Fin n}
    (h : Near G u m) : tb (ball2 n P A S u) m = true := by
  have hb : Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u) < 2 ^ n :=
    lt_of_tb_false n fun k hk => by
      rw [tb_lor, tb_one_shiftLeft, poss_lt k hk]
      simp; omega
  unfold ball2
  rw [tb_lor, tb_lor]
  rcases h with rfl | he | ⟨c,hu,hc⟩
  · rw [tb_one_shiftLeft]; simp
  · rw [poss_sound hI he]; simp
  · have hcb : tb (Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u)) c = true := by
      rw [tb_lor, poss_sound hI hu]; simp
    rw [tb_unionPoss n _ hb c m hcb (poss_sound hI hc)]
    simp

/-- One row and the three blocks of simple prefixes starting there. -/
abbrev Block := ℕ × ℕ × ℕ × ℕ

noncomputable def blocked (n P : ℕ) (b : Block) : ℕ :=
  Nat.lor (packed n P b.1 2 b.2.1) (Nat.lor (packed n P b.1 6 b.2.2.1)
    (packed n P b.1 14 b.2.2.2))

/-- Only the outgoing row is needed. This mask is local to the terminal test. -/
noncomputable def restrict (n P A : ℕ) (bs : List Block) : ℕ :=
  List.rec (motive := fun _ => ℕ) A (fun b _ r =>
    Nat.lor r (Nat.shiftLeft (Nat.land (blocked n P b) (fullM n)) (Nat.mul n b.1))) bs

theorem restrict_inv [DecidableRel G.Adj] (hG : Candidate D G) (hI : Inv G P A S)
    (bs : List Block) : Inv G P (restrict n P A bs) S := by
  induction bs with
  | nil => exact hI
  | cons b bs ih =>
    refine ⟨hI.pos, ?_, hI.symm, hI.sat⟩
    intro u v h
    change tb (Nat.lor (restrict n P A bs)
      ((Nat.land (blocked n P b) (fullM n)) <<< (n * b.1))) (n * u + v) = true at h
    rw [tb_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih.neg u v h
    rw [tb_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff,
      ← tb_eq, tb_land, Bool.and_eq_true, tb_fullM, decide_eq_true_iff] at h
    have he := idx_inj h.2.2 v.isLt (Nat.add_sub_of_le h.1)
    have hh := h.2.1
    rw [he.2, blocked, he.1, tb_lor, tb_lor, Bool.or_eq_true, Bool.or_eq_true] at hh
    rcases hh with h' | h' | h'
    · exact packed_excludes hG hI (by decide) h'
    · exact packed_excludes hG hI (by decide) h'
    · exact packed_excludes hG hI (by decide) h'

noncomputable def distant (n P A S u x v y : ℕ) (bs : List Block) : Bool :=
  let B := restrict n P A bs
  (Nat.blt u n && Nat.blt x n && Nat.blt v n && Nat.blt y n && pb n P u x && pb n P v y) &&
    Nat.beq (Nat.land (ball2 n P B S u) (ball2 n P B S v)) 0

theorem distant_sound [DecidableRel G.Adj] (hG : Candidate D G) (hl : Local G)
    (hI : Inv G P A S) {u x v y : ℕ} {bs : List Block}
    (h : distant n P A S u x v y bs = true) : False := by
  simp only [distant, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hu,hx⟩,hv⟩,hy⟩,he⟩,hf⟩,hz⟩ := h
  obtain ⟨m,hm,hm'⟩ := hl _ _ _ _ (hI.pos ⟨u,hu⟩ ⟨x,hx⟩ he) (hI.pos ⟨v,hv⟩ ⟨y,hy⟩ hf)
  have hJ := restrict_inv hG hI bs
  have h0 := congrArg (fun z => tb z m) hz
  simp only [tb_land, tb_zero, show tb (ball2 n P (restrict n P A bs) S u) m = true from
    in_ball hJ hm, show tb (ball2 n P (restrict n P A bs) S v) m = true from in_ball hJ hm'] at h0
  contradiction

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub
