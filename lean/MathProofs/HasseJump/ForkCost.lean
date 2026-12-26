import MathProofs.HasseJump.ResidualCost
import MathProofs.HasseJump.Universe

/-! # One separator search, including the cost of unary padding -/
namespace HasseJump.Frontier
open HasseTreedepth Param Residual
variable {α : Type} [Code α] {M : CostModel}

def trialPorts (xs : List ℕ) (g : List (List Bool)) (k : ℕ) (d w : List ℕ)
    (p : Pattern ℕ) :=
  cutList (terminals xs (w.toFinset \ p.2.toFinset)) (sinkList w p.1) (k+1)
    (network xs (fun x y => entry g x y) k d.toFinset)

def forkSplit (xs : List ℕ) (g : List (List Bool)) (k : ℕ) (d b : List ℕ) :=
  let w := markList xs k d b
  chooseSplit g k d w (screened w) (trialPorts xs g k d w)

theorem forkSplit_eq (xs : List ℕ) (g : List (List Bool)) (k : ℕ) (d b : List ℕ)
    (nd : xs.Nodup) (hd : d.Nodup) (hb : b.Nodup) (sub : b ⊆ xs) :
    decodePair (forkSplit xs g k d b) =
      terminalCut xs (fun x y => entry g x y) k d.toFinset (marks xs k d.toFinset b.toFinset) := by
  let W := marks xs k d.toFinset b.toFinset
  have eq : (markList xs k d b).toFinset = W := by
    rw [markList_eq xs k d b hb]
    ext x
    simp only [listing,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,W]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rcases Finset.mem_union.mp h with m|m
    · exact sub (List.mem_toFinset.mp m)
    · exact (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp m))).1
  have order : listing xs (markList xs k d b).toFinset = markList xs k d b := by
    rw [eq,markList_eq xs k d b hb]
  simp only [forkSplit]
  rw [chooseSplit_terminalCut xs g k d (markList xs k d b) hd (nd.filter _) order (trialPorts xs g k d (markList xs k d b)) (fun p => cutList_eq _ _ _ _),eq]

theorem pts_forkSplit {J : α → ℕ} {L D B : α → List ℕ} {G : α → List (List Bool)} {K N : α → ℕ}
    (l : PTS M L) (g : PTS M G) (k : PTS M K) (d : PTS M D) (b : PTS M B)
    (bound : ∀ a, (markList (L a) (K a) (D a) (B a)).length ≤ J a)
    (n : PTS M N) (pad : ∀ a, 3^(J a) ≤ N a) :
    PTS M fun i => forkSplit (L i) (G i) (K i) (D i) (B i) := by
  have w := pts_markList l k d b
  exact pts_chooseSplit g k d w (pts_screenedMarks l k d b bound n pad)
    (run := fun i => trialPorts (L i) (G i) (K i) (D i) (markList (L i) (K i) (D i) (B i)))
    (pts_cutList (pts_terminals (pts_up l) (pts_up w) PTS.snd.snd')
      (pts_sinkList (pts_up w) PTS.snd.fst') ((pts_up k).add (PTS.const 1))
      (pts_up (pts_network l d g k)))

/-- Unary padding by a computed power. Both the base and the exponent may
depend on the input. This covers ternary patterns and the state universe. -/
abbrev PowerPad (B E : α → ℕ) := {q : α × ℕ // (B q.1)^(E q.1) ≤ q.2}
instance {B E : α → ℕ} : Code (PowerPad B E) := Code.via Subtype.val Subtype.val_injective

theorem unpadPower {β : Type} [Code β] {B E : α → ℕ} {f : α → β}
    (b : PTS M B) (e : PTS M E) (hf : PTS M fun q : PowerPad B E => f q.1.1) :
    ∃ t, M.Runs f t ∧ PolyIn t (fun a => (B a)^(E a) + csize a) := by
  let A := fun a => (B a,E a)
  obtain ⟨ta,ra,pa⟩ := (b.pair e).1
  obtain ⟨tp,g,pg,rp,bp⟩ := runs_powF (M := M)
  obtain ⟨ti,ri⟩ := M.ident (α := α)
  obtain ⟨tf,rf,pf⟩ := hf.1
  let pack : α → PowerPad B E := fun a =>
    ⟨(a,powF (B a) (E a)),by simp [powF_eq]⟩
  have r := M.recode (M.pair ri (M.comp ra rp)) (g := pack) fun _ => rfl
  have run := M.comp r rf
  refine ⟨_,run,?_⟩
  let S := fun a => (B a)^(E a) + csize a
  have s : PolyIn S S := PolyIn.self
  have c : PolyIn (fun a : α => csize a) S := s.mono fun _ => Nat.le_add_left _ _
  have ba := PolyIn.comp (f := fun a : α => a) b.2 c
  have ea := PolyIn.comp (f := fun a : α => a) e.2 c
  have arg : PolyIn (fun a => (B a)^(E a) + B a + E a) S := by
    refine ((s.add ba).add ea).mono fun a => ?_
    simp only [S,csize_nat]
    omega
  have pow : PolyIn (fun a => tp (A a)) S :=
    PolyIn.comp (f := fun a => (B a)^(E a) + B a + E a)
      (s := g) (τ := id) pg arg |>.mono fun a => bp (A a)
  have size : PolyIn (fun a => csize (pack a)) S := by
    refine (s.add (PolyIn.const 2)).mono fun a => ?_
    change csize (a,powF (B a) (E a)) ≤ S a + 2
    simp only [S,csize_prod,csize_nat,powF_eq]
    omega
  exact ((PolyIn.const ti).add ((PolyIn.comp (f := fun a : α => a) pa c).add pow)).add
    (PolyIn.comp (f := pack) pf size)

abbrev Padded (K : α → ℕ) := PowerPad (fun _ => 3) (fun a => 4*K a+1)

theorem unpad {β : Type} [Code β] {K : α → ℕ} {f : α → β}
    (k : PTS M K) (hf : PTS M fun q : Padded K => f q.1.1) :
    ∃ t, M.Runs f t ∧ PolyIn t (fun a => 3^(4*K a+1) + csize a) :=
  unpadPower (f := f) (PTS.const 3) (((PTS.const 4).mul k).add (PTS.const 1)) hf

theorem forkSplit_time {L D B : α → List ℕ} {G : α → List (List Bool)} {K : α → ℕ}
    (l : PTS M L) (g : PTS M G) (k : PTS M K) (d : PTS M D) (b : PTS M B)
    (bound : ∀ a, (markList (L a) (K a) (D a) (B a)).length ≤ 4*K a+1) :
    ∃ t, M.Runs (fun i => forkSplit (L i) (G i) (K i) (D i) (B i)) t ∧
      PolyIn t (fun a => 3^(4*K a+1) + csize a) := by
  apply unpad k
  have v : PTS M fun q : Padded K => q.1 := PTS.ident.recode fun _ => rfl
  exact pts_forkSplit (J := fun q : Padded K => 4*K q.1.1+1) (v.fst'.comp l) (v.fst'.comp g) (v.fst'.comp k)
    (v.fst'.comp d) (v.fst'.comp b) (fun q => bound q.1.1) v.snd' (fun q => q.2)

abbrev ForkInput := {q : ℕ × List ℕ × List (List Bool) × List ℕ × List ℕ //
  q.2.1.Nodup ∧ q.2.2.2.2.length ≤ 4*q.1}

instance : Code ForkInput := Code.via Subtype.val Subtype.val_injective

theorem markList_limit (xs : List ℕ) (k : ℕ) (d b : List ℕ) {j : ℕ}
    (nd : xs.Nodup) (small : b.length ≤ j) (room : 4*k+1 ≤ j) :
    (markList xs k d b).length ≤ j := by
  let f := listing xs (d.toFinset \ b.toFinset)
  let u := b ++ f.take (4*k+1-b.length)
  change (listing xs u.toFinset).length ≤ _
  rw [← List.toFinset_card_of_nodup (show (listing xs u.toFinset).Nodup from nd.filter _)]
  have sub : (listing xs u.toFinset).toFinset ⊆ u.toFinset := fun _ h =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  apply ((Finset.card_le_card sub).trans (List.toFinset_card_le u)).trans
  simp only [u,List.length_append,List.length_take]
  omega

theorem marks_bound (xs : List ℕ) (k : ℕ) (d b : List ℕ)
    (nd : xs.Nodup) (small : b.length ≤ 4*k) :
    (markList xs k d b).length ≤ 4*k+1 :=
  markList_limit xs k d b nd (Nat.le_succ_of_le small) le_rfl

def runFork (q : ForkInput) :=
  forkSplit q.val.2.1 q.val.2.2.1 q.val.1 q.val.2.2.2.1 q.val.2.2.2.2

theorem runFork_time (M : CostModel) :
    ∃ t, M.Runs runFork t ∧ PolyIn t (fun q => 3^(4*q.val.1+1) + csize q) := by
  have v : PTS M fun q : ForkInput => q.val :=
    (PTS.ident (M := M)).recode (g := fun q : ForkInput => q.val) fun _ => rfl
  exact forkSplit_time v.snd'.fst' v.snd'.snd'.fst' v.fst' v.snd'.snd'.snd'.fst'
    v.snd'.snd'.snd'.snd' (fun q => marks_bound _ _ _ _ q.property.1 q.property.2)

end HasseJump.Frontier
