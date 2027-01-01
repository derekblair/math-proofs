import MathProofs.HasseJump.BagLeafTraceBracket

/-! # Polynomial time for sparse load-word compression -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Profile

def prune (w : List ℕ) :=
  let p := (Profile.choices w).getD 0 (0,0)
  if (Profile.choices w).length = 0 then w else shorten w p.1 p.2

theorem prune_ok (w : List ℕ) :
    (prune w).length ≤ w.length ∧ Below (prune w) w := by
  unfold prune
  cases e : Profile.choices w with
  | nil => exact ⟨le_rfl,.refl _⟩
  | cons p ps =>
    obtain ⟨i,j⟩ := p
    have m : (i,j) ∈ Profile.choices w := by rw [e]; exact List.mem_cons_self
    have r := shorten_spec (choice_iff.mp m)
    exact ⟨r.2.le,r.1.2⟩

theorem fold_prune (L w : List ℕ) :
    L.foldl (fun z _ => prune z) w = reduceAux L.length w := by
  induction L generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,reduceAux]
    unfold prune
    cases e : Profile.choices w with
    | nil =>
      suffices ∀ j, reduceAux j w = w from this _
      intro j
      cases j <;> simp [reduceAux,e]
    | cons p ps => cases p; rfl

theorem fold_ok (L w : List ℕ) :
    (L.foldl (fun z _ => prune z) w).length ≤ w.length ∧
      Below (L.foldl (fun z _ => prune z) w) w := by
  induction L generalizing w with
  | nil => exact ⟨le_rfl,.refl _⟩
  | cons x xs ih =>
    obtain ⟨len,ok⟩ := ih (prune w)
    exact ⟨len.trans (prune_ok w).1,ok.trans (prune_ok w).2⟩

theorem fold_size (L w : List ℕ) :
    csize (L.foldl (fun z _ => prune z) w) ≤ csize w * (csize w+1) + csize w + 1 := by
  obtain ⟨len,ok⟩ := fold_ok L w
  have small := len.trans (length_le_csize w)
  have bound := ok.cap (k := csize w) (fun x hx => by
    have le := csize_le_of_mem hx
    rw [csize_nat] at le
    omega)
  have p := sum_map_le_of_mem (v := csize) (B := csize w+1)
    (fun x m => by rw [csize_nat]; exact Nat.add_le_add_right (bound x m) _)
  rw [csize_list]
  exact Nat.add_le_add_right (Nat.add_le_add (p.trans (Nat.mul_le_mul_right _ small)) small) _

variable {M : CostModel}

theorem pts_prune : PTS M prune := by
  have p := PTS.getD' (pts_choices (M := M)) (PTS.const 0) (0,0)
  exact PTS.ite (PTS.eq' (PTS.length' pts_choices) (PTS.const 0)).1 PTS.ident
    (pts_shorten PTS.ident p.fst' p.snd')

theorem pts_reduce : PTS M Profile.reduce := by
  have op : PTS M fun q : Unit × List ℕ × ℕ => prune q.2.1 := PTS.snd.fst'.comp pts_prune
  have bound : PolyIn (fun w : List ℕ => csize w * (csize w+1) + csize w + 1) csize :=
    ((PolyIn.self.mul (PolyIn.self.add (PolyIn.const 1))).add PolyIn.self).add (PolyIn.const 1)
  exact (pts_foldl_gen op (PTS.const ()) PTS.ident PTS.ident bound
    (fun w j _ => fold_size (w.take j) w)).of_eq fun w => (fold_prune w w).symm

variable {X : Type} [Code X] {a r i : X → ℕ} {w : X → List ℕ}

theorem pts_encode (p : PTS M a) (q : PTS M r) (u : PTS M i) :
    PTS M fun x => Slack.encode (a x) (r x) (i x) :=
  PTS.ite (PTS.le' u p).1 u (u.sub (q.sub (((PTS.const 2).mul p).add (PTS.const 1))))

theorem pts_decode (p : PTS M a) (q : PTS M r) (u : PTS M i) :
    PTS M fun x => Slack.decode (a x) (r x) (i x) :=
  PTS.ite (PTS.le' u p).1 u (u.add (q.sub (((PTS.const 2).mul p).add (PTS.const 1))))

theorem pts_compress (p : PTS M a) (q : PTS M r) (v : PTS M w) :
    PTS M fun x => Slack.compress (a x) (r x) (w x) :=
  PTS.map₂ (F := fun x => Slack.decode (a x) (r x))
    ((PTS.map₂ (F := fun x => Slack.encode (a x) (r x)) v
      (pts_encode (pts_up p) (pts_up q) PTS.snd)).comp pts_reduce)
    (pts_decode (pts_up p) (pts_up q) PTS.snd)

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
