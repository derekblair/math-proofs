import MathProofs.HasseJump.ExpressionProbeCost
import MathProofs.HasseJump.SlotSyntaxBounds

/-! # Paying for both dimensions of an expression table

Build the two powers separately. Each factor is at most the product,
including at zero vertices or zero colours.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax

variable {A B : Type} [Code A] [Code B] {M : CostModel} {s b e : A → ℕ}

private theorem power_time (size : ∀ a, csize a ≤ s a) (base : PTS M b) (exp : PTS M e)
    (lim : ∀ a, b a ^ e a ≤ s a) : Within M s fun a => b a ^ e a := by
  have input : PolyIn (fun a : A => csize a) s := PolyIn.self.mono size
  have power : PolyIn (fun a => b a ^ e a) s := PolyIn.self.mono lim
  have left : PolyIn b s := (PolyIn.comp (f := id) base.2 input).mono fun _ => by simp
  have right : PolyIn e s := (PolyIn.comp (f := id) exp.2 input).mono fun _ => by simp
  obtain ⟨u,prep,pu⟩ := (base.pair exp).1
  obtain ⟨t,g,pg,run,le⟩ := runs_powF (M := M)
  have clock : PolyIn (fun a => t (b a,e a)) s :=
    (PolyIn.comp (f := fun a => b a ^ e a + b a + e a) (s := g) (τ := id) pg
      ((power.add left).add right)).mono fun a => le (b a,e a)
  refine ⟨⟨_,M.of_eq (M.comp prep run) (fun a => (powF_eq (b a) (e a)).symm),
    (PolyIn.comp (f := id) pu input).add clock⟩,?_⟩
  exact (power.add (PolyIn.const 1)).mono fun a => (csize_nat _).le

abbrev Pad (N K : A → ℕ) := {q : A × ℕ // capacity (N q.1) (K q.1) ≤ q.2}

instance padCode {N K : A → ℕ} : Code (Pad N K) := Code.via Subtype.val Subtype.val_injective

variable {N K : A → ℕ}

theorem unpad {f : A → B} (n : PTS M N) (k : PTS M K)
    (work : PTS M fun q : Pad N K => f q.val.1) :
    Within M (fun x => capacity (N x) (K x) + csize x) f := by
  let r := fun x => capacity (N x) (K x) + csize x
  have size (x : A) : csize x ≤ r x := Nat.le_add_left _ _
  have l := power_time size (k.add (PTS.const 1)) n fun x =>
    (Nat.le_mul_of_pos_right _ (show 0 < 2^(K x*K x) from Nat.pow_pos (by decide))).trans
      (Nat.le_add_right _ _)
  have u := power_time size (PTS.const 2) (k.mul k) fun x =>
    (Nat.le_mul_of_pos_left _ (show 0 < (K x+1)^(N x) from Nat.pow_pos (Nat.succ_pos _))).trans
      (Nat.le_add_right _ _)
  have product : Within M r (fun x => capacity (N x) (K x)) :=
    (l.pair u).post (PTS.fst.mul PTS.snd)
  let padded : A → Pad N K := fun x => ⟨(x,capacity (N x) (K x)),le_rfl⟩
  have start := (Within.of_pts (PTS.ident (M := M)) size).pair product
  obtain ⟨t,h,le⟩ := start.1
  have ready : Within M r padded :=
    ⟨⟨t,M.recode h (fun _ => rfl),le⟩,start.2⟩
  exact ready.post work

theorem pts_padded (d : Bool) {P : A → PosetCode} (p : PTS M P) (k : PTS M K) :
    PTS M fun q : Pad (fun x => (P x).N) K => probe d (P q.val.1) (K q.val.1) := by
  have v : PTS M fun q : Pad (fun x => (P x).N) K => q.val := PTS.ident.recode fun _ => rfl
  exact pts_probe d (v.fst'.comp p) (v.fst'.comp k)
    (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _))

theorem probe_time (d : Bool) {P : A → PosetCode} (p : PTS M P) (k : PTS M K) :
    Within M (fun x => capacity (P x).N (K x) + csize x) (fun x => probe d (P x) (K x)) :=
  unpad (p.comp pts_N) k (pts_padded d p k)

end HasseJump.Clique.Search.Coded
