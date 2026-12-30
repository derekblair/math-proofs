import MathProofs.HasseJump.DagPalette

/-! # Recovering each profile from the full matrix and a local frame

The frame restricts endpoints only. A path used by a mask may leave
the cut and return. The limit bounds unary intermediate values even
when the block generator is called on an arbitrary numerical request.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Binary (Word)
open Orientation (Frame Displays)

abbrev Config := PosetCode × ℕ × ℕ

def digit (lim v : ℕ) (b : Bool) := min lim (b.toNat + 2*v)

def readBits (lim : ℕ) (w : Word) := w.reverse.foldl (digit lim) 0

theorem readBits_eq (lim : ℕ) (w : Word) (small : Binary.value w ≤ lim) :
    readBits lim w = Binary.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Binary.value] at small
    unfold readBits at ih ⊢
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ih (by omega),digit,min_eq_right small,Binary.value]

def contacts (e : Config) (us : Frame) (x : ℕ) (back : Bool) : Word :=
  (List.range e.2.1).map fun i => us.any fun u =>
    decide (u.2 = i) && (bif back then entry (rowsOf e.1.lt) u.1 x
      else entry (rowsOf e.1.lt) x u.1)

def name (e : Config) (us : Frame) (b : ℕ) (a : ℕ × ℕ) :=
  pack e.2.1 a.2 (readBits e.2.2 (contacts e us a.1 false ++ contacts e us a.1 true)) b

def decorate (e : Config) (b : ℕ) (us : Frame) : Frame :=
  us.map fun a => (a.1,name e us b a)

variable {k : ℕ} {P : PosetCode} {t : Term (Fin P.N) (Fin k)} {us : Frame}

def config (P : PosetCode) (k : ℕ) : Config := (P,k,4^k)

theorem contacts_eq (h : Displays Fin.val t us) (x : Fin P.N) (b : Bool) :
    contacts (config P k) us x.val b =
      mask ((t.verts.filter fun z => (bif b then P.lt z x else P.lt x z) = true).image t.color) := by
  dsimp only [contacts,mask,config]
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  refine List.map_congr_left fun i _ => Bool.eq_iff_iff.mpr ?_
  have direction (z : Fin P.N) :
      (bif b then entry (rowsOf P.lt) z.val x.val else entry (rowsOf P.lt) x.val z.val) = true ↔
      (bif b then P.lt z x else P.lt x z) = true := by
    rw [entry_rowsOf P z.isLt x.isLt,entry_rowsOf P x.isLt z.isLt] <;> rfl
  rw [Function.comp_apply,List.any_eq_true,decide_eq_true_eq,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,test⟩
    obtain ⟨z,hz,rfl⟩ := h.origin a ha
    rw [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at test
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,(direction z).mp test.2⟩,test.1⟩
  · rintro ⟨z,hz,eq⟩
    obtain ⟨m,rel⟩ := Finset.mem_filter.mp hz
    refine ⟨_,h.has z m,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]
    exact ⟨eq,(direction z).mpr rel⟩

theorem name_eq (h : Displays Fin.val t us) (x : Fin P.N) (b : Option Bool) :
    name (config P k) us (tag b) (x.val,(t.color x).val) =
      code (b,Dag.profile P.rel t x) := by
  rw [name,contacts_eq (P := P) h,contacts_eq (P := P) h]
  change pack k (t.color x).val (readBits (4^k) (bits (Dag.profile P.rel t x))) (tag b) = _
  rw [readBits_eq _ _ (bits_lt _).le] <;> rfl

theorem decorate_eq {w : Term (Fin P.N) (Dag.Label (Fin k))} {b : Bool}
    (h : Displays Fin.val t us) (ok : Dag.Compiled P.rel t b w) :
    Displays code w (decorate (config P k) (1+b.toNat) us) := by
  refine h.transform (u := w) code (name (config P k) us (1+b.toNat)) ok.support ?_
  intro x hx
  rw [ok.colors x hx]
  exact (name_eq (P := P) h x (some b)).symm

end HasseJump.Clique.Slots.Syntax.Shortcut
