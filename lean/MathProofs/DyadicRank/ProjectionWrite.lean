import MathProofs.DyadicRank.ProjectionRam
import MathProofs.DyadicRank.ProjectionTree

/-! Compose writes in the order of the count directory. A continuation
can replace the entire array with any reader agreeing on the completed
interval. The word invariant concerns the actual writes before casting. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Finset
open Shared.Ram (Mem Change InRange IsResidue)
open BufferStack (peak)

def rawWord (a : Mem) (i : ℕ) := a[i]?.getD 0

def answerRect (I J : Type) [Fintype I] [Fintype J] (q z : ℕ)
    (read : ℕ → ℕ) (i : I) (j : J) : ZMod q :=
  (read (z+(Cache.index I J (i,j)).val) : ZMod q)

/-- Only run is the data computation. Both reference projections are
delayed so that constructing a Work never runs the reference solve. -/
structure Work where
  run : Mem → Mem × ℕ
  check : (ℕ → ℕ) → Prop
  price : Unit → ℕ

def Work.join (p q : Work) : Work where
  run a :=
    let b := p.run a
    let c := q.run b.1
    (c.1,b.2+c.2)
  check a := p.check a ∧ q.check a
  price _ := p.price () + q.price ()

def skipWork : Work := ⟨fun a => (a,0),fun _ => True,fun _ => 0⟩

def Runs (p : Work) (i j top : ℕ) (ok : ℕ → Prop) : Prop :=
  i ≤ j ∧ ∀ a : Mem, top ≤ a.size →
    Change i top a (p.run a).1 ∧
    InRange ok i j (p.run a).1 ∧
    (∀ read : ℕ → ℕ, (∀ k, i ≤ k → k < j → read k = rawWord (p.run a).1 k) → p.check read) ∧
    (p.run a).2 = p.price ()

theorem Runs.join {p q : Work} {i j k top : ℕ} {ok : ℕ → Prop}
    (hp : Runs p i j top ok) (hq : Runs q j k top ok) :
    Runs (p.join q) i k top ok := by
  refine ⟨hp.1.trans hq.1,?_⟩
  intro a ha
  obtain ⟨e,u,r,c⟩ := hp.2 a ha
  obtain ⟨f,v,s,d⟩ := hq.2 (p.run a).1 (by rw [e.size]; exact ha)
  have same (m : ℕ) (hm : m < j) :
      rawWord ((p.join q).run a).1 m = rawWord (p.run a).1 m :=
    congrArg (fun x : Option ℕ => x.getD 0) (f.same m (Or.inl hm))
  refine ⟨e.trans (f.widen hp.1 le_rfl),?_,?_,congrArg₂ Nat.add c d⟩
  · intro m hl hh
    by_cases hm : m < j
    · change ok (rawWord ((p.join q).run a).1 m)
      rw [same m hm]
      exact u m hl hm
    · exact v m (le_of_not_gt hm) hh
  · intro read hr
    exact ⟨r read (fun m hl hm => (hr m hl (hm.trans_le hq.1)).trans (same m hm)),
      s read (fun m hl hh => hr m (hp.1.trans hl) hh)⟩

/-- Both uses of a square close over the same packed bank. -/
def engines (n B q α : ℕ) : Shared.Engine × Shared.Ram.Driver :=
  let p := if q = 2 then Rank48.auxiliary (side n) else q
  let T := Shared.bank (Rank48.generate B p)
  let low := decide (q = 2)
  (fun _ => Shared.crop B p (B+α+1) low T,Shared.Ram.cropped B p (B+α+1) low T)

variable {n L d p r : ℕ} {xs ys vs : List (Fin n)} {h : Heap n} {N : Input n}

def oneWrite (E : Shared.Engine × Shared.Ram.Driver) (B q α : ℕ) (mem : Array (CellWord n))
    (a : Slice L xs) : Work :=
  let s := keys a.z.ids
  let k := bits (limit (Fin n))
  let M := viewCounts mem a
  let expected := fun (_ : Unit) => Shared.projectBlock E.1 B q (B+α+1) k s M
  ⟨Shared.Ram.projectOn E.2 B q (B+α+1) k a.base.val mem.size s M,
    fun read => answerRect xs.toFinset s q a.base.val read = (expected ()).1,
    fun _ => (expected ()).2⟩

theorem oneWrite_spec {cap : ℕ} (B q α : ℕ) (mem : Array (CellWord n)) (a : Slice L xs)
    (ho : a.base.val + retained a ≤ mem.size) (hs : peak (frames a) ≤ cap) :
    Runs (oneWrite (engines n B q α) B q α mem a) a.base.val (a.base.val+retained a)
      (mem.size+cap) (IsResidue (side n) B q) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro b hb
  let s := keys a.z.ids
  let t := B+α+1
  let k := bits (limit (Fin n))
  let w := oneWrite (engines n B q α) B q α mem a
  have h₁ : a.base.val+Fintype.card xs.toFinset*s.card ≤ mem.size := by
    rw [Fintype.card_coe]; exact ho
  have h₂ : peak (Shared.projectionPlan (Fintype.card xs.toFinset) s.card) ≤ cap := by
    rw [Fintype.card_coe]; exact hs
  obtain ⟨⟨u,e,f⟩,hraw,he⟩ := Shared.Ram.projectOn_spec (side n) B q t k a.base.val mem.size s
    (viewCounts mem a) b h₁ ((Nat.add_le_add_left h₂ mem.size).trans hb)
  have h₃ : a.base.val ≤ mem.size := (Nat.le_add_right _ _).trans ho
  have h₄ := h₁.trans (Nat.le_add_right mem.size cap)
  have hr : a.base.val+Shared.Ram.area xs.toFinset s ≤ a.base.val+retained a := by
    rw [Shared.Ram.area,Fintype.card_coe,Fintype.card_coe]
    exact le_rfl
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have hv := hraw ((hx.trans hn).trans (Nat.le_pow_clog (by decide : 1 < 2) n))
  rw [Fintype.card_coe] at hv
  refine ⟨(e.widen h₃ (Nat.add_le_add_left h₂ _)).trans (f.widen le_rfl h₄),hv,?_,
    congrArg Prod.snd he⟩
  intro read ec
  have er : answerRect xs.toFinset s q a.base.val read =
      Shared.Ram.residues xs.toFinset s q a.base.val (w.run b).1 := by
    funext i j
    have hi : (Cache.index xs.toFinset s (i,j)).val < Shared.Ram.area xs.toFinset s :=
      (Cache.index xs.toFinset s (i,j)).isLt
    exact congrArg (fun x : ℕ => (x : ZMod q))
      (ec (a.base.val+(Cache.index xs.toFinset s (i,j)).val) (Nat.le_add_right _ _) (by omega))
  exact er.trans (congrArg Prod.fst he)

theorem reference_write (B q α L start cap : ℕ) (mem : Array (CellWord n))
    (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r)
    (hs : start+(reference h p xs).counts.toList.length ≤ mem.size)
    (hl : start < 2^L) (hp : peak (frames (locate L start (reference h p xs))) ≤ cap) :
    Runs (oneWrite (engines n B q α) B q α mem (locate L start (reference h p xs)))
      start (start+(reference h p xs).counts.toList.length) (mem.size+cap)
      (IsResidue (side n) B q) := by
  let a := locate L start (reference h p xs)
  obtain ⟨_,he⟩ := frame_bound L start t hr
  have hv : a.base.val = start := narrow_ok _ _ hl
  have hw : retained a = (reference h p xs).counts.toList.length := he
  have hfit : a.base.val + retained a ≤ mem.size := by rw [hv,hw]; exact hs
  have hrun := oneWrite_spec B q α mem a hfit hp
  rw [hv,hw] at hrun
  exact hrun

end DyadicRank.Cache.Slots.Deferred.Direct
