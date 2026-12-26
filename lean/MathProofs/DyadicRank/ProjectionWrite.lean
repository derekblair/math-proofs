import MathProofs.DyadicRank.ProjectionRam
import MathProofs.DyadicRank.ProjectionTree

/-! Compose writes in the order of the count directory. The postcondition
of each write must hold after any continuation which touches only later
answers and scratch. The read-only tape is separate from the writable
array, and the two engines share one coefficient bank. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Finset
open Shared.Ram (Mem Change)
open BufferStack (peak)

/-- Only run is the data computation. Both reference projections are
delayed so that constructing a Work never runs the reference solve. -/
structure Work where
  run : Mem → Mem × ℕ
  check : Mem → Prop
  price : Unit → ℕ

def Work.join (p q : Work) : Work where
  run a :=
    let b := p.run a
    let c := q.run b.1
    (c.1,b.2+c.2)
  check a := p.check a ∧ q.check a
  price _ := p.price () + q.price ()

def skipWork : Work := ⟨fun a => (a,0),fun _ => True,fun _ => 0⟩

def Runs (p : Work) (i j top : ℕ) : Prop :=
  i ≤ j ∧ ∀ a : Mem, top ≤ a.size →
    Change i top a (p.run a).1 ∧
    (∀ b, Change j top (p.run a).1 b → p.check b) ∧ (p.run a).2 = p.price ()

theorem Runs.join {p q : Work} {i j k top : ℕ} (hp : Runs p i j top) (hq : Runs q j k top) :
    Runs (p.join q) i k top := by
  refine ⟨hp.1.trans hq.1,?_⟩
  intro a ha
  obtain ⟨e,r,c⟩ := hp.2 a ha
  obtain ⟨f,s,d⟩ := hq.2 (p.run a).1 (by rw [e.size]; exact ha)
  exact ⟨e.trans (f.widen hp.1 le_rfl),fun b eb =>
    ⟨r b (f.trans (eb.widen hq.1 le_rfl)),s b eb⟩,congrArg₂ Nat.add c d⟩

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
  ⟨Shared.Ram.projectOn E.1 E.2 B q (B+α+1) k a.base.val mem.size s M,
    fun b => Shared.Ram.residues xs.toFinset s q a.base.val b = (expected ()).1,
    fun _ => (expected ()).2⟩

theorem oneWrite_spec (B q α : ℕ) (mem : Array (CellWord n)) (a : Slice L xs)
    (ho : a.base.val + retained a ≤ mem.size) (hs : peak (frames a) ≤ Shared.capacity n r) :
    Runs (oneWrite (engines n B q α) B q α mem a) a.base.val (a.base.val+retained a)
      (mem.size+Shared.capacity n r) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro b hb
  let s := keys a.z.ids
  let t := B+α+1
  let k := bits (limit (Fin n))
  let w := oneWrite (engines n B q α) B q α mem a
  have h₁ : a.base.val+Fintype.card xs.toFinset*s.card ≤ mem.size := by
    rw [Fintype.card_coe]; exact ho
  have h₂ : peak (Shared.projectionPlan (Fintype.card xs.toFinset) s.card) ≤ Shared.capacity n r := by
    rw [Fintype.card_coe]; exact hs
  obtain ⟨⟨u,e,f⟩,he⟩ := Shared.Ram.projectOn_spec (side n) B q t k a.base.val mem.size s
    (viewCounts mem a) b h₁ ((Nat.add_le_add_left h₂ mem.size).trans hb)
  have h₃ : a.base.val ≤ mem.size := (Nat.le_add_right _ _).trans ho
  have h₄ := h₁.trans (Nat.le_add_right mem.size (Shared.capacity n r))
  have hr : a.base.val+Shared.Ram.area xs.toFinset s ≤ a.base.val+retained a := by
    rw [Shared.Ram.area,Fintype.card_coe,Fintype.card_coe]
    exact le_rfl
  refine ⟨(e.widen h₃ (Nat.add_le_add_left h₂ _)).trans (f.widen le_rfl h₄),?_,
    congrArg Prod.snd he⟩
  intro c ec
  have er : Shared.Ram.residues xs.toFinset s q a.base.val c =
      Shared.Ram.residues xs.toFinset s q a.base.val (w.run b).1 :=
    Shared.Ram.residues_ready hr ec
  exact er.trans (congrArg Prod.fst he)

theorem reference_write (B q α L start : ℕ) (mem : Array (CellWord n))
    (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r)
    (hs : start+(reference h p xs).counts.toList.length ≤ mem.size)
    (hl : start < 2^L) :
    Runs (oneWrite (engines n B q α) B q α mem (locate L start (reference h p xs)))
      start (start+(reference h p xs).counts.toList.length) (mem.size+Shared.capacity n r) := by
  let a := locate L start (reference h p xs)
  obtain ⟨hp,he⟩ := frame_bound L start t hr
  have hv : a.base.val = start := narrow_ok _ _ hl
  have hw : retained a = (reference h p xs).counts.toList.length := he
  have hfit : a.base.val + retained a ≤ mem.size := by rw [hv,hw]; exact hs
  have hrun := oneWrite_spec B q α mem a hfit hp
  rw [hv,hw] at hrun
  exact hrun

end DyadicRank.Cache.Slots.Deferred.Direct
