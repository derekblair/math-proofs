import MathProofs.DyadicRank.StoredPassCode
import MathProofs.DyadicRank.StoredFastLoopAddresses
import MathProofs.DyadicRank.SlabWindow

/-! Interpret the program on one dirty bit array. The log is an
observation only. Neither the branch nor the next address depends
on this log, the bit count or the logical image. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow narrow_ok)

structure Frame where
  a : ℕ
  m : ℕ
  base : ℕ
  w : ℕ

def start (l : Frame) (s : Site) := l.base + l.w * word l.a l.m s
def limit (l : Frame) := l.base + l.w * total l.a l.m

def peek (l : Frame) (b : Bank) (s : Site) := (fetch l.w (start l s) b).1.val

structure Image (l : Frame) (h : Store) (b : Bank) : Prop where
  room : limit l ≤ b.size
  view : ∀ s, Fits l.a l.m s → peek l b s = h s

variable {l : Frame} {s : Site} {b : Bank} {h g : Store} {v : ℕ}

theorem put_image (hb : Image l h b) (hs : Fits l.a l.m s) (hv : v < 2^l.w) :
    let a := (put l.w (start l s) (narrow l.w v) b).1
    Window l.base (limit l) b a ∧ Image l (Function.update h s v) a := by
  have hu : start l s + l.w ≤ limit l := by
    unfold start limit
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (word_lt hs)) _
  obtain ⟨hw,he⟩ := store_spec (narrow l.w v) (hu.trans hb.room)
  refine ⟨hw.widen (Nat.le_add_right ..) hu,hb.room.trans_eq hw.size.symm,fun t ht => ?_⟩
  by_cases hts : t = s
  · subst t
    rw [Function.update_self]
    exact (congrArg Fin.val he).trans (narrow_ok _ _ hv)
  rw [Function.update_of_ne hts, ← hb.view t ht]
  have hne : word l.a l.m t ≠ word l.a l.m s := fun e => hts (word_inj ht hs e)
  refine congrArg Fin.val (hw.read (k := start l t) (w := l.w) ?_)
  unfold start
  rw [Nat.add_assoc,Nat.add_assoc,← Nat.mul_succ,← Nat.mul_succ]
  exact (lt_or_gt_of_ne hne).imp
    (fun h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (fun h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

variable {α : Type}

structure Reply (α : Type) where
  val : α
  bank : Bank
  probes : ℕ
  log : List Action

def execute (l : Frame) : Code α → Bank → Reply α
  | .done x, a => ⟨x,a,0,[]⟩
  | .read t k, a =>
    let z := fetch l.w (start l t) a
    let r := execute l (k z.1.val) a
    {r with probes := z.2 + r.probes, log := .rd t :: r.log}
  | .write t x k, a =>
    let z := put l.w (start l t) (narrow l.w x) a
    let r := execute l k z.1
    {r with probes := z.2 + r.probes, log := .wr t :: r.log}

theorem simulate {c : Code α} {x : α} {t : List Action}
    (hp : Steps l.w c h x g t) (hb : Image l h b) (ht : Safe l.a l.m t) :
    let r := execute l c b
    r.val = x ∧ r.log = t ∧ r.probes = l.w * t.length ∧
      Window l.base (limit l) b r.bank ∧ Image l g r.bank := by
  induction hp generalizing b with
  | stop => exact ⟨rfl,rfl,rfl,Window.refl ..,hb⟩
  | @get s k h x g t _ ih =>
    have he := hb.view s (ht _ List.mem_cons_self)
    unfold peek at he
    obtain ⟨hx,hl,hn,hw,hi⟩ := ih hb (fun _ h => ht _ (List.mem_cons_of_mem _ h))
    simp only [execute,he,fetch_probes,List.length_cons,Nat.mul_succ]
    exact ⟨hx,congrArg (List.cons _) hl,(congrArg (l.w + ·) hn).trans (Nat.add_comm ..),hw,hi⟩
  | put hv _ ih =>
    obtain ⟨hw,hi⟩ := put_image hb (ht _ List.mem_cons_self) hv
    obtain ⟨hx,hl,hn,hw',hi'⟩ := ih hi (fun _ h => ht _ (List.mem_cons_of_mem _ h))
    simp only [execute,put_probes,List.length_cons,Nat.mul_succ]
    exact ⟨hx,congrArg (List.cons _) hl,(congrArg (l.w + ·) hn).trans (Nat.add_comm ..),hw.trans hw',hi'⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
