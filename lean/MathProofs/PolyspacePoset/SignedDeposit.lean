import MathProofs.PolyspacePoset.SignedVisit

/-! A completed interval and the running sum are two
delimited residues. Re-evaluate the enabled bit from the
request, then perform a single multiply-add if enabled. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

structure DeliveryAt (D : Sample → Type) where
  order : Sample
  node : Signed order
  safe : node.safe
  total : D order
  interval : D order

abbrev Delivery := DeliveryAt (fun s => Word (precision s.n))

def Delivery.input (d : Delivery) :=
  wordFields d.total ++ (wordFields d.interval ++ d.node.tape)

def Delivery.output (d : Delivery) := bits (d.node.deposit d.total d.interval)

theorem delivery_short : ShortTape (fun i : Delivery => i.order.n) Delivery.input := by
  have a := (Poly.const 3).mul digits_at_precision
  refine ⟨_,a.add (a.add signed_size),?_⟩
  intro d
  have b (w : Word (precision d.order.n)) : (wordFields w).length ≤ 3*digits (precision d.order.n) :=
    (field_bits_size (bits w)).trans (by rw [bits_length])
  rw [Delivery.input,List.length_append,List.length_append]
  exact Nat.add_le_add (b _) (Nat.add_le_add (b _) (Signed.size d.safe))

theorem signed_enabled {X : Type} {W : Scope X} {s : X → Sample} {p : ∀ i, Signed (s i)}
    (h : SignedRows W p) : Knows W (fun i => enabled (p i).form) := by
  have e : Edges W (fun i => lessKey (s i)) := by
    intro Y V f a u v l r
    exact (read_any (h.flags.pull a)
      (((l.sub (.const _ 1)).mul (h.size.pull a)).add (r.sub (.const _ 1)))).test
  apply (Edges.allow (r := fun i => lessKey (s i)) e h.core h.sites h.doors).iff
  intro i
  rw [allowed_at (less_key _)]
  rfl

theorem deposit_device :
    Service (fun i : Delivery => i.order.n) Delivery.input (fun i => i.output.map Mark.bit) := by
  apply service_of_fields delivery_short
  intro h
  let m := field_size (fun i : Delivery => i.order.n) Delivery.input
  obtain ⟨a,h⟩ := read_residue (x := fun d : Delivery => d.total) m.precision h
  obtain ⟨v,h⟩ := read_residue (x := fun d : Delivery => d.interval) m.precision h
  have r := signed_rows (p := fun d : Delivery => d.node) m h
  have j := join_marked (n := fun i : Delivery => precision i.order.n) (x := fun i => i.node.term.coeff)
    (z := fun d : Delivery => d.total)
    (y := fun d : Delivery => d.interval) m.precision r.coeff a v
  apply (Makes.printIf (signed_enabled r) j a).eq
  intro i
  cases e : enabled i.node.form <;> simp [Delivery.output,Signed.deposit,e]

end PolyspacePoset.Store.Physical.Builder
