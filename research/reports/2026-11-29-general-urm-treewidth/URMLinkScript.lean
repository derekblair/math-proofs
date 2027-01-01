import URMLinkSeeds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly KeyBits KeyBits.Canon URMChoice URMTreewidth

/-- Local transitions specify ordered raw fields and groups of
literal or edge actions. There are no addresses in this input type. -/
inductive Script (b w n m : ℕ) where
  | leaf (us : List (Payload b)) (xs : List (Seed w n m))
  | one (child : Script b w n m) (us : List (Payload b)) (xs : List (List (Seed w n m)))
  | two (left right : Script b w n m) (us : List (Payload b))
      (xs : List (List (List (Seed w n m))))

variable {b w h n m t : ℕ}

def unary (xs : Entries w h n m) (groups : List (List (Seed w n m))) :=
  attach xs (groups.map fun row => row.map (startTask h))

def binary (xs ys : Entries w h n m) (groups : List (List (List (Seed w n m)))) :=
  attach xs (groups.map (unary ys))

def chargeEarlier (k : ℕ) (a : Output (Pool w h n m)) : Output (Pool w h n m) :=
  ⟨a.value,k+a.gates⟩

/-- One postorder traversal. The right child starts with the buffer
returned by the left child. Neither child's row addresses are shifted. -/
def assemble : Script b w n m → Buffer w h n m → Output (Pool w h n m)
  | .leaf us xs, s => node s us (xs.map (startTask h))
  | .one c us xs, s =>
    let a := assemble c s
    chargeEarlier a.gates (node a.value.buf us (unary a.value.rows xs))
  | .two l r us xs, s =>
    let a := assemble l s
    let d := assemble r a.value.buf
    chargeEarlier (a.gates+d.gates) (node d.value.buf us (binary a.value.rows d.value.rows xs))

variable {V : Type} [LinearOrder V] [Fintype V]

def labels (m : ℕ) (c : NiceTD V) (f : V → Fin (t+1)) :=
  (table (reference m c f)).map Prod.fst

/-- The reference producer of templates uses the unrestricted recurrence
only for branch data and order. Its own bit cost is still open. -/
def script (p : BitField (Sym2 V) w) (n m : ℕ) :
    NiceTD V → (V → Fin (t+1)) → Script (t+1) w n m
  | .leaf, f =>
    .leaf (rawInput m (schedule (unrestricted V) .leaf f))
      (fixedSeeds w n (m := m) [(key (initial (t+1)),0,1)])
  | .introV v c, f =>
    .one (script p n m c f) (rawInput m (schedule (unrestricted V) (.introV v c) f))
      ((labels m c f).map fun u => fixedSeeds w n (introduce (f v) u))
  | .forgetV v c, f =>
    let g := Program.restore (c.bag.erase v) f v
    .one (script p n m c g) (rawInput m (schedule (unrestricted V) (.forgetV v c) f))
      ((labels m c g).map fun u => fixedSeeds w n (forget (g v) u))
  | .introE u v c, f =>
    .one (script p n m c f) (rawInput m (schedule (unrestricted V) (.introE u v c) f))
      ((labels m c f).map (edgeSeeds n m (p.bits s(u,v)) (f u) (f v)))
  | .join l r, f =>
    .two (script p n m l f) (script p n m r f)
      (rawInput m (schedule (unrestricted V) (.join l r) f))
      ((labels m l f).map fun u =>
        (labels m r f).map fun v => fixedSeeds w n (Program.join u v))

theorem labels_eq (c : NiceTD V) (f : V → Fin (t+1)) (s : Book V n m) :
    (build c f s).rows.map Prod.fst = labels m c f :=
  (paired_keys (build_spec c f s).rows).trans (network_aligned m c f)

theorem unary_spec (h : ℕ) (p : BitField (Sym2 V) w)
    (c : NiceTD V) (f : V → Fin (t+1)) (s : Book V n m)
    (seeds : State (t+1) → List (Seed w n m)) (g : State (t+1) → Jobs (State (t+1)) V m)
    (step : ∀ k, (seeds k).map (startTask h) = tasks h n p (g k)) :
    unary (store h n p (stored (build c f s).rows)) ((labels m c f).map seeds) =
      tasks h n p (spread (build c f s).rows g) := by
  rw [unary,List.map_map]
  exact attach_spec h n p _ _ (labels_eq c f s) _ g step

theorem binary_spec (h : ℕ) (p : BitField (Sym2 V) w)
    (l r : NiceTD V) (f : V → Fin (t+1)) (s d : Book V n m) :
    binary (store h n p (stored (build l f s).rows)) (store h n p (stored (build r f d).rows))
        ((labels m l f).map fun u =>
          (labels m r f).map fun v => fixedSeeds w n (m := m) (Program.join u v)) =
      tasks h n p (spread (build l f s).rows fun u =>
        spread (build r f d).rows fun v => constants (Program.join u v)) := by
  rw [binary,List.map_map]
  apply attach_spec h n p _ _ (labels_eq l f s)
  intro u
  exact unary_spec h p r f d (fun v => fixedSeeds w n (Program.join u v))
    (fun v => constants (Program.join u v)) (fun v => fixed_tasks h n p (Program.join u v))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.labels_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.unary_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.binary_spec
