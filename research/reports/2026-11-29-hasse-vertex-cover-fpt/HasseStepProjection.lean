import HasseStepTranscript

/-! A run-length encoding of a pointwise observation of compiled steps.
The certificate must supply a linked log between the given configurations.
Its expansion must give one observation per edge, in the original order. -/
namespace HasseCounting.Stack.Replay.Projection

variable {K L E : Type}

abbrev Blocks (E : Type) := List (ℕ × E)

def decode (bs : Blocks E) : List E :=
  bs.flatMap fun b => List.replicate b.1 b.2

def ticks (bs : Blocks E) := (bs.map Prod.fst).sum

theorem decode_length (bs : Blocks E) : (decode bs).length = ticks bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decode, List.flatMap_cons, List.length_append, List.length_replicate,
      ticks, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

/-- Read a single event without expanding the preceding runs. -/
def lookup : Blocks E → ℕ → Option E
  | [], _ => none
  | (n,e) :: bs, i => if i < n then some e else lookup bs (i-n)

theorem lookup_eq (bs : Blocks E) (i : ℕ) :
    lookup bs i = (decode bs)[i]? := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨n, e⟩ := b
    change lookup ((n,e) :: bs) i = (List.replicate n e ++ decode bs)[i]?
    rw [lookup]
    by_cases lt : i < n
    · rw [ite_eq_left lt, List.getElem?_append_left (by simpa using lt),
        List.getElem?_eq_getElem (by simpa using lt), List.getElem_replicate]
    · rw [ite_eq_right lt, List.getElem?_append_right (by simpa using not_lt.mp lt),
        List.length_replicate, ih]

variable [DecidableEq K] {P : Program K L} {see : Edge K L → E}
variable {c d z : Config K L} {xs ys : Blocks E}

def Represents (P : Program K L) (see : Edge K L → E)
    (c : Config K L) (xs : Blocks E) (d : Config K L) : Prop :=
  ∃ es, Linked P c es d ∧ es.map see = decode xs

theorem Represents.append (left : Represents P see c xs d)
    (right : Represents P see d ys z) : Represents P see c (xs ++ ys) z := by
  obtain ⟨es, links, eq⟩ := left
  obtain ⟨fs, more, rest⟩ := right
  refine ⟨es ++ fs, links.append more, ?_⟩
  rw [List.map_append, eq, rest]
  simp only [decode, List.flatMap_append]

/-- Between compressed spans, issue every instruction and save each event. -/
def singles (P : Program K L) (see : Edge K L → E)
    (n : ℕ) (i : Option L) (v : Cells K) : Blocks E :=
  (scan P recordEdge n [] i v).1.reverse.map fun e => (1, see e)

theorem singles_spec {i j : Option L} {v : Cells K} {t : Store K} {n : ℕ}
    (tr : Trace P i (store v) j t n) (see : Edge K L → E) :
    Represents P see (cfg i (store v)) (singles P see n i v) (cfg j t) ∧
      (singles P see n i v).length = n := by
  obtain ⟨es, links, len, eq⟩ := scan_log tr v rfl
  rw [singles, eq, List.append_nil, List.reverse_reverse]
  refine ⟨⟨es, links, ?_⟩, (List.length_map ..).trans len⟩
  suffices ∀ l : List (Edge K L), l.map see = decode (l.map fun e => (1, see e)) from this es
  intro l
  induction l with
  | nil => rfl
  | cons e l ih => exact congrArg (see e :: ·) ih

end HasseCounting.Stack.Replay.Projection
