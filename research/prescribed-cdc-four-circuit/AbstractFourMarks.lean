import Init

namespace FourMarkFiniteCertificate

/-- Rooted binary trees decorated at the leaves. -/
inductive Branch (Label : Type)
  | leaf (label : Label) : Branch Label
  | fork (left right : Branch Label) : Branch Label

variable {Label State : Type}

def summarize (leaf : Label → State) (fork : State → State → State) :
    Branch Label → State
  | .leaf a => leaf a
  | .fork a b => fork (summarize leaf fork a) (summarize leaf fork b)

/-- A permitted state is in the finite table, or its color profile is
already full and may be discarded. -/
def Permitted (table full : State → Prop) (s : State) := table s ∨ full s

theorem arbitrary_depth
    (leaf : Label → State) (fork : State → State → State)
    (table full : State → Prop)
    (leaves : ∀ i : Label, table (leaf i))
    (closed : ∀ a b : State, table a → table b →
        Permitted table full (fork a b))
    (full_left : ∀ a b : State, full a → full (fork a b))
    (full_right : ∀ a b : State, full b → full (fork a b))
    (T : Branch Label) :
    Permitted table full (summarize leaf fork T) := by
  induction T with
  | leaf i => exact Or.inl (leaves i)
  | fork a b ha hb =>
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact closed _ _ ha hb
      · exact Or.inr (full_right _ _ hb)
    · exact Or.inr (full_left _ _ ha)

/-- The final pair check on a closed finite family handles arbitrary
tree sizes. Compatibility when one side is full uses nonemptiness
of the other subtree's color profile. -/
theorem glued_arbitrary_depth
    (leaf : Label → State) (fork : State → State → State)
    (table full raw : State → Prop) (robust good : State → State → Prop)
    (leaves : ∀ i : Label, table (leaf i))
    (closed : ∀ a b : State, table a → table b → Permitted table full (fork a b))
    (full_left : ∀ a b : State, full a → full (fork a b))
    (full_right : ∀ a b : State, full b → full (fork a b))
    (raw_leaves : ∀ i : Label, raw (leaf i))
    (raw_fork : ∀ a b : State, raw a → raw b → raw (fork a b))
    (safe_table : ∀ a b : State, table a → table b → robust a b → good a b)
    (safe_full_left : ∀ a b : State, full a → raw b → good a b)
    (safe_full_right : ∀ a b : State, raw a → full b → good a b)
    (T U : Branch Label)
    (h : robust (summarize leaf fork T) (summarize leaf fork U)) :
    good (summarize leaf fork T) (summarize leaf fork U) := by
  have raw_tree (W : Branch Label) : raw (summarize leaf fork W) := by
    induction W with
    | leaf i => exact raw_leaves i
    | fork a b ha hb => exact raw_fork _ _ ha hb
  have hT := arbitrary_depth leaf fork table full leaves closed full_left full_right T
  have hU := arbitrary_depth leaf fork table full leaves closed full_left full_right U
  rcases hT with hT | hT
  · rcases hU with hU | hU
    · exact safe_table _ _ hT hU h
    · exact safe_full_right _ _ (raw_tree T) hU
  · exact safe_full_left _ _ hT (raw_tree U)

#print axioms arbitrary_depth
#print axioms glued_arbitrary_depth

end FourMarkFiniteCertificate
