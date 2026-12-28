import URMOfferWord

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer

structure Delivery where
  all : List (List Bool)
  left : List (List Bool)
  right : List (List Bool)
  rest : List Bool
  work : ℕ

/-- Forward the actual unread suffix to the next phase. Only the
two Boolean selectors change between phases. The outer list spines
and the countdown registers are grouped interfaces. -/
def block (d : ℕ) (l r : Bool) (next : List Bool → Delivery) :
    ℕ → List Bool → Delivery
  | 0, s =>
    let t := next s
    {t with work := t.work+1}
  | n+1, s =>
    let u := word d s
    let t := block d l r next n u.rest
    ⟨u.main::t.all,if l then u.first::t.left else t.left,
      if r then u.second::t.right else t.right,t.rest,t.work+u.work+1⟩

theorem block_eq {d : ℕ} (l r : Bool) (next : List Bool → Delivery)
    (xs : List (Bus d)) (s : List Bool) :
    let t := next s
    let us := xs.map List.ofFn
    block d l r next xs.length (xs.flatMap List.ofFn ++ s) =
      ⟨us ++ t.all,if l then us ++ t.left else t.left,
        if r then us ++ t.right else t.right,t.rest,t.work+xs.length*(25*d+5)+1⟩ := by
  induction xs with
  | nil => cases l <;> cases r <;> simp [block]
  | cons x xs ih =>
    cases l <;> cases r <;>
      simp only [List.length_cons,List.flatMap_cons,List.append_assoc,block,word_eq,ih,
        List.map_cons,List.cons_append,Bool.false_eq_true,if_false,if_true,Nat.succ_mul] <;>
      congr 1 <;> omega

/-- Bag, new pin (insertion only), old left pins and old right
pins. The density list gets every word in the original order. -/
def route (b skip m j d : ℕ) (bits : List Bool) : Delivery :=
  block d true true
    (block d false false
      (block d true false
        (block d false true (fun s => ⟨[],[],[],s,0⟩) j) m) skip) b bits

theorem route_eq {d : ℕ} (a e x y : List (Bus d)) (s : List Bool) :
    route a.length e.length x.length y.length d
      (a.flatMap List.ofFn ++ (e.flatMap List.ofFn ++
        (x.flatMap List.ofFn ++ (y.flatMap List.ofFn ++ s)))) =
      ⟨(a ++ (e ++ (x ++ y))).map List.ofFn,(a ++ x).map List.ofFn,
        (a ++ y).map List.ofFn,s,fee (a.length+e.length+x.length+y.length) d⟩ := by
  simp only [route,block_eq,List.map_append,List.append_nil,
    Bool.false_eq_true,if_false,if_true,fee,Nat.add_mul]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.block_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.route_eq
