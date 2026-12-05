module

public import K4D9H7.Chk

/-! K4D9H7.ChkS — gluing checked subtrees (over-cap split of large (7,0) trees; native, Neon review pending). -/

@[expose] public section
namespace K4D9H7

theorem chk_split_of (g : List Nat) (nd : Nat) (lo hi : List Nat) (u : Fin 7) (c : Nat) (l r : NT) (lo2 hiL loR : List Nat)
    (hp : prop nd lo hi = lo2) (h1 : hi.set u.val (c - 1) = hiL) (h2 : lo2.set u.val c = loR)
    (hl : chk g nd lo2 hiL l = true) (hr : chk g nd loR hi r = true) : chk g nd lo hi (.split u c l r) = true := by
  subst hp h1 h2; simp only [chk, hl, hr, Bool.and_self]

theorem chk_top (g : List Nat) (t : NT) (cap : List Nat) (hc : capL g = cap)
    (h : chk g (needF g) [0, 0, 0, 0, 0, 0, 0] cap t = true) : chk g (needF g) (List.replicate 7 0) (capL g) t = true := by
  subst hc; exact h

end K4D9H7
end
