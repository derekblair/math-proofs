import HasseProductRoute
import HasseWidthBuilder

/-! The fourteen original operations of finishWidth, including its
three products, three doublings, and five final empty-stack tests. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Packed
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Only size and base are read on entry. The grid, mask, core and
census remain in place underneath the unary computation. -/
def widthSeed (m n : ℕ) (rest : Store Reg) : Memory Reg
  | .size => block true n
  | .base => block true m
  | .core => plain (rest .core)
  | .counts => plain (rest .counts)
  | .grid => plain (rest .grid)
  | .mask => plain (rest .mask)
  | _ => []

theorem width_seed (u : Context) (G : ℕ) (test : ℕ → Bool) (m : ℕ) :
    unpack (widthSeed m u.n (scaled u G test m)) = scaled u G test m := by
  funext k
  cases k <;> simp only [unpack, widthSeed, expand_block, expand_plain] <;> rfl

private def extend {p q : Flow Reg} (r : Route p) (f : Memory Reg → Route q) :
    Route (.seq p q) := r.join (f r.finish)

private theorem extended {p q : Flow Reg} {r : Route p} {f : Memory Reg → Route q}
    {s : Memory Reg} (hr : r.Valid s) (hf : (f r.finish).Valid r.finish) :
    (extend r f).Valid s := hr.join hf

def widthRoute (m n : ℕ) (rest : Store Reg) : Route finishWidth :=
  let x := m*(n+1)
  extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend
    (extend (extend (copyRoute size a tmp n 0 (widthSeed m n rest))
      (pushRoute a n))
      (productRoute base save a b tmp m (n+1) 0))
      (copyRoute b c tmp x 0))
      (productRoute b save c d tmp x x 0))
      (productRoute d save b pw tmp (x*x) x 0))
      (twiceRoute pw aux tmp (x*x*x)))
      (twiceRoute pw aux tmp (2*(x*x*x))))
      (twiceRoute pw aux tmp (2*(2*(x*x*x)))))
      (dropRoute d (x*x)))
      (dropRoute c x))
      (dropRoute b x))
      (dropRoute a (n+1)))
      (dropRoute base m)

theorem width_route_ticks (m n : ℕ) (rest : Store Reg) :
    (widthRoute m n rest).ticks = finishCost m n := rfl

private theorem read_marks {s : Memory Reg} {k : Reg} {n : ℕ}
    (h : s k = block true n) : unpack s k = unary n := by
  rw [unpack, h, expand_block] <;> rfl

theorem width_route_valid (m n : ℕ) (rest : Store Reg) :
    (widthRoute m n rest).Valid (widthSeed m n rest) := by
  dsimp only [widthRoute]
  -- Check each interface on packed blocks. Never reduce a unary cube.
  refine extended (extended (extended (extended (extended (extended (extended
    (extended (extended (extended (extended (extended (extended ?_ ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact copy_valid (by decide) (read_marks rfl) rfl rfl
  · exact push_valid (read_marks rfl)
  · exact product_valid (by decide) (read_marks rfl) rfl (read_marks rfl) rfl rfl
  · exact copy_valid (by decide) (read_marks rfl) rfl rfl
  · exact product_valid (by decide) (read_marks rfl) rfl (read_marks rfl) rfl rfl
  · exact product_valid (by decide) (read_marks rfl) rfl (read_marks rfl) rfl rfl
  · exact twice_valid (by decide) (read_marks rfl) rfl rfl
  · exact twice_valid (by decide) (read_marks rfl) rfl rfl
  · exact twice_valid (by decide) (read_marks rfl) rfl rfl
  · exact drop_valid (read_marks rfl)
  · exact drop_valid (read_marks rfl)
  · exact drop_valid (read_marks rfl)
  · exact drop_valid (read_marks rfl)
  · exact drop_valid (read_marks rfl)

end HasseCounting.Stack.SampleSweep
