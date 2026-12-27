import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk048 : List (Fin 1291) := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489]
theorem keyChunk048_pass : keyChunk048.all keyCheck=true := by decide
#print axioms keyChunk048_pass
end Stencil90
