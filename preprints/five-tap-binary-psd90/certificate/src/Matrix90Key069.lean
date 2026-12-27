import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk069 : List (Fin 1291) := [690, 691, 692, 693, 694, 695, 696, 697, 698, 699]
theorem keyChunk069_pass : keyChunk069.all keyCheck=true := by decide
#print axioms keyChunk069_pass
end Stencil90
