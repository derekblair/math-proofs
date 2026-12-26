import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk091 : List (Fin 1291) := [910, 911, 912, 913, 914, 915, 916, 917, 918, 919]
theorem keyChunk091_pass : keyChunk091.all keyCheck=true := by decide
#print axioms keyChunk091_pass
end Stencil90
