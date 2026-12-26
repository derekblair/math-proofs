import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk032 : List (Fin 1291) := [320, 321, 322, 323, 324, 325, 326, 327, 328, 329]
theorem keyChunk032_pass : keyChunk032.all keyCheck=true := by decide
#print axioms keyChunk032_pass
end Stencil90
