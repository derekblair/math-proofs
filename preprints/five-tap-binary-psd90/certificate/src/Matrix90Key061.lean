import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk061 : List (Fin 1291) := [610, 611, 612, 613, 614, 615, 616, 617, 618, 619]
theorem keyChunk061_pass : keyChunk061.all keyCheck=true := by decide
#print axioms keyChunk061_pass
end Stencil90
