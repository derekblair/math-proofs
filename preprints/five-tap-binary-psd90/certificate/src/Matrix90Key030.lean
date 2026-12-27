import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk030 : List (Fin 1291) := [300, 301, 302, 303, 304, 305, 306, 307, 308, 309]
theorem keyChunk030_pass : keyChunk030.all keyCheck=true := by decide
#print axioms keyChunk030_pass
end Stencil90
