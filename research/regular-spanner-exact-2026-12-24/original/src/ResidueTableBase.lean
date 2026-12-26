import ResidueFast
namespace ResidueTable
abbrev Quad := ℕ×ℕ×ℕ×ℕ
abbrev CertRecord := Quad×List (ResidueFast.Key×ℤ)
def valid (R : CertRecord) : Bool :=
  match R with | ((d,p,m,ρ),I) => ResidueFast.check d p m ρ I
end ResidueTable
