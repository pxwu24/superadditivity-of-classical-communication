import FiveQubit.FinalLiftInvariant
import FiveQubit.FinalCertificate

/-! An alternative set of concrete verification conditions.
The moment term commutes with the sector projectors unconditionally.
Only the contraction term needs a separate symmetry check. -/

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.Final.Weyl
open Gates (Site)
open Tensor (W5 W4 H5 splitCompressed)
open Sectors (proj)
open FinalCertificate (Data Checks BlockChecks target witness)

set_option maxRecDepth 2500

theorem covered {n : ℕ} {a b : Site} {U : Matrix H5 (Fin n) ℂ}
    (h : U * Uᴴ = proj a b) : proj a b * U = U := by
  have he : (proj a b * U - U) * Uᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Sectors.orthogonal, ite_eq_left rfl, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc, he, Matrix.zero_mul, sub_self]

theorem restrict_to_sector {n : ℕ} {a b : Site} {U : Matrix H5 (Fin n) ℂ}
    (h : U * Uᴴ = proj a b) (A : Sectors.Mat) (ha : A * proj a b = proj a b * A) :
    A * U = U * (Uᴴ * A * U) := by
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, h, ← ha, Matrix.mul_assoc, covered h]

theorem moment_restriction {n : ℕ} {a b : Site} {U : Matrix H5 (Fin n) ℂ}
    (h : U * Uᴴ = proj a b) : M * U = U * (Uᴴ * M * U) :=
  restrict_to_sector h M (sector_commutes a b)

def contraction (d : Data) : Sectors.Mat :=
  Dual.adj (splitCompressed W5 W4) (witness d.factors)

theorem checks_of_compressions (d : Data)
    (cover : ∀ s, d.U s * (d.U s)ᴴ = proj s.1 s.2)
    (comm : ∀ a b : Site, contraction d * proj a b = proj a b * contraction d)
    (block : ∀ s, (d.block s).A = (d.U s)ᴴ * target d.factors * d.U s)
    (tests : ∀ s, BlockChecks (d.block s)) : Checks d := by
  refine ⟨cover, ?_, tests⟩
  intro s
  rw [block]
  apply restrict_to_sector (cover s)
  change (M + contraction d) * _ = _ * (M + contraction d)
  rw [Matrix.add_mul, Matrix.mul_add, sector_commutes, comm]

end FiveQubit.Final.Weyl

#print axioms FiveQubit.Final.Weyl.moment_restriction
#print axioms FiveQubit.Final.Weyl.checks_of_compressions
