import WordEndpoints
import PhysicalHolevo
import TensorLabelMinimum

/-! Absorbing real nonnegative Kraus weights into their matrices and
dressing the family by the physical read-and-rotate operation yields a
normalized channel for every block length. -/
namespace QECShor.FlagTensor
open Matrix Finset QECShor.WordKraus QECPaper QECVerification
open scoped Matrix ComplexOrder Kronecker
noncomputable section
variable {I O K Z : Type} [Fintype I] [Fintype O] [Fintype K] [Fintype Z]
  [DecidableEq I] [DecidableEq O] [DecidableEq Z]

def absorb (w : K → ℝ) (V : K → Matrix O I ℂ) (k : K) : Matrix O I ℂ := Real.sqrt (w k) • V k

theorem absorb_operator (w : K → ℝ) (V : K → Matrix O I ℂ) (h : ∀ k,0≤w k) (k : K) (x : Sq I) :
    absorb w V k * x * (absorb w V k)ᴴ = w k • (V k*x*(V k)ᴴ) := by
  simp only [absorb,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul, ← sq,Real.sq_sqrt (h k)]

theorem absorb_complete (w : K → ℝ) (V : K → Matrix O I ℂ) (h : ∀ k,0≤w k)
    (hc : ∑ k, w k • ((V k)ᴴ * V k)=1) : ∑ k,(absorb w V k)ᴴ*absorb w V k=1 := by
  simpa only [absorb,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul, ← sq,fun k => Real.sq_sqrt (h k)] using hc

theorem flags_complete : ∑ z : Z, (readFlag (D:=I) z)ᴴ * readFlag z = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha : a=b <;> by_cases hi : i=j <;>
    simp_all [readFlag,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      ite_and,apply_ite,ite_mul,mul_ite,eq_comm]

theorem readFlag_single (z : Z) (x : Sq (Z×I)) :
    readFlag z*x*(readFlag z)ᴴ = x.submatrix (fun i => (z,i)) (fun i => (z,i)) := by
  ext i j
  simp [readFlag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.submatrix_apply,ite_and,apply_ite,ite_mul,mul_ite]

def flagFamily (U : Z → unitary (Sq O)) (V : K → Matrix O I ℂ) (r : Z×K) :=
  dressed (fun z => (U z:Sq O)) V r.1 r.2

theorem dress_complete (U : Z → unitary (Sq O)) (V : K → Matrix O I ℂ)
    (hc : ∑ k,(V k)ᴴ*V k=1) : ∑ r,(flagFamily U V r)ᴴ*flagFamily U V r=1 := by
  have h (z : Z) (k : K) :
      (flagFamily U V (z,k))ᴴ * flagFamily U V (z,k) = (readFlag z)ᴴ*((V k)ᴴ*V k)*readFlag z := by
    simp only [flagFamily,dressed,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hu : (U z).valᴴ * (U z).val = 1 := Unitary.coe_star_mul_self (U z)
    rw [← Matrix.mul_assoc (U z).valᴴ, hu, Matrix.one_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum,hc,Matrix.mul_one]
  exact flags_complete

theorem dress_formula (U : Z → unitary (Sq O)) (V : K → Matrix O I ℂ) (x : Sq (Z×I)) :
    ∑ r, flagFamily U V r * x * (flagFamily U V r)ᴴ =
      ∑ z, (U z:Sq O) * (∑ k, V k * x.submatrix (fun i => (z,i)) (fun i => (z,i)) * (V k)ᴴ) * (U z:Sq O)ᴴ := by
  rw [Fintype.sum_prod_type]
  simp_rw [← readFlag_single]
  simp [flagFamily,dressed,Matrix.conjTranspose_mul,Matrix.mul_assoc,Finset.sum_mul,Finset.mul_sum]

#print axioms dress_complete
#print axioms dress_formula
end
end QECShor.FlagTensor
