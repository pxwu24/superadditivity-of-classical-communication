import AlgebraicCoordinates
import SpherePolynomial

namespace QECC.Algebraic
open Matrix Finset QECDetector QECSphereMoments Metric MeasureTheory
open scoped Matrix InnerProductSpace
noncomputable section
variable {A K D : Type*} [Fintype A] [Fintype K] [LinearOrder K] [Fintype D] [DecidableEq D]
local notation "R" => represented (coords (K:=K) (D:=D))

theorem theta_alg (m : ℕ) : theta m ∈ numbers ℝ := by
  unfold theta
  exact (numbers ℝ).mul_mem ((numbers ℝ).div_mem (natCast_mem (numbers ℝ) 64) (natCast_mem (numbers ℝ) 9))
    ((numbers ℝ).sub_mem (natCast_mem (numbers ℝ) _) (numbers ℝ).one_mem)
theorem test_alg (m : ℕ) {x : ℝ} (h : x ∈ numbers ℝ) : testPoly m x ∈ numbers ℝ := by
  unfold testPoly QECBudget.evenSum
  apply (numbers ℝ).sum_mem
  intro j _
  exact (numbers ℝ).div_mem ((numbers ℝ).pow_mem ((numbers ℝ).mul_mem (theta_alg m) h) (2*j))
    (natCast_mem (numbers ℝ) (2*j).factorial)

variable (Q : A → K → unitary (Matrix D D ℂ)) (hq : ∀ a i,entriesIn (Q a i).val)
include hq
theorem relative_alg (i j : K) : entriesIn (QECReal.relativeAverage Q i j) := by
  intro u v
  simp only [QECReal.relativeAverage,Matrix.smul_apply,Complex.real_smul,Matrix.sum_apply]
  exact (numbers ℂ).mul_mem (ofReal ((numbers ℝ).inv_mem (natCast_mem (numbers ℝ) _)))
    ((numbers ℂ).sum_mem fun a _ => matrix_mul (fun l r => conj (hq a i r l)) (hq a j) u v)

theorem trace_alg : traceEnergy Q ∈ numbers ℝ := by
  apply (numbers ℝ).sum_mem; intro i _
  apply (numbers ℝ).sum_mem; intro j _
  have h : (QECReal.relativeAverage Q i j).trace ∈ numbers ℂ :=
    (numbers ℂ).sum_mem fun u _ => relative_alg Q hq i j u u
  apply (ofReal_iff _).mp
  rw [Complex.sq_norm,← Complex.mul_conj]
  exact (numbers ℂ).mul_mem h (conj h)

theorem test_represented :
    (fun s : Domain K D => (testPoly (Fintype.card D) (rayleigh (testMatrix Q s.1.val) s.2.val) : ℂ)) ∈ R := by
  have mat (u v : D) : (fun s : Domain K D => testMatrix Q s.1.val u v) ∈ R := by
    simp only [testMatrix,QECReal.weighted,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply rep_sum; intro i _
    apply rep_sum; intro j _
    exact (R).mul_mem (coord_matrix i j) (rep_const _ (relative_alg Q hq i j u v))
  have rr : (fun s : Domain K D => star (WithLp.ofLp s.2.val) ⬝ᵥ
      (testMatrix Q s.1.val *ᵥ WithLp.ofLp s.2.val)) ∈ R := by
    unfold dotProduct Matrix.mulVec
    apply rep_sum; intro u _
    apply (R).mul_mem (coord_vector u).2
    apply rep_sum; intro v _
    exact (R).mul_mem (mat u v) (coord_vector v).1
  have realR (s : Domain K D) : star (WithLp.ofLp s.2.val) ⬝ᵥ
      (testMatrix Q s.1.val *ᵥ WithLp.ofLp s.2.val) = (rayleigh (testMatrix Q s.1.val) s.2.val:ℂ) := by
    let z := star (WithLp.ofLp s.2.val) ⬝ᵥ (testMatrix Q s.1.val *ᵥ WithLp.ofLp s.2.val)
    have hz : star z=z := (testMatrix_hermitian Q s.1.val).star_dotProduct_mulVec_comm _ _
    have hy : z.im=0 := by have h := congrArg Complex.im hz; change -z.im=z.im at h; linarith
    have hx : rayleigh (testMatrix Q s.1.val) s.2.val=z.re := by
      rw [rayleigh,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]; rfl
    rw [hx]
    exact Complex.ext rfl (by simpa using hy)
  simp_rw [realR] at rr
  simp only [testPoly,QECBudget.evenSum,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,div_eq_mul_inv]
  apply rep_sum; intro i _
  exact (R).mul_mem ((R).pow_mem ((R).mul_mem (rep_const _ (ofReal (theta_alg _))) rr) _)
    (rep_const _ (ofReal ((numbers ℝ).inv_mem (natCast_mem (numbers ℝ) (2*i).factorial))))

variable [Nonempty D] [Nontrivial (WeightSpace K)]

theorem objective_algebraic : objective Q ∈ numbers ℝ := by
  obtain ⟨p,hp,he⟩ := rep_complex_poly _ (test_represented Q hq)
  have hh := algebraic_integral_eval (weightBasis K) (realImagBasis D) p hp
  change IsAlgebraic ℤ (∫ s : Domain K D, MvPolynomial.eval (coords s) p
    ∂(sphereLaw (WeightSpace K)).prod (sphereLaw (EuclideanSpace ℂ D))) at hh
  simp_rw [he] at hh
  have co : Continuous (fun s : Domain K D =>
      (testPoly (Fintype.card D) (rayleigh (testMatrix Q s.1.val) s.2.val):ℂ)) := by
    change Continuous (fun s : Domain K D =>
      ((testPoly (Fintype.card D) (rayleigh (testMap Q s.1.val) s.2.val) : ℝ):ℂ))
    unfold testPoly QECBudget.evenSum rayleigh; fun_prop
  rw [integral_prod _ (co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hh
  simp_rw [integral_complex_ofReal] at hh
  have ha := (ofReal_iff (angularMoment Q)).mp hh
  have hx : (0.287:ℝ) ∈ numbers ℝ := by
    rw [show (0.287:ℝ)=287/1000 by norm_num]
    exact (numbers ℝ).div_mem (natCast_mem (numbers ℝ) 287) (natCast_mem (numbers ℝ) 1000)
  unfold objective
  apply (numbers ℝ).add_mem
  · apply (numbers ℝ).mul_mem _ ha
    apply (numbers ℝ).div_mem _ (test_alg _ hx)
    exact (numbers ℝ).mul_mem ((numbers ℝ).mul_mem (natCast_mem (numbers ℝ) 1000)
      ((numbers ℝ).pow_mem (natCast_mem (numbers ℝ) 3) _)) ((numbers ℝ).pow_mem (natCast_mem (numbers ℝ) 1001) _)
  · exact (numbers ℝ).mul_mem ((numbers ℝ).div_mem ((numbers ℝ).pow_mem (natCast_mem (numbers ℝ) 10) 6)
      ((numbers ℝ).pow_mem (natCast_mem (numbers ℝ) _) 2)) (trace_alg Q hq)

#print axioms objective_algebraic
end
end QECC.Algebraic
