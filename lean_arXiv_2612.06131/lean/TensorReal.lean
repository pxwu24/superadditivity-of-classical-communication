import TensorChannel

/-! Reality of the entire code-test Kraus family, including the replacement
operators. This identifies the conjugate product with the ordinary tensor square. -/
open scoped Matrix Kronecker BigOperators
open Matrix
namespace QECC.Tensor
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

theorem real_testOperator (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hU : ∀ i, (U i).map star = U i) (hP : P.map star = P) (s : TestIndex I N) :
    (testOperator U P s).map star = testOperator U P s := by
  have hbar (A B : Matrix N N ℂ) :
      (A * B).map star = A.map star * B.map star := Matrix.map_mul (f := starRingEnd ℂ)
  cases s with
  | inl i => simp only [testOperator, hbar, hU, hP]
  | inr ab =>
    rcases ab with ⟨a,b⟩
    have hE : (Matrix.single a b (1 : ℂ)).map star = Matrix.single a b 1 := by
      ext x y; simp [Matrix.single, Matrix.of_apply, apply_ite]
    have hQ : ((1-P) : Matrix N N ℂ).map star = 1-P := by
      ext x y
      have hp := congrFun (congrFun hP x) y
      simp only [Matrix.map_apply, Matrix.sub_apply, star_sub, Matrix.one_apply,
        apply_ite, star_one, star_zero] at hp ⊢
      rw [hp]
    simp only [testOperator, hbar, hE, hQ]

theorem twoTestChannel_is_square (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hU : ∀ i, (U i).map star = U i) (hP : P.map star = P) (ρ : Matrix (N × N) (N × N) ℂ) :
    twoTestChannel U P ρ = ∑ s : TestIndex I N, ∑ t : TestIndex I N,
      let K := testOperator U P t ⊗ₖ testOperator U P s
      (testWeight s * testWeight t) • (K * ρ * Kᴴ) := by
  simp only [twoTestChannel, real_testOperator U P hU hP]

#print axioms twoTestChannel_is_square
end QECC.Tensor
