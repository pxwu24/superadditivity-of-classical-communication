import TensorMinimum

/-! Tensor order in the letter: original first, conjugate second. -/
open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix Finset
namespace QECC.Tensor
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
abbrev PairMatrix (N : Type*) := Matrix (N × N) (N × N) ℂ

def swapFactors (A : PairMatrix N) : PairMatrix N :=
  A.submatrix (Equiv.prodComm N N) (Equiv.prodComm N N)

private theorem swap_twice (A : PairMatrix N) : swapFactors (swapFactors A) = A := by
  rfl

private theorem swap_mul (A B : PairMatrix N) :
    swapFactors (A * B) = swapFactors A * swapFactors B :=
  (Matrix.submatrix_mul_equiv A B _ (Equiv.prodComm N N) _).symm

private theorem swap_star (A : PairMatrix N) : swapFactors Aᴴ = (swapFactors A)ᴴ := rfl
private theorem swap_smul (c : ℝ) (A : PairMatrix N) : swapFactors (c • A) = c • swapFactors A := rfl
private theorem swap_kronecker (A B : Matrix N N ℂ) :
    swapFactors (A ⊗ₖ B) = B ⊗ₖ A := by ext; apply mul_comm

private theorem swap_sum {J : Type*} [Fintype J] (f : J → PairMatrix N) :
    swapFactors (∑ j, f j) = ∑ j, swapFactors (f j) := by
  ext a b; simp [swapFactors, Matrix.sum_apply]

private theorem swap_trace (A : PairMatrix N) : (swapFactors A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, swapFactors, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact Finset.sum_comm

private theorem swap_psd (A : PairMatrix N) (hA : A.PosSemidef) : (swapFactors A).PosSemidef :=
  hA.submatrix _

private theorem swap_entropy (A : PairMatrix N) (hA : A.IsHermitian) :
    vonNeumannEntropy (swapFactors A) (hA.submatrix _) = vonNeumannEntropy A hA :=
  vonNeumannEntropy_submatrix_equiv _ _ _

def writtenOrderChannel (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (ρ : PairMatrix N) :
    PairMatrix N := ∑ s : TestIndex I N, ∑ t : TestIndex I N,
      let K := (testOperator U P s) ⊗ₖ ((testOperator U P t).map star)
      (testWeight s * testWeight t) • (K * ρ * Kᴴ)

theorem swap_channel (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (ρ : PairMatrix N) :
    swapFactors (twoTestChannel U P ρ) = writtenOrderChannel U P (swapFactors ρ) := by
  simp only [twoTestChannel, writtenOrderChannel, swap_sum, swap_smul, swap_mul, swap_star,
    swap_kronecker]

theorem writtenOrder_density (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I)
    (ρ : PairMatrix N) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (writtenOrderChannel U P ρ).PosSemidef ∧ (writtenOrderChannel U P ρ).trace = 1 := by
  have ⟨hh, tt⟩ := twoTest_density U hU P hP hpp hn hk _ (swap_psd _ hρ)
    ((swap_trace _).trans ht)
  rw [← swap_twice ρ, ← swap_channel]
  exact ⟨swap_psd _ hh, (swap_trace _).trans tt⟩

def writtenOrderMinimum (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) : ℝ :=
  sInf (Set.range fun a : {ρ : PairMatrix N // ρ.PosSemidef ∧ ρ.trace=1} =>
    vonNeumannEntropy (writtenOrderChannel U P a.val) (writtenOrder_density U hU P hP hpp hn hk
      a.val a.property.1 a.property.2).1.1)

set_option maxHeartbeats 1200000 in
theorem writtenOrder_minimum_eq (U : I → Matrix N N ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P)
    (hn : 0 < Fintype.card N) (hk : 0 < Fintype.card I) :
    writtenOrderMinimum U hU P hP hpp hn hk = twoTestMinimum U hU P hP hpp hn hk := by
  unfold writtenOrderMinimum twoTestMinimum
  apply congrArg sInf
  apply Set.ext
  intro value
  constructor <;> rintro ⟨a, rfl⟩
  · refine ⟨⟨swapFactors a.val, swap_psd _ a.property.1, (swap_trace _).trans a.property.2⟩, ?_⟩
    apply Eq.symm
    calc _ = vonNeumannEntropy (swapFactors (twoTestChannel U P (swapFactors a.val))) _ := by
           apply vonNeumannEntropy_congr
           rw [swap_channel, swap_twice]
         _ = _ := swap_entropy _ _
  · refine ⟨⟨swapFactors a.val, swap_psd _ a.property.1, (swap_trace _).trans a.property.2⟩, ?_⟩
    calc _ = vonNeumannEntropy (swapFactors (twoTestChannel U P a.val)) _ := by
           apply vonNeumannEntropy_congr
           rw [swap_channel]
         _ = _ := swap_entropy _ _

#print axioms writtenOrder_minimum_eq
end
end QECC.Tensor
