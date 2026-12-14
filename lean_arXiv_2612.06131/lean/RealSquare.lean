import Letter
import TensorReal

namespace QECPaper
open QECC.Tensor QECVerification QECNumbers Matrix Finset
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section

variable {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

/-- Ordinary tensor square of the paper's full test-and-replacement Kraus map. -/
def square (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) (ρ : PairMatrix N) :=
  ∑ s : TestIndex I N, ∑ t : TestIndex I N,
    let K := testOperator U P s ⊗ₖ testOperator U P t
    (testWeight s * testWeight t) • (K * ρ * Kᴴ)

def squareMinimum (U : I → Matrix N N ℂ) (P : Matrix N N ℂ) : ℝ :=
  sInf {s | ∃ ρ : PairMatrix N, ρ.PosSemidef ∧ ρ.trace=1 ∧
    ∃ h : (square U P ρ).IsHermitian, vonNeumannEntropy _ h = s}

theorem square_minimum_eq (U : I → Matrix N N ℂ) (hu : ∀ i, (U i)ᴴ * U i=1)
    (P : Matrix N N ℂ) (hP : P.IsHermitian) (hpp : P*P=P) (hn : 0<Fintype.card N)
    (hk : 0<Fintype.card I) (ru : ∀ i, (U i).map star = U i) (rp : P.map star = P) :
    writtenOrderMinimum U hu P hP hpp hn hk = squareMinimum U P := by
  have eqF : writtenOrderChannel U P = square U P := by
    funext ρ
    simp only [writtenOrderChannel, square, real_testOperator U P ru rp]
  unfold writtenOrderMinimum squareMinimum
  apply congrArg sInf
  ext s
  constructor
  · rintro ⟨a,rfl⟩
    have hh := (writtenOrder_density U hu P hP hpp hn hk a.val a.property.1 a.property.2).1.1
    exact ⟨a.val, a.property.1, a.property.2, eqF ▸ hh,
      vonNeumannEntropy_congr (congrFun eqF.symm a.val) _ _⟩
  · rintro ⟨ρ,hρ,ht,h,rfl⟩
    exact ⟨⟨ρ,hρ,ht⟩, vonNeumannEntropy_congr (congrFun eqF ρ) _ _⟩

/-- The literal tensor-square entropy gap at the paper's parameters; the
last hypothesis is precisely the outstanding constructive defect bound. -/
theorem fifty_qubit_real_square {n d : ℕ} [NeZero n] [NeZero d]
    (U : Fin (2^17) → unitary (Physical n)) (J : Matrix (Fin n) (Fin d) ℂ)
    (hJ : Jᴴ*J=1) (hn : n=2^50) (hd : d=2^45)
    (ru : ∀ i, (U i : Physical n).map star = U i) (rp : (J*Jᴴ).map star = J*Jᴴ)
    (hC : codeDefect U J ≤ 0.433) :
    let gap := 2 * projectedMinimum U J hJ - squareMinimum (fun i => (U i : Physical n)) (J*Jᴴ)
    gapBound ≤ gap ∧ 4/10^8 < gap := by
  have h := fifty_qubit_conditional U J hJ hn hd hC
  simpa only [productMinimum, square_minimum_eq _ _ _ _ _ _ _ ru rp] using h

#print axioms fifty_qubit_real_square
end
end QECPaper
