import TensorMinimum

/-! The **specified** label-output channel. Its rejection output is a freshly
maximally mixed label, as distinguished from retaining the original register. -/
open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix Finset
namespace QECC.LabelOutput
open QECC.Tensor
noncomputable section
variable {N I : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

def labelChannel (U : I → Matrix N N ℂ) (P X : Matrix N N ℂ) : Matrix I I ℂ :=
  (Fintype.card I : ℝ)⁻¹ • Matrix.of (fun i j => (U i * (P * X * P) * (U j)ᴴ).trace) +
  ((1-P)*X).trace • ((Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℂ))

/-- The reject branch of the stated variant replaces the label by I/k. -/
theorem reject_label (U : I → Matrix N N ℂ) (P X : Matrix N N ℂ) (hx : P * X = 0)
    (ht : X.trace = 1) :
    labelChannel U P X = (Fintype.card I : ℝ)⁻¹ • (1 : Matrix I I ℂ) := by
  ext i j
  simp [labelChannel, hx, Matrix.sub_mul, ht, Matrix.smul_apply]

def columns (U : I → Matrix N N ℂ) (x : N → ℂ) : Matrix N I ℂ :=
  fun a i => (U i *ᵥ x) a

/-- On an accepted pure state the formula produces the transposed Gram matrix
divided by k, including its off-diagonal phases. -/
theorem accepted_codeword_label (U : I → Matrix N N ℂ) (P : Matrix N N ℂ)
    (hP : P.IsHermitian) (x : N → ℂ) (hx : P *ᵥ x = x) :
    labelChannel U P (pureOuter x) =
      (Fintype.card I : ℝ)⁻¹ • (((columns U x)ᴴ * columns U x).map (starRingEnd ℂ)) := by
  have hfix : P * pureOuter x = pureOuter x := by simp [pureOuter, Matrix.mul_vecMulVec, hx]
  have hfix' : pureOuter x * P = pureOuter x := by
    rw [← hP.eq, pureOuter, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hx]
  simp only [labelChannel, hfix, hfix', Matrix.sub_mul, Matrix.one_mul, sub_self, Matrix.trace_zero,
    zero_smul, add_zero]
  congr 1
  ext i j
  simp only [Matrix.of_apply, pureOuter, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, Matrix.trace_vecMulVec, Matrix.map_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, columns, dotProduct, Pi.star_apply, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [Complex.star_def]

/-- Exact entropy equality between the two marginals of a weighted pure-state
amplitude matrix. The conjugation on the label reduction implements transpose. -/
theorem same_marginal_entropy (V : Matrix N I ℂ) {w : ℝ} (hw : 0 ≤ w) :
    vonNeumannEntropy (w • (V * Vᴴ)) ((Matrix.posSemidef_self_mul_conjTranspose V).smul hw).1 =
      vonNeumannEntropy ((w • (Vᴴ * V)).map (starRingEnd ℂ))
        (by
          have h := ((Matrix.posSemidef_conjTranspose_mul_self V).smul hw).1
          rw [isHermitian_map_conj_eq_transpose h]
          exact h.transpose) := by
  rw [vonNeumannEntropy_map_conj _ ((Matrix.posSemidef_conjTranspose_mul_self V).smul hw).1]
  have h₁ : ((w • V) * Vᴴ).IsHermitian := by
    rw [Matrix.smul_mul]
    exact ((Matrix.posSemidef_self_mul_conjTranspose V).smul hw).1
  have h₂ : (Vᴴ * (w • V)).IsHermitian := by
    rw [Matrix.mul_smul]
    exact ((Matrix.posSemidef_conjTranspose_mul_self V).smul hw).1
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using vonNeumannEntropy_mul_comm (w • V) Vᴴ h₁ h₂

#print axioms reject_label
#print axioms accepted_codeword_label
#print axioms same_marginal_entropy

/-- In the five-control circuit the branch amplitudes have the form
`h a * v i a b` after the controlled rotations. Replacing h by a control
syndrome with the same computational-basis probabilities preserves the
entire label Gram matrix for any data vector and controlled errors. -/
theorem equal_control_probabilities {A B : Type*} [Fintype A] [Fintype B]
    (v : I → A → B → ℂ) (h h' : A → ℂ)
    (heq : ∀ a, Complex.normSq (h a) = Complex.normSq (h' a)) :
    let V := fun (g : A → ℂ) => Matrix.of fun (z : A×B) (i : I) => g z.1 * v i z.1 z.2
    (V h)ᴴ * V h = (V h')ᴴ * V h' := by
  dsimp only
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  have hhs : star (h a) * h a = star (h' a) * h' a := by
    simpa only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using
      congrArg Complex.ofReal (heq a)
  calc _ = (star (v i a b) * v j a b) * (star (h a) * h a) := by ring
       _ = (star (v i a b) * v j a b) * (star (h' a) * h' a) := by rw [hhs]
       _ = _ := by ring

#print axioms equal_control_probabilities
end
end QECC.LabelOutput
