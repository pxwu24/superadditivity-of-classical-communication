import FiveQubit.FinalFoldPower

/-! Equality of arbitrary-use output sets and regularized capacities. -/
noncomputable section
namespace FiveQubit.Fold
open Matrix Finset Gates

def tensorChannel (n : ℕ) := uses n op op_complete

theorem uses_comp {I : Type} [Fintype I] (n : ℕ) (T : I → Matrix Site Five ℂ)
    (hc : ∑ i, (T i)ᴴ * T i = 1)
    (hop : ∑ p : Env × I, (K p.1 * T p.2)ᴴ * (K p.1 * T p.2) = 1) :
    uses n (fun p : Env × I => K p.1 * T p.2) hop =
    uses n K kraus_complete ∘ uses n T hc := by
  let e : ((Fin n → Env) × (Fin n → I)) ≃ (Fin n → Env × I) :=
    ⟨fun p i => (p.1 i,p.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),
      fun _ => rfl,fun _ => rfl⟩
  let U := nthK n (fun p : Env × I => K p.1 * T p.2)
  have hu (x : Fin n → Env) (y : Fin n → I) :
      U (e (x,y)) = nthK n K x * nthK n T y :=
    (tp_mul (fun i => K (x i)) (fun i => T (y i))).symm
  funext ρ
  apply State.ext
  change (∑ z, U z * ρ.mat * (U z)ᴴ) =
    ∑ x, nthK n K x * (∑ y, nthK n T y * ρ.mat * (nthK n T y)ᴴ) * (nthK n K x)ᴴ
  rw [← Equiv.sum_comp e (fun z => U z * ρ.mat * (U z)ᴴ), Fintype.sum_prod_type]
  simp only [hu, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem tensor_eq (n : ℕ) :
    tensorChannel n = uses n K kraus_complete ∘ uses n foldK foldK_complete :=
  uses_comp n foldK foldK_complete op_complete

theorem original_eq (n : ℕ) :
    FiveQubit.tensorChannel n = uses n K kraus_complete ∘ uses n resetK resetK_complete :=
  uses_comp n resetK resetK_complete combinedK_complete

theorem fold_n_onto (n : ℕ) : Function.Surjective (uses n foldK foldK_complete) :=
  uses_onto n foldK foldK_complete embed_isometry false foldK_embed

theorem reset_n_onto (n : ℕ) : Function.Surjective (uses n resetK resetK_complete) := by
  apply uses_onto n resetK resetK_complete embed_isometry none
  intro i
  cases i with
  | none => simp [resetK, embed_isometry]
  | some k => simp [resetK, Matrix.mul_assoc, rejected_embed]

theorem range_tensor (n : ℕ) :
    Set.range (tensorChannel n) = Set.range (uses n K kraus_complete) := by
  rw [tensor_eq]
  exact range_surj _ _ (fold_n_onto n)

theorem chi_tensor_eq (n : ℕ) :
    chi (tensorChannel n) = chi (FiveQubit.tensorChannel n) := by
  rw [tensor_eq, original_eq, chi_surj _ _ (fold_n_onto n), chi_surj _ _ (reset_n_onto n)]

theorem min_tensor_eq (n : ℕ) :
    minOutput (tensorChannel n) = minOutput (FiveQubit.tensorChannel n) := by
  rw [tensor_eq, original_eq, min_surj _ _ (fold_n_onto n), min_surj _ _ (reset_n_onto n)]

def normalizedRate : ℕ → ℝ
  | 0 => chi phi
  | 1 => chi phi₂ / 2
  | k+2 => chi (tensorChannel (k+3)) / ((k+3 : ℕ) : ℝ)

def capacity : ℝ := ⨆ n : ℕ, normalizedRate n

theorem capacity_eq : capacity = FiveQubit.capacity := by
  have h : normalizedRate = FiveQubit.normalizedRate (chi FiveQubit.phi) (chi FiveQubit.phi₂) := by
    funext n
    match n with
    | 0 => exact chi_one_eq
    | 1 => simp only [normalizedRate, FiveQubit.normalizedRate, chi_two_eq]
    | k+2 => simp only [normalizedRate, FiveQubit.normalizedRate, chi_tensor_eq]
  rw [capacity,h]
  rfl

end FiveQubit.Fold
