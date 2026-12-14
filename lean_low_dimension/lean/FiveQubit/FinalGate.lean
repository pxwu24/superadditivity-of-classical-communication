import FiveQubit.FinalGateGauss
import FiveQubit.Covariance

/-! ## Identification of the Letter's power numbering with the channel in the proof

The permutation `idx` is applied to both copies of a flag (output and environment).
In this basis the active Kraus matrices agree entry for entry. -/

noncomputable section
namespace FiveQubit.FinalGate
open Gates Matrix Finset ZMod AddChar
open scoped Matrix
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def crossTerm (i : Fin 6) : F := if i = 1 ∨ i = 2 then 2 else -2

def form (i : Fin 6) (y h : F) : F :=
  α i / 2 * (y^2 + h^2) + crossTerm i * y * h

theorem reflected (k : ℕ) (y h : F) : (J^(3+k)) y h = (J^k) (-y) h := by
  have hy (t : F) : y = -t ↔ t = -y := (show ∀ x z : F, x = -z ↔ z = -x by decide +kernel) _ _
  rw [pow_add,Matrix.mul_apply]
  simp only [cube, hy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]

theorem entry (i : Fin 6) (hi : i ≠ 0 ∧ i ≠ 3) (y h : F) :
    (J^i.val) y h = scale 5 * stdAddChar (form i y h) := by
  have cases : ∀ i : Fin 6, i ≠ 0 ∧ i ≠ 3 → i=1 ∨ i=2 ∨ i=4 ∨ i=5 := by decide +kernel
  rcases cases i hi with rfl|rfl|rfl|rfl
  · change (J^1) y h = _
    rw [pow_one,J,Matrix.of_apply,show ∀ y h : F, form 1 y h = 2*(y^2+y*h+h^2) by decide +kernel]
  · change (J^2) y h = _
    rw [square,show ∀ y h : F, form 2 y h = -2*(y^2-y*h+h^2) by decide +kernel]
  · change (J^(3+1)) y h = _
    rw [reflected,pow_one,J,Matrix.of_apply,
        show ∀ y h : F, form 4 y h = 2*((-y)^2+(-y)*h+h^2) by decide +kernel]
  · change (J^(3+2)) y h = _
    rw [reflected,square,show ∀ y h : F, form 5 y h = -2*((-y)^2-(-y)*h+h^2) by decide +kernel]

/-- Exact equality, including global phases. -/
theorem power (i : Fin 6) : J^i.val = gate (ofFin (idx i)) := by
  apply Matrix.ext
  intro y h
  rw [gate,Matrix.of_apply]
  by_cases h0 : i=0
  · subst i
    change (J^0) y h = _
    rw [pow_zero, Matrix.one_apply, show coordinates (ofFin (idx 0)) = (1,0) by decide +kernel]
    simp
  by_cases h3 : i=3
  · subst i
    change (J^3) y h = _
    rw [cube,show coordinates (ofFin (idx 3)) = (-1,0) by decide +kernel]
    simp
  have e : ∀ i : Fin 6, i ≠ 0 ∧ i ≠ 3 →
      (coordinates (ofFin (idx i))).2 ≠ 0 ∧
      ∀ y h : F, form i y h =
      exponent (coordinates (ofFin (idx i))).1 (coordinates (ofFin (idx i))).2 y h := by
    decide +kernel
  rw [entry i ⟨h0,h3⟩,ite_eq_right (e i ⟨h0,h3⟩).1,(e i ⟨h0,h3⟩).2 y h]

theorem J_isometry : Jᴴ * J = 1 := by
  have p : J^1 = gate (ofFin (idx 1)) := power 1
  rw [pow_one] at p
  rw [p,gate_isometry]

theorem J_symmetric : Jᵀ = J := by
  apply Matrix.ext
  intro y h
  simp only [Matrix.transpose_apply,J,Matrix.of_apply]
  rw [show h^2+h*y+y^2 = y^2+y*h+h^2 by ring]

theorem U_power (i : Fin 6) (b u r h : F) :
    U (ofFin (idx i)) (b,u) (r,h) =
    if b = r-u then (J^i.val) (r+u) h else 0 := by
  rw [power,U,Matrix.of_apply]
  change (if b+u=r then gate _ (b+2*u) h else 0) = _
  simp only [← eq_sub_iff_add_eq]
  split
  · next he => rw [he,show r-u+2*u = r+u by ring]
  · rfl

theorem K_power (i : Fin 6) (u : F) (s : Gates.Flag) (b r h : F) :
    K (ofFin (idx i),u) (s,b) (r,h) =
    if s = ofFin (idx i) ∧ b = r-u then scale 6 * (J^i.val) (r+u) h else 0 := by
  simp only [K,Matrix.of_apply,L,U_power,mul_ite,mul_zero,ite_and]


/-- Fourier transform of a row of a power of J (valid even at zero frequency). -/
theorem kernel (i : Fin 6) (c y t : F) :
    ∑ h, (J^i.val) y h * stdAddChar (c*h*t) =
    sign i * stdAddChar (α i * (y^2-c^2*t^2/2)+c*β i*y*t) := by
  by_cases h0 : i=0
  · subst i
    simp [Matrix.one_apply,sign,α,β]
  by_cases h3 : i=3
  · subst i
    have hy (h : F) : y = -h ↔ h = -y := (show ∀ x z : F, x = -z ↔ z = -x by decide +kernel) _ _
    simp [cube,hy,sign,α,β]
  have hi := And.intro h0 h3
  have nz : ∀ i : Fin 6, i ≠ 0 ∧ i ≠ 3 →
      α i / 2 ≠ 0 ∧ ¬(α i/2 = 1 ∨ α i/2 = -1) := by decide +kernel
  have eqn : ∀ i : Fin 6, i ≠ 0 ∧ i ≠ 3 → ∀ y w : F,
      α i/2*y^2 + -((crossTerm i*y+w)^2)/(4*(α i/2)) =
        α i*(y^2-w^2/2)+β i*y*w := by decide +kernel
  have hh (h : F) : (J^i.val) y h * stdAddChar (c*h*t) =
      scale 5 * stdAddChar (α i/2*y^2) * stdAddChar
          (α i/2*h^2+(crossTerm i*y+c*t)*h) := by
    rw [entry i hi, mul_assoc, ← map_add_eq_mul,
        show form i y h + c*h*t = α i/2*y^2 + (α i/2*h^2+(crossTerm i*y+c*t)*h) by
          unfold form; ring, map_add_eq_mul,mul_assoc]
  simp only [hh, ← Finset.mul_sum]
  rw [gauss _ _ (nz i hi).1, eps, ite_eq_right (nz i hi).2, sign,
      ite_eq_right (not_or.mpr hi),
      show α i * (y^2-c^2*t^2/2)+c*β i*y*t = α i*(y^2-(c*t)^2/2)+β i*y*(c*t) by ring,
      ← eqn i hi y (c*t), map_add_eq_mul _ (α i/2*y^2) _]
  linear_combination -stdAddChar (α i/2*y^2) *
      stdAddChar (-((crossTerm i*y+c*t)^2)/(4*(α i/2))) * scale_cancel

end FiveQubit.FinalGate
