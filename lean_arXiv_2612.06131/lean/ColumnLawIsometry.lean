module
public import ColumnLawSweep
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Real WithLp Finset

private theorem rotate_add {n : ℕ} (c s : ℂ) (x y : Fin (n+2) → ℂ) :
    rotateHead c s (x+y) = rotateHead c s x + rotateHead c s y := by
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;>
    simp [rotateHead,Fin.tail] <;> ring

theorem sweep_add (n : ℕ) (c s : Fin n → ℂ) (x y : Fin (n+1) → ℂ) :
    sweep n c s (x+y) = sweep n c s x + sweep n c s y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sweep, rotate_add]
    funext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact congrFun (ih (Fin.tail c) (Fin.tail s) (Fin.tail (rotateHead (c 0) (s 0) x))
      (Fin.tail (rotateHead (c 0) (s 0) y))) j

private theorem head_mass (c s : ℝ) (h : c^2+s^2=1) (u v : ℂ) :
    ‖(c:ℂ)*u-(s:ℂ)*v‖^2+‖(s:ℂ)*u+(c:ℂ)*v‖^2 = ‖u‖^2+‖v‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  linear_combination (u.re*u.re+u.im*u.im+v.re*v.re+v.im*v.im)*h

theorem rotate_mass {n : ℕ} (c s : ℝ) (h : c^2+s^2=1) (x : Fin (n+2) → ℂ) :
    (∑ i, ‖rotateHead c s x i‖^2) = ∑ i, ‖x i‖^2 := by
  simp only [Fin.sum_univ_succ, rotateHead, Fin.cons_zero, Fin.cons_succ,Fin.tail]
  rw [Fin.succ_zero_eq_one, ← add_assoc, head_mass c s h, add_assoc]

theorem sweep_mass (n : ℕ) (c s : Fin n → ℝ) (h : ∀ j, (c j)^2+(s j)^2=1)
    (x : Fin (n+1) → ℂ) :
    (∑ i, ‖sweep n (fun j ↦ (c j:ℂ)) (fun j ↦ (s j:ℂ)) x i‖^2) = ∑ i, ‖x i‖^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y := rotateHead (c 0) (s 0) x
    calc _ = ‖y 0‖^2 + ∑ i, ‖sweep n (fun j ↦ (c j.succ:ℂ)) (fun j ↦ (s j.succ:ℂ)) (Fin.tail y) i‖^2 := by
               rw [Fin.sum_univ_succ]; rfl
         _ = ‖y 0‖^2 + ∑ i : Fin (n+1), ‖y i.succ‖^2 :=
               congrArg (‖y 0‖^2+·) (ih (Fin.tail c) (Fin.tail s) (fun j ↦ h j.succ) (Fin.tail y))
         _ = ∑ i, ‖x i‖^2 := (Fin.sum_univ_succ (fun i ↦ ‖y i‖^2)).symm.trans (rotate_mass _ _ (h 0) _)

def layerAction {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (x : Fin (n+1) → ℂ) (i : Fin (n+1)) :=
  cis (θ i) * sweep n (fun j ↦ (c j:ℂ)) (fun j ↦ (s j:ℂ)) x i

/-- The actual phase diagonal and adjacent rotation sweep are a complex linear
isometry on the full Euclidean space when c²+s²=1 for each plane. -/
def layerIsometry {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (h : ∀ j, (c j)^2+(s j)^2=1) :
    EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+1)) := by
  let L : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) := {
    toFun := layerAction c s θ
    map_add' := fun x y ↦ by funext i; simp [layerAction,sweep_add,mul_add]
    map_smul' := fun r x ↦ by funext i; simp [layerAction,sweep_smul,Pi.smul_apply,smul_eq_mul]; ring }
  let e := WithLp.linearEquiv 2 ℂ (Fin (n+1) → ℂ)
  let B := e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap
  let T : EuclideanSpace ℂ (Fin (n+1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+1)) := {
    toLinearMap := B
    norm_map' := fun x ↦ by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      have hcis (t : ℝ) : ‖cis t‖=1 := by
        simpa [Complex.polarCoord_symm_apply,cis] using Complex.norm_polarCoord_symm (1,t)
      change (∑ i, ‖cis (θ i) * sweep n _ _ (ofLp x) i‖^2) = _
      simpa only [norm_mul,hcis,one_mul] using (sweep_mass n c s h (ofLp x)) }
  exact LinearIsometryEquiv.ofSurjective T (LinearMap.injective_iff_surjective.mp T.injective)

theorem layerIsometry_coordinates {n : ℕ} (c s : Fin n → ℝ) (θ : Fin (n+1) → ℝ)
    (h : ∀ j, (c j)^2+(s j)^2=1) (x : Fin (n+1) → ℂ) :
    ofLp (layerIsometry c s θ h (toLp 2 x)) = layerAction c s θ x := rfl

end QECC.ColumnLaw
