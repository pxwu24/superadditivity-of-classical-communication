import FiveQubit.Orbit
import FiveQubit.FinalFoldPower

/-! Finite input and output twirls. We never assume that a minimum-entropy
input exists. Entropies are in nats and chi is in bits. -/
open Matrix Finset Real FiveQubit.Fold
open scoped ComplexOrder
noncomputable section
namespace FiveQubit.General

variable {I D E G : Type} [Fintype I] [Fintype D] [Fintype E] [Fintype G]
  [DecidableEq I] [DecidableEq D]

theorem entropy_unitary (ρ σ : State D) (U : Matrix D D ℂ) (hu : Uᴴ * U = 1)
    (hσ : σ.mat = U * ρ.mat * Uᴴ) : σ.entropy = ρ.entropy := by
  have h : σ.mat.charpoly.roots = ρ.mat.charpoly.roots := by
    rw [hσ, charpoly_mul_comm, ← Matrix.mul_assoc, hu, one_mul]
  rw [σ.psd.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.psd.isHermitian.roots_charpoly_eq_eigenvalues] at h
  have hm := congrArg (Multiset.map (fun z : ℂ => negMulLog z.re)) h
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hm
  exact congrArg Multiset.sum hm

theorem orbit_of_twirl [Nonempty G] [Nonempty D] {X : Type} (N : X → State D)
    (msg : X → G → X) (Y : G → Matrix D D ℂ) (hY : ∀ g, (Y g)ᴴ * Y g = 1)
    (cov : ∀ x g, (N (msg x g)).mat = Y g * (N x).mat * (Y g)ᴴ)
    (tw : ∀ x, ∑ g, (Fintype.card G : ℝ)⁻¹ • (N (msg x g)).mat = (State.mixed D).mat) :
    OrbitProperty N := by
  intro x
  exact ⟨Ensemble.uniform (msg x), State.ext (tw x),
    fun g => entropy_unitary (N x) (N (msg x g)) (Y g) (hY g) (cov x g)⟩


omit [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D] in
theorem tp_sum {n : ℕ} (M : Fin n → G → Matrix D I ℂ) :
    ∑ g : Fin n → G, tp (fun a => M a (g a)) = tp (fun a => ∑ u, M a u) := by
  classical
  ext i j
  simp only [tp, Matrix.sum_apply, Matrix.of_apply, Fintype.prod_sum]

omit [Fintype D] [DecidableEq D] in
theorem ext_states (f g : Matrix I I ℂ →ₗ[ℂ] Matrix D D ℂ)
    (h : ∀ ρ : State I, f ρ.mat = g ρ.mat) : f = g := by
  have hp (X : Matrix I I ℂ) (hX : X.PosSemidef) : f X = g X := by
    by_cases ht : X.trace = 0
    · rw [hX.trace_eq_zero_iff.mp ht, map_zero, map_zero]
    have hn : 0 ≤ X.trace⁻¹ := inv_nonneg.mpr hX.trace_nonneg
    let ρ : State I := ⟨X.trace⁻¹ • X, hX.smul hn, by
      rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]⟩
    have he : X.trace • ρ.mat = X := by
      change X.trace • X.trace⁻¹ • X = X
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    exact (congrArg f he.symm).trans (by rw [map_smul, h, ← map_smul, he])
  let sq := fun X : Matrix I I ℂ => Xᴴ * X
  have hsq (X : Matrix I I ℂ) := hp (sq X) (posSemidef_conjTranspose_mul_self _)
  apply LinearMap.ext
  intro X
  let J := Complex.I • (1 : Matrix I I ℂ)
  have he : X = (4 : ℂ)⁻¹ • (sq (X + 1) - sq (X - 1) +
      Complex.I • (sq (X + J) - sq (X - J))) := by
    ext i j
    simp only [sq, J, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc
    _ = _ := congrArg f he
    _ = _ := by simpa only [map_smul, map_add, map_sub, hsq] using congrArg g he.symm

omit [Fintype D] [DecidableEq D] in
theorem ext_tp {n : ℕ} (f g : Matrix (Fin n → I) (Fin n → I) ℂ →ₗ[ℂ] Matrix D D ℂ)
    (h : ∀ M, f (tp M) = g (tp M)) : f = g := by
  have hv (i j : Fin n → I) :
      (Matrix.single i j (1 : ℂ)) = tp (fun a => Matrix.single (i a) (j a) (1 : ℂ)) := by
    ext x y
    by_cases hx : i = x
    · subst x
      by_cases hy : j = y
      · subst y
        simp [tp]
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hy
      symm
      rw [Matrix.single_apply, ite_eq_right (by simp [hy])]
      exact prod_eq_zero (mem_univ a) (by simp [ha])
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    symm
    rw [Matrix.single_apply, ite_eq_right (by simp [hx])]
    exact prod_eq_zero (mem_univ a) (by simp [ha])
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hs : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    ext u v
    simp [Matrix.single_apply]
  rw [hs,hv,map_smul,map_smul,h]

def act (K : E → Matrix D I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun X := ∑ e, K e * X * (K e)ᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sum]

def rotate (U : Matrix I I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

def avg (K : E → Matrix D I ℂ) (U : G → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix D D ℂ :=
  ∑ g, (Fintype.card G : ℂ)⁻¹ • (act K).comp (rotate (U g))

def depol (I D : Type) [Fintype I] [Fintype D] [DecidableEq D] :
    Matrix I I ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun X := ((Fintype.card D : ℂ)⁻¹ * X.trace) • (1 : Matrix D D ℂ)
  map_add' X Y := by rw [trace_add, mul_add, add_smul]
  map_smul' c X := by
    rw [trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul, mul_left_comm]

omit [DecidableEq D] [DecidableEq I] [Fintype D] in
theorem act_tp {n : ℕ} (K : E → Matrix D I ℂ) (M : Fin n → Matrix I I ℂ) :
    act (nthK n K) (tp M) = tp (fun a => act K (M a)) := by
  change ∑ e, nthK n K e * tp M * (nthK n K e)ᴴ = tp (fun a => ∑ e, K e * M a * (K e)ᴴ)
  simp only [nthK, tp_adj, tp_mul]
  exact tp_sum (fun a e => K e * M a * (K e)ᴴ)

omit [DecidableEq I] in
theorem rotate_tp {n : ℕ} (U M : Fin n → Matrix I I ℂ) :
    rotate (tp U) (tp M) = tp (fun a => rotate (U a) (M a)) := by
  change tp U * tp M * (tp U)ᴴ = tp (fun a => U a * M a * (U a)ᴴ)
  rw [tp_adj, tp_mul, tp_mul]

omit [Fintype D] [DecidableEq D] in
theorem tp_scalar {n : ℕ} (z : Fin n → ℂ) (M : Fin n → Matrix D D ℂ) :
    tp (fun a => z a • M a) = (∏ a, z a) • tp M := by
  ext i j
  simp only [tp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

omit [DecidableEq I] [DecidableEq D] [Fintype D] in
theorem avg_tp {n : ℕ} (K : E → Matrix D I ℂ) (U : G → Matrix I I ℂ)
    (M : Fin n → Matrix I I ℂ) :
    avg (nthK n K) (nthK n U) (tp M) = tp (fun a => avg K U (M a)) := by
  simp only [avg, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have hr (g : Fin n → G) : rotate (nthK n U g) (tp M) =
      tp (fun a => rotate (U (g a)) (M a)) := rotate_tp _ M
  simp only [hr, act_tp]
  rw [← tp_sum (fun a g => (Fintype.card G : ℂ)⁻¹ • act K (rotate (U g) (M a)))]
  apply sum_congr rfl
  intro g _
  rw [tp_scalar (fun _ : Fin n => (Fintype.card G : ℂ)⁻¹)]
  simp

omit [DecidableEq I] in
theorem depol_tp {n : ℕ} (M : Fin n → Matrix I I ℂ) :
    depol (Fin n → I) (Fin n → D) (tp M) = tp (fun a => depol I D (M a)) := by
  have ht : (tp M).trace = ∏ a, (M a).trace := by
    simp only [trace, diag_apply, tp, Matrix.of_apply, Fintype.prod_sum]
  change ((Fintype.card (Fin n → D) : ℂ)⁻¹ * (tp M).trace) • (1 : Matrix (Fin n → D) (Fin n → D) ℂ) =
    tp (fun a => ((Fintype.card D : ℂ)⁻¹ * (M a).trace) • (1 : Matrix D D ℂ))
  rw [tp_scalar, tp_one, ht, prod_mul_distrib]
  simp

omit [Fintype G] in
theorem nth_unitary (U : G → Matrix I I ℂ) (hU : ∀ g, (U g)ᴴ * U g = 1)
    (n : ℕ) (g : Fin n → G) : (nthK n U g)ᴴ * nthK n U g = 1 := by
  simp only [nthK, tp_adj, tp_mul, hU, tp_one]

omit [DecidableEq D] [DecidableEq I] [Fintype D] in
theorem avg_apply (K : E → Matrix D I ℂ) (U : G → Matrix I I ℂ) (M : Matrix I I ℂ) :
    avg K U M = ∑ g, (Fintype.card G : ℝ)⁻¹ • act K (rotate (U g) M) := by
  simp only [avg, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  apply sum_congr rfl
  intro g _
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

omit [DecidableEq I] in
theorem depol_apply [Nonempty D] (ρ : State I) :
    depol I D ρ.mat = (State.mixed D).mat := by
  change ((Fintype.card D : ℂ)⁻¹ * ρ.mat.trace) • (1 : Matrix D D ℂ) =
    (Fintype.card D : ℝ)⁻¹ • (1 : Matrix D D ℂ)
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, ρ.tr_one]

/-- Proposition 1, for every number of uses. The hypotheses concern only
one copy, and only its action on normalized positive inputs. -/
theorem chi_uses [Nonempty I] [Nonempty D] [Nonempty G]
    (K : E → Matrix D I ℂ) (hK : ∑ e, (K e)ᴴ * K e = 1)
    (U : G → Matrix I I ℂ) (Y : G → Matrix D D ℂ)
    (hU : ∀ g, (U g)ᴴ * U g = 1) (hY : ∀ g, (Y g)ᴴ * Y g = 1)
    (cov : ∀ (ρ : State I) g, (applyK K hK (ρ.encode (U g) (hU g))).mat =
        Y g * (applyK K hK ρ).mat * (Y g)ᴴ)
    (tw : ∀ ρ : State I, ∑ g, (Fintype.card G : ℝ)⁻¹ •
        (applyK K hK (ρ.encode (U g) (hU g))).mat = (State.mixed D).mat)
    (n : ℕ) : chi (uses n K hK) =
      (n * Real.log (Fintype.card D) - minOutput (uses n K hK)) / Real.log 2 := by
  have hc (g : G) : (act K).comp (rotate (U g)) = (rotate (Y g)).comp (act K) :=
    ext_states _ _ (fun ρ => cov ρ g)
  have ht : avg K U = depol I D := by
    apply ext_states
    intro ρ
    rw [avg_apply, depol_apply]
    exact tw ρ
  have hcn (g : Fin n → G) :
      (act (nthK n K)).comp (rotate (nthK n U g)) =
      (rotate (nthK n Y g)).comp (act (nthK n K)) := by
    apply ext_tp
    intro M
    have hu : rotate (nthK n U g) (tp M) = tp (fun a => rotate (U (g a)) (M a)) :=
      rotate_tp (fun a => U (g a)) M
    have hy : rotate (nthK n Y g) (tp (fun a => act K (M a))) =
        tp (fun a => rotate (Y (g a)) (act K (M a))) :=
      rotate_tp (fun a => Y (g a)) _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu, act_tp, act_tp, hy]
    apply congrArg tp
    funext a
    exact DFunLike.congr_fun (hc (g a)) (M a)
  have htn : avg (nthK n K) (nthK n U) = depol (Fin n → I) (Fin n → D) := by
    apply ext_tp
    intro M
    rw [avg_tp, depol_tp, ht]
  have ho : OrbitProperty (uses n K hK) := by
    refine orbit_of_twirl _ (fun ρ g => ρ.encode (nthK n U g) (nth_unitary U hU n g))
      (nthK n Y) (nth_unitary Y hY n) (fun ρ g => DFunLike.congr_fun (hcn g) ρ.mat) ?_
    intro ρ
    have hh := DFunLike.congr_fun htn ρ.mat
    rw [avg_apply, depol_apply] at hh
    exact hh
  rw [chi_of_orbit _ (State.mixed (Fin n → I)) ho, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

end FiveQubit.General
