import ConstructionRotations
import ConstructionPhases
import ConstructionPolynomial

/-! Exact mixed moments of the entire finite phase and signed-rotation
alphabet. Different rotation levels have different beta exponents. The
factorized expectation is that of independent gate coordinates. -/
namespace QECC.Construction
open Real Complex Finset MeasureTheory
noncomputable section

def phaseNodeMoment (M : ℕ) (q : ℤ) : ℂ :=
  (∑ v ∈ range M, ((Complex.exp (2*Real.pi*Complex.I/M))^v)^q)/M
def phaseIntervalMoment (q : ℤ) : ℂ :=
  (∫ θ in (0:ℝ)..2*Real.pi, Complex.exp ((q:ℂ)*Complex.I*θ))/(2*Real.pi)
def rotationNodeMoment (N M d a b : ℕ) : ℝ :=
  ∑ v ∈ range M, let z := (1+Real.cos (nodeAngle M v))/2
    ((d:ℝ)+1)*(1-z)^d*weight N M v*signMoment a b z
def rotationIntervalMoment (d a b : ℕ) : ℝ :=
  ∫ z in (0:ℝ)..1, ((d:ℝ)+1)*(1-z)^d*signMoment a b z

theorem phase_component {M : ℕ} (hM : 0 < M) (q : ℤ) (hq : q.natAbs < M) :
    phaseNodeMoment M q = phaseIntervalMoment q := by
  simpa [phaseNodeMoment,phaseIntervalMoment] using
    phase_exact hM {q} (fun _ => (1:ℂ)) (by simpa using hq)

theorem rotation_component {N M : ℕ} (hM : M = 2*N+1) (d a b D : ℕ)
    (hd : a+b ≤ D) (hb : D/2+d < M) :
    rotationNodeMoment N M d a b = rotationIntervalMoment d a b := by
  simpa [rotationNodeMoment,rotationIntervalMoment] using
    rotation_list_exact hM {(a,b)} (fun _ => (1:ℝ)) (by simpa using hd) hb

/-- Every finite separated expansion with admissible local powers has the
same mean under the actual gate lists and under the continuous gate rules.
Both sides fully specify all phase, sign, and beta moments. -/
theorem mixed_gate_moments {K P R : Type*} [Fintype P] [Fintype R]
    (s : Finset K) (c : K → ℂ) (d : R → ℕ) (q : K → P → ℤ) (a b : K → R → ℕ)
    {N M D : ℕ} (hM : M = 2*N+1)
    (phases : ∀ t ∈ s, ∀ j, (q t j).natAbs < M)
    (rotations : ∀ t ∈ s, ∀ j, a t j + b t j ≤ D) (budget : ∀ j, D/2 + d j < M) :
    (∑ t ∈ s, c t * (∏ j, phaseNodeMoment M (q t j)) *
      ∏ j, (rotationNodeMoment N M (d j) (a t j) (b t j) : ℂ)) =
    ∑ t ∈ s, c t * (∏ j, phaseIntervalMoment (q t j)) *
      ∏ j, (rotationIntervalMoment (d j) (a t j) (b t j) : ℂ) := by
  apply sum_congr rfl
  intro t ht
  simp_rw [fun j => phase_component (by omega : 0 < M) _ (phases t ht j),
    fun j => rotation_component hM _ _ _ D (rotations t ht j) (budget j)]

theorem printed_alphabet_budget {m j : ℕ} (hm : 0 < m) (hj : j < m) :
    64*m < 65*m+1 ∧ (64*m)/2+j < 65*m+1 := by omega

#print axioms mixed_gate_moments
end
end QECC.Construction
