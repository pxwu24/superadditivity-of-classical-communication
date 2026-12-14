import GateLocalRules
import GateSections

/-! Replacing one specified physical gate, including its conjugated occurrence,
inside a product of matrices, with arbitrary fixed matrices on either side. -/
noncomputable section
namespace QECC.Construction
open Matrix MvPolynomial MeasureTheory QECC.ColumnLaw

variable {A I D : Type*} [Fintype A] [Fintype I] [Fintype D]
  [DecidableEq A] [DecidableEq I] [DecidableEq D]

def sectionValue (p : MvPolynomial (EntryVar A I D) ℂ) (a : A) (i : I)
    (fixed : EntryVar A I D → ℂ) (L R : Bool → Matrix D D ℂ)
    (g : Bool → Matrix D D LocalP) (z : Bool → ℂ) : ℂ :=
  eval (fun x : EntryVar A I D =>
    if x.1=a ∧ x.2.1=i then
      (L x.2.2.2.2 * (g x.2.2.2.2).map (eval z) * R x.2.2.2.2) x.2.2.1 x.2.2.2.1
    else fixed x) p

theorem phase_gate_exact {M : ℕ} (p : MvPolynomial (EntryVar A I D) ℂ) (hp : p.totalDegree < M)
    (a : A) (i : I) (fixed : EntryVar A I D → ℂ) (L R : Bool → Matrix D D ℂ) (u : D) :
    let F := sectionValue p a i fixed L R (phasePoly u)
    phaseAverage M (fun θ => F (phaseValues θ)) = ∫ θ, F (phaseValues θ) ∂phase := by
  obtain ⟨q,hd,h⟩ := circuit_section p a i fixed L R (phasePoly u) (fun b v w => phase_affine u v w b)
  change ∀ z, eval z q = sectionValue p a i fixed L R _ z at h
  have eq : sectionValue p a i fixed L R (phasePoly u) = fun z => eval z q := funext (fun z => (h z).symm)
  dsimp only
  rw [eq]
  exact phase_exact_poly _ (hd.trans_lt hp)

def rotationSectionList (N M j : ℕ) (F : (Bool → ℂ) → ℂ) :=
  rotationAverage N M j (fun c s => F (signedValues c s))
def rotationSectionIntegral (j : ℕ) (F : (Bool → ℂ) → ℂ) :=
  ∫ z, fourSigns (fun c s => F (signedValues c s)) z ∂betaFraction j

private theorem apply_rotation_rule {N M B : ℕ} (hM : M=2*N+1) (j : ℕ) (budget : B/2+j<M)
    (F : (Bool → ℂ) → ℂ) (q : LocalP) (hq : q.totalDegree ≤ B) (e : F = fun z => eval z q) :
    rotationSectionList N M j F = rotationSectionIntegral j F := by
  subst F
  exact rotation_exact_poly hM j q hq budget

private theorem bounded_section_rule (p : MvPolynomial (EntryVar A I D) ℂ) (a : A) (i : I)
    (fixed : EntryVar A I D → ℂ) (L R : Bool → Matrix D D ℂ) (g : Bool → Matrix D D LocalP)
    (aff : ∀ b u v, (g b u v).totalDegree ≤ 1) (S T : ((Bool → ℂ) → ℂ) → ℂ)
    (rule : ∀ q : LocalP, q.totalDegree ≤ p.totalDegree → S (fun z => eval z q) = T (fun z => eval z q)) :
    S (sectionValue p a i fixed L R g) = T (sectionValue p a i fixed L R g) := by
  obtain ⟨q,hd,h⟩ := circuit_section p a i fixed L R g aff
  have eq : sectionValue p a i fixed L R g = fun z => eval z q := funext fun z => (h z).symm
  rw [eq]
  exact rule q hd

theorem rotation_gate_exact {N M B : ℕ} (hM : M=2*N+1) (j : ℕ)
    (p : MvPolynomial (EntryVar A I D) ℂ) (hp : p.totalDegree ≤ B) (budget : B/2+j<M)
    (a : A) (i : I) (fixed : EntryVar A I D → ℂ) (L R : Bool → Matrix D D ℂ) (u v : D) :
    rotationSectionList N M j (sectionValue p a i fixed L R (fun _ => planePoly u v)) =
      rotationSectionIntegral j (sectionValue p a i fixed L R (fun _ => planePoly u v)) := by
  exact bounded_section_rule p a i fixed L R (fun _ => planePoly u v) (fun _ r t => plane_affine u v r t)
    (rotationSectionList N M j) (rotationSectionIntegral j)
    (fun q hq => apply_rotation_rule hM j budget _ q (hq.trans hp) rfl)

end QECC.Construction
