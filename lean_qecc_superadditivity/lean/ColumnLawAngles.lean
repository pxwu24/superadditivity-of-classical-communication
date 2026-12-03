module
public import ColumnLawSweep
public import ColumnLawRecursion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace QECC.ColumnLaw
open Real MeasureTheory

abbrev Angles (n : ℕ) := (Fin n → ℝ) × (Fin (n+1) → ℝ)
def bare (θ : ℝ) : Angles 0 := (0,fun _ ↦ θ)
def prependAngles {n : ℕ} (p : ℝ × ℝ × Angles n) : Angles (n+1) :=
  (Fin.cons p.1 p.2.2.1,Fin.cons p.2.1 p.2.2.2)

@[fun_prop] theorem measurable_bare : Measurable bare := by unfold bare; fun_prop
@[fun_prop] theorem measurable_prependAngles {n : ℕ} : Measurable (@prependAngles n) := by
  apply Measurable.prodMk <;> apply measurable_pi_iff.mpr <;> intro i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [prependAngles] <;> fun_prop

/-- All fractions and phases at one level, in physical coordinate order.
Each head phase is independent uniform on (-π,π), and each head fraction
has the independent beta density for the dimension remaining at that step. -/
def angleLaw : (n : ℕ) → Measure (Angles n)
  | 0 => phase.map bare
  | n+1 => ((betaFraction n).prod (phase.prod (angleLaw n))).map prependAngles

instance angleProbability (n : ℕ) : IsProbabilityMeasure (angleLaw n) := by
  induction n with
  | zero => exact (Measure.isProbabilityMeasure_map_iff measurable_bare.aemeasurable).mpr inferInstance
  | succ n ih =>
    letI : IsProbabilityMeasure (angleLaw n) := ih
    exact (Measure.isProbabilityMeasure_map_iff measurable_prependAngles.aemeasurable).mpr inferInstance

def unsignedColumn (n : ℕ) (a : Angles n) :=
  sweepColumn n (fun j ↦ (√(a.1 j) : ℂ)) (fun j ↦ (√(1-a.1 j) : ℂ)) a.2

theorem unsigned_zero (θ : ℝ) : unsignedColumn 0 (bare θ) = onePhase θ := by
  funext i
  have hi : i = 0 := by apply Fin.ext; omega
  subst i
  simp [unsignedColumn,sweepColumn,bare,onePhase,singleton,sweep,firstAxis]

theorem unsigned_succ {n : ℕ} (p : ℝ × ℝ × Angles n) :
    unsignedColumn (n+1) (prependAngles p) = nextColumn (p.1,p.2.1,unsignedColumn n p.2.2) := by
  rcases p with ⟨z,θ,a⟩
  unfold unsignedColumn
  rw [sweepColumn_succ]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [prependAngles,nextColumn,prepend,scale,
    fromRadiusPhase,Fin.tail, Pi.smul_apply, smul_eq_mul]
  left
  congr 1 <;> funext k <;> simp [Fin.tail]

theorem measurable_unsigned (n : ℕ) : Measurable (unsignedColumn n) := by
  induction n with
  | zero =>
    have h : unsignedColumn 0 = fun a ↦ onePhase (a.2 0) := by
      funext a
      have ha : a = bare (a.2 0) := by
        apply Prod.ext
        · exact Subsingleton.elim _ _
        · funext i
          change a.2 i = a.2 0
          apply congrArg a.2
          apply Fin.ext; omega
      exact ha ▸ unsigned_zero _
    rw [h]; fun_prop
  | succ n ih =>
    let chop (a : Angles (n+1)) : ℝ × ℝ × Angles n := (a.1 0,a.2 0,Fin.tail a.1,Fin.tail a.2)
    have hc : Measurable chop := by unfold chop Fin.tail; fun_prop
    have h (a : Angles (n+1)) : prependAngles (chop a) = a := by simp [chop,prependAngles]
    change Measurable (fun a ↦ unsignedColumn (n+1) a)
    have eq : (fun a ↦ unsignedColumn (n+1) a) =
        (fun p : ℝ × ℝ × Angles n ↦ nextColumn (p.1,p.2.1,unsignedColumn n p.2.2)) ∘ chop := by
      funext a; rw [Function.comp_apply, ← unsigned_succ, h]
    rw [eq]
    exact (measurable_nextColumn.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (ih.comp (measurable_snd.comp measurable_snd))))).comp hc

/-- The first column of the actual ordered positive Givens sweep followed
by its phase diagonal has the recursive beta/phase law. -/
theorem unsigned_sweep_law (n : ℕ) :
    MeasurePreserving (unsignedColumn n) (angleLaw n) (column n) := by
  induction n with
  | zero =>
    refine ⟨measurable_unsigned 0,?_⟩
    rw [angleLaw,Measure.map_map (measurable_unsigned _) measurable_bare,column]
    exact congrArg (fun f ↦ phase.map f) (funext unsigned_zero)
  | succ n ih =>
    refine ⟨measurable_unsigned _,?_⟩
    rw [angleLaw,Measure.map_map (measurable_unsigned _) measurable_prependAngles,column]
    have preserve := (MeasurePreserving.id (betaFraction n)).prod ((MeasurePreserving.id phase).prod ih)
    rw [← preserve.map_eq,Measure.map_map measurable_nextColumn preserve.measurable]
    exact congrArg (fun f ↦ ((betaFraction n).prod (phase.prod (angleLaw n))).map f) (funext unsigned_succ)

end QECC.ColumnLaw
